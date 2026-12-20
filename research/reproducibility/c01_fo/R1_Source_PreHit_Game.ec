(* Candidate source game: the adversary's genuine probabilistic A.pre runs
   before the fresh message draw.  Every Decaps invocation is logged.
   No probability bound is asserted in this file yet. *)
require import AllCore List.
require import R1_PKE_Codec_Semantics R1_KEM_Control
  R1_FO_Explicit R1_FO_Codec_Adapter R1_FO_KEM_Operations
  R1_FO_Prephase_Envelope R1_Eager_CCA_Direct
  R1_Source_Prephase_AFree R1_Source_PreHit_Pointwise.

module PreQueryLog = {
  var sk : R1_FO_Explicit.R1_FO.KEMROM.skey
  var qs : ciphertext list

  module O = {
    proc dec(c : ciphertext) : sharedsecret option = {
      var r : sharedsecret option;
      qs <- c :: qs;
      r <@ R1OracleKEM(R1E.FunRO).dec(sk,c);
      return r;
    }
  }
}.

module R1PreHitGame(A : TwoStageAdv) = {
  module W = A(R1E.FunRO,PreQueryLog.O)

  proc main() : bool * bool = {
    var pk : publickey;
    var m : bytes32;
    var k, coins : bytes32;
    var c : ciphertext;
    var s : prestate;
    R1E.FunRO.init();
    PreQueryLog.qs <- [];
    (pk,PreQueryLog.sk) <@ R1OracleKEM(R1E.FunRO).kg();
    s <@ W.pre(pk);
    m <$ R1_FO_Explicit.d32;
    (k,coins) <@ R1E.FunRO.get(m,R1_KEM_Control.hash_publickey pk);
    c <- enc_total coins pk m;
    return (c \in PreQueryLog.qs,
      decrypt_total PreQueryLog.sk.`1.`2 c <> m);
  }
}.

section.
declare module A <: TwoStageAdv
  {-PreQueryLog,-R1E.FunRO,-R1OracleKEM}.

lemma pre_game_query_cap (cap : int) :
  hoare[A(R1E.FunRO,PreQueryLog.O).pre :
    PreQueryLog.qs = [] ==> size PreQueryLog.qs <= cap] =>
  hoare[R1PreHitGame(A).main : true ==>
    size PreQueryLog.qs <= cap].
proof.
move=> hpre.
proc.
inline *.
wp.
rnd.
call hpre.
by auto.
qed.
end section.
