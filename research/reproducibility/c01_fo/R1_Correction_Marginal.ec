(* Candidate: the source PreHit correction marginal is independent of
   the adversary prephase when the total ideal G table is read-only. *)
require import AllCore List.
require import R1_PKE_Codec_Semantics R1_KEM_Control R1_FO_Explicit
  R1_FO_KEM_Operations R1_FO_Prephase_Envelope R1_Eager_CCA_Direct
  R1_Source_PreHit_Game.

module R1HonestCorr = {
  proc main() : bool = {
    var pk : publickey;
    var m : bytes32;
    var k, coins : bytes32;
    var c : ciphertext;
    R1E.FunRO.init();
    PreQueryLog.qs <- [];
    (pk,PreQueryLog.sk) <@ R1OracleKEM(R1E.FunRO).kg();
    m <$ R1_FO_Explicit.d32;
    (k,coins) <@ R1E.FunRO.get(m,R1_KEM_Control.hash_publickey pk);
    c <- enc_total coins pk m;
    return decrypt_total PreQueryLog.sk.`1.`2 c <> m;
  }
}.

section.
declare module A <: TwoStageAdv
  {-PreQueryLog,-R1E.FunRO,-R1OracleKEM}.

lemma corr_marginal &m :
  (forall (H <: R1_FO_Explicit.R1_FO.KEMROM.POracle{-A})
          (O <: R1_FO_Explicit.R1_FO.KEMROM.CCA_ORC{-A}),
    islossless O.dec => islossless H.get =>
    islossless A(H,O).pre) =>
  Pr[R1PreHitGame(A).main() @ &m : res.`2] =
  Pr[R1HonestCorr.main() @ &m : res].
proof.
move=> A_ll.
byequiv => //.
proc.
swap{1} 4 3.
seq 6 6 : (={R1E.FunRO.f, PreQueryLog.sk, pk, m, c}).
- by sim.
wp.
call{1} (_ : true ==> true).
+ have llH : islossless R1E.FunRO.get by islossless.
  have llO : islossless PreQueryLog.O.dec by islossless.
  exact (A_ll R1E.FunRO PreQueryLog.O llO llH).
+ by auto => />; smt().
qed.
end section.
