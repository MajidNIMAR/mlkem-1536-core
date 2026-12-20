(* Candidate event bridge from source bad games to logged prechallenge queries. *)
require import AllCore List.
require import R1_PKE_Codec_Semantics R1_KEM_Control R1_FO_Explicit
  R1_FO_KEM_Operations R1_FO_Prephase_Envelope R1_Eager_CCA_Direct
  R1_Source_Bad R1_Bad_Event R1_Source_PreHit_Game.

module R1PreHitEarly(A : TwoStageAdv) = {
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
    m <$ R1_FO_Explicit.d32;
    (k,coins) <@ R1E.FunRO.get(m,R1_KEM_Control.hash_publickey pk);
    c <- enc_total coins pk m;
    s <@ W.pre(pk);
    return (c \in PreQueryLog.qs,
      decrypt_total PreQueryLog.sk.`1.`2 c <> m);
  }
}.

module UPreOnly(A : TwoStageAdv) = {
  proc main() : bool = {
    var pk : publickey;
    var k1 : sharedsecret;
    var ck0 : ciphertext * sharedsecret;
    var b : bool;
    var s : prestate;
    R1E.FunRO.init();
    UBState.cstar <- None;
    UBState.phase <- false;
    BadState.bad <- false;
    (pk,UBState.sk) <@ R1OracleKEM(R1E.FunRO).kg();
    k1 <$ R1_FO_Codec_Adapter.d32;
    b <$ {0,1};
    ck0 <@ R1OracleKEM(R1E.FunRO).enc(pk);
    UBState.cstar <- Some ck0.`1;
    s <@ UnblockedBad(A).W.pre(pk);
    return BadState.bad;
  }
}.

section.
declare module A <: TwoStageAdv
  {-PreQueryLog,-UBState,-BBState,-BadState,
   -R1E.FunRO,-R1OracleKEM,
   -R1_FO_Explicit.R1_FO.KEMROM.CCA,
   -R1_FO_Explicit.R1_FO.KEMROM.RO.RO,
   -R1_FO_Explicit.R1_FO.KEMROM.RO.FRO}.

equiv early_late_eq :
  R1PreHitEarly(A).main ~ R1PreHitGame(A).main :
  ={glob A} ==> ={res}.
proof.
proc.
swap{1} 7-3.
seq 4 4 : (={glob A, R1E.FunRO.f, PreQueryLog.qs,
              PreQueryLog.sk, pk, s}).
- by sim.
by sim.
qed.

equiv u_log_oracle_pre :
  UnblockedBad(A).O.dec ~ PreQueryLog.O.dec :
  ={arg, R1E.FunRO.f} /\
  UBState.sk{1} = PreQueryLog.sk{2} /\
  !UBState.phase{1} /\ UBState.cstar{1} <> None /\
  (BadState.bad{1} <=>
    oget UBState.cstar{1} \in PreQueryLog.qs{2})
  ==>
  ={res, R1E.FunRO.f} /\
  UBState.sk{1} = PreQueryLog.sk{2} /\
  !UBState.phase{1} /\ UBState.cstar{1} <> None /\
  (BadState.bad{1} <=>
    oget UBState.cstar{1} \in PreQueryLog.qs{2}).
proof.
proc.
inline *.
by auto => />; smt().
qed.

equiv u_preonly_early :
  UPreOnly(A).main ~ R1PreHitEarly(A).main :
  ={glob A} ==> res{1} = res{2}.`1.
proof.
proc.
inline{1} R1OracleKEM(R1E.FunRO).enc.
seq 5 3 : (={glob A, R1E.FunRO.f, pk} /\
  UBState.sk{1} = PreQueryLog.sk{2} /\
  !UBState.phase{1} /\ !BadState.bad{1} /\
  PreQueryLog.qs{2} = []).
- inline *; by auto => />; smt().
seq 2 0 : (={glob A, R1E.FunRO.f, pk} /\
  UBState.sk{1} = PreQueryLog.sk{2} /\
  !UBState.phase{1} /\ !BadState.bad{1} /\
  PreQueryLog.qs{2} = []).
- rnd{1}; rnd{1}; by auto.
seq 6 3 : (={glob A, R1E.FunRO.f, pk, c} /\
  UBState.sk{1} = PreQueryLog.sk{2} /\
  UBState.cstar{1} = Some c{2} /\
  !UBState.phase{1} /\ !BadState.bad{1} /\
  PreQueryLog.qs{2} = []).
- inline{1} R1E.FunRO.get.
  inline{2} R1E.FunRO.get.
  wp.
  rnd.
  by auto => />; smt().
call (: ={R1E.FunRO.f} /\
  UBState.sk{1} = PreQueryLog.sk{2} /\
  !UBState.phase{1} /\ UBState.cstar{1} <> None /\
  (BadState.bad{1} <=>
    oget UBState.cstar{1} \in PreQueryLog.qs{2})).
+ by proc; inline *; auto => />; smt().
+ by proc; inline *; auto => />; smt().
by auto => />; smt().
qed.

end section.
