(* Candidate source-level coupling of blocked and unblocked prechallenge Decaps.
   This is a mathematical ideal-G game, not a fixed-function R1 proof. *)
require import AllCore List.
require import R1_FO_Explicit.
require R1_FO_Codec_Adapter.
require import R1_FO_KEM_Operations
  R1_FO_Prephase_Envelope R1_Eager_CCA_Direct.

(* A-free state modules keep the adversary restriction non-self-referential. *)
module UBState = {
  var cstar : ciphertext option
  var sk : R1_FO_Explicit.R1_FO.KEMROM.skey
  var phase : bool
}.
module BBState = {
  var cstar : ciphertext option
  var sk : R1_FO_Explicit.R1_FO.KEMROM.skey
  var phase : bool
}.

module BadState = {
  var bad : bool
}.

module UnblockedBad(A : TwoStageAdv) = {
  module O = {
    proc dec(c : ciphertext) : sharedsecret option = {
      var k : sharedsecret option;
      k <- None;
      if (!UBState.phase /\ Some c = UBState.cstar) { BadState.bad <- true; }
      if (!UBState.phase \/ Some c <> UBState.cstar) {
        k <@ R1OracleKEM(R1E.FunRO).dec(UBState.sk,c);
      }
      return k;
    }
  }
  module W = A(R1E.FunRO,O)

  proc main() : bool = {
    var pk : publickey;
    var k1 : sharedsecret;
    var ck0 : ciphertext * sharedsecret;
    var b, b' : bool;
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
    s <@ W.pre(pk);
    UBState.phase <- true;
    b' <@ W.post(s,ck0.`1,if b then k1 else ck0.`2);
    return (b'=b);
  }
}.

module BlockedBad(A : TwoStageAdv) = {
  module O = {
    proc dec(c : ciphertext) : sharedsecret option = {
      var k : sharedsecret option;
      k <- None;
      if (!BBState.phase /\ Some c = BBState.cstar) { BadState.bad <- true; }
      if (Some c <> BBState.cstar) {
        k <@ R1OracleKEM(R1E.FunRO).dec(BBState.sk,c);
      }
      return k;
    }
  }
  module W = A(R1E.FunRO,O)

  proc main() : bool = {
    var pk : publickey;
    var k1 : sharedsecret;
    var ck0 : ciphertext * sharedsecret;
    var b, b' : bool;
    var s : prestate;
    R1E.FunRO.init();
    BBState.cstar <- None;
    BBState.phase <- false;
    BadState.bad <- false;
    (pk,BBState.sk) <@ R1OracleKEM(R1E.FunRO).kg();
    k1 <$ R1_FO_Codec_Adapter.d32;
    b <$ {0,1};
    ck0 <@ R1OracleKEM(R1E.FunRO).enc(pk);
    BBState.cstar <- Some ck0.`1;
    s <@ W.pre(pk);
    BBState.phase <- true;
    b' <@ W.post(s,ck0.`1,if b then k1 else ck0.`2);
    return (b'=b);
  }
}.

section.
declare module A <: TwoStageAdv
  {-UBState,-BBState,-BadState,-R1E.FunRO,-R1OracleKEM,
   -R1_FO.KEMROM.CCA,-R1_FO.KEMROM.RO.RO,-R1_FO.KEMROM.RO.FRO}.

(* Establish the oracle local relation first. This is intentionally only an
   intermediate proof target until the adversary-level coupling is checked. *)
equiv pre_oracle_off_bad :
  UnblockedBad(A).O.dec ~ BlockedBad(A).O.dec :
  ={arg, R1E.FunRO.f} /\
  UBState.cstar{1} = BBState.cstar{2} /\
  UBState.sk{1} = BBState.sk{2} /\
  UBState.phase{1} = BBState.phase{2} /\
  !BadState.bad{1} /\ !BadState.bad{2}
  ==>
  BadState.bad{1} = BadState.bad{2} /\
  (!BadState.bad{1} => ={res, R1E.FunRO.f}).
proof.
proc.
inline *.
by auto => />; smt().
qed.

equiv pre_oracle_sticky :
  UnblockedBad(A).O.dec ~ BlockedBad(A).O.dec :
  BadState.bad{1} = BadState.bad{2} /\
  (!BadState.bad{1} =>
    ={arg, R1E.FunRO.f} /\
    UBState.cstar{1} = BBState.cstar{2} /\
    UBState.sk{1} = BBState.sk{2} /\
    UBState.phase{1} = BBState.phase{2})
  ==>
  BadState.bad{1} = BadState.bad{2} /\
  (!BadState.bad{1} => ={res, R1E.FunRO.f}).
proof.
proc.
inline *.
by auto => />; smt().
qed.

lemma main_gap &m :
  (forall (H <: R1_FO_Explicit.R1_FO.KEMROM.POracle{-A})
          (O <: R1_FO_Explicit.R1_FO.KEMROM.CCA_ORC{-A}),
    islossless O.dec => islossless H.get =>
    islossless A(H,O).pre /\ islossless A(H,O).post) =>
  `|Pr[UnblockedBad(A).main() @ &m : res] -
    Pr[BlockedBad(A).main() @ &m : res]| <=
    Pr[BlockedBad(A).main() @ &m : BadState.bad].
proof.
move=> A_ll.
byequiv : BadState.bad => //.
proc.
seq 9 9 : (
  !BadState.bad{1} /\ !BadState.bad{2} /\
  (!BadState.bad{1} =>
    ={glob A, R1E.FunRO.f, pk, k1, b, ck0} /\
    UBState.cstar{1} = BBState.cstar{2} /\
    UBState.sk{1} = BBState.sk{2} /\
    UBState.phase{1} = BBState.phase{2})).
- inline *; by auto => />; smt().
call(:BadState.bad,
  BadState.bad{1} = BadState.bad{2} /\
  (!BadState.bad{1} =>
    ={R1E.FunRO.f} /\
    UBState.cstar{1} = BBState.cstar{2} /\
    UBState.sk{1} = BBState.sk{2} /\
    UBState.phase{1} = BBState.phase{2}),
  BadState.bad{1} /\ BadState.bad{2}).
+ by move=> H O llO llH; have [_ h] := A_ll H O llO llH; exact h.
+ by proc; inline *; auto => />; smt().
+ by move=> &2 ?; proc; inline *; auto => />; smt().
+ by move=> &1; proc; inline *; auto => />; smt().
+ by proc; inline *; auto => />; smt().
+ by move=> &2 ?; proc; inline *; auto => />; smt().
+ by move=> &1; proc; inline *; auto => />; smt().
wp.
call(:BadState.bad,
  BadState.bad{1} = BadState.bad{2} /\
  (!BadState.bad{1} =>
    ={R1E.FunRO.f} /\
    UBState.cstar{1} = BBState.cstar{2} /\
    UBState.sk{1} = BBState.sk{2} /\
    UBState.phase{1} = BBState.phase{2}),
  BadState.bad{1} /\ BadState.bad{2}).
+ by move=> H O llO llH; have [h _] := A_ll H O llO llH; exact h.
+ by proc; inline *; auto => />; smt().
+ by move=> &2 ?; proc; inline *; auto => />; smt().
+ by move=> &1; proc; inline *; auto => />; smt().
+ by proc; inline *; auto => />; smt().
+ by move=> &2 ?; proc; inline *; auto => />; smt().
+ by move=> &1; proc; inline *; auto => />; smt().
by auto => />; smt().
by smt().
qed.
end section.
