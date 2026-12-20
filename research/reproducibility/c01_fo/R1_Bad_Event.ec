(* Event-probability equality for the sealed source bad games. *)
require import AllCore R1_FO_Prephase_Envelope R1_Eager_CCA_Direct
  R1_FO_KEM_Operations R1_Source_Bad.

section.
declare module A <: TwoStageAdv
  {-UBState,-BBState,-BadState,-R1E.FunRO,-R1OracleKEM,
   -R1_FO_Explicit.R1_FO.KEMROM.CCA,
   -R1_FO_Explicit.R1_FO.KEMROM.RO.RO,
   -R1_FO_Explicit.R1_FO.KEMROM.RO.FRO}.

lemma bad_event_equality &m :
  (forall (H <: R1_FO_Explicit.R1_FO.KEMROM.POracle{-A})
          (O <: R1_FO_Explicit.R1_FO.KEMROM.CCA_ORC{-A}),
    islossless O.dec => islossless H.get =>
    islossless A(H,O).pre /\ islossless A(H,O).post) =>
  Pr[UnblockedBad(A).main() @ &m : BadState.bad] =
  Pr[BlockedBad(A).main() @ &m : BadState.bad].
proof.
move=> A_ll.
byequiv => //.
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
qed.
end section.
