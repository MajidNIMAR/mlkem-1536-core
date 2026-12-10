(*
  Source-level budget contract for a two-phase adversary wrapper.
  The imported FO theorem counts direct H queries in A.guess.
  The two phases must share one cumulative budget.
  This does not identify the trace model with the source CCA game.
*)
require import AllCore R1_FO_Explicit R1_FO_Prephase_Envelope.

op qpre_h, qpost_h : int.

section.
declare module A <: TwoStageAdv.
declare module H <: R1_FO.KEMROM.POracle.
declare module O <: R1_FO.KEMROM.CCA_ORC.

lemma wrapper_count :
  hoare[A(R1_FO.CountH(H),O).pre :
    R1_FO.CountH.c_h = 0 ==>
    R1_FO.CountH.c_h <= qpre_h] =>
  hoare[A(R1_FO.CountH(H),O).post :
    R1_FO.CountH.c_h <= qpre_h ==>
    R1_FO.CountH.c_h <= qpre_h + qpost_h] =>
  hoare[PrephaseEnvelope(A,R1_FO.CountH(H),O).guess :
    R1_FO.CountH.c_h = 0 ==>
    R1_FO.CountH.c_h <= qpre_h + qpost_h].
proof.
move=> hpre hpost.
proc.
call hpost.
call hpre.
by auto.
qed.

lemma wrapper_lossless :
  islossless A(H,O).pre =>
  islossless A(H,O).post =>
  islossless PrephaseEnvelope(A,H,O).guess.
proof.
move=> hpre hpost.
proc.
call hpost.
call hpre.
by auto.
qed.

end section.
