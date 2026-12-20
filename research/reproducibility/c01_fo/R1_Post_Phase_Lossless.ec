(* Candidate: combine the proven postphase frame with explicit termination. *)
require import AllCore R1_FO_Explicit R1_FO_KEM_Operations
  R1_FO_Prephase_Envelope R1_Eager_CCA_Direct R1_Source_Bad
  R1_Post_Phase_Invariant.

section.
declare module A <: TwoStageAdv
  {-UBState,-BBState,-BadState,-R1E.FunRO,-R1OracleKEM,
   -R1_FO_Explicit.R1_FO.KEMROM.CCA,
   -R1_FO_Explicit.R1_FO.KEMROM.RO.RO,
   -R1_FO_Explicit.R1_FO.KEMROM.RO.FRO}.

lemma post_preserves_bad_phoare (b : bool) :
  islossless UnblockedBad(A).W.post =>
  phoare[UnblockedBad(A).W.post :
    UBState.phase /\ BadState.bad = b ==> BadState.bad = b] = 1%r.
proof.
move=> ll.
conseq (: true ==> true: = 1%r) (post_preserves_bad A b) => //.
qed.
end section.
