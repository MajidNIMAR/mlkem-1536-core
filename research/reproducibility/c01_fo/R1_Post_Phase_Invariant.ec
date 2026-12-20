(* Candidate: preservation of the prechallenge bad-event flag during post. *)
require import AllCore List.
require import R1_PKE_Codec_Semantics R1_FO_Explicit
  R1_FO_KEM_Operations R1_FO_Prephase_Envelope R1_Eager_CCA_Direct
  R1_Source_Bad.

section.
declare module A <: TwoStageAdv
  {-UBState,-BBState,-BadState,-R1E.FunRO,-R1OracleKEM,
   -R1_FO_Explicit.R1_FO.KEMROM.CCA,
   -R1_FO_Explicit.R1_FO.KEMROM.RO.RO,
   -R1_FO_Explicit.R1_FO.KEMROM.RO.FRO}.

lemma post_preserves_bad (b : bool) :
  hoare[UnblockedBad(A).W.post :
    UBState.phase /\ BadState.bad = b ==> BadState.bad = b].
proof.
proc (UBState.phase /\ BadState.bad = b) => //.
by proc; inline *; auto => />; smt().
by proc; inline *; auto => />; smt().
qed.
end section.
