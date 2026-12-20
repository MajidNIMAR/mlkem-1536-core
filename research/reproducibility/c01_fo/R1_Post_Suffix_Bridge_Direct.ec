(* Exact postphase erasure into the independently sealed UPreOnly game. *)
require import AllCore R1_FO_Explicit R1_FO_KEM_Operations
  R1_FO_Prephase_Envelope R1_Eager_CCA_Direct R1_Source_Bad
  R1_Source_PreHit_Game R1_PreHit_Bridge R1_Post_Phase_Lossless.

section.
declare module A <: TwoStageAdv
  {-PreQueryLog,-UBState,-BBState,-BadState,-R1E.FunRO,-R1OracleKEM,
   -R1_FO_Explicit.R1_FO.KEMROM.CCA,
   -R1_FO_Explicit.R1_FO.KEMROM.RO.RO,
   -R1_FO_Explicit.R1_FO.KEMROM.RO.FRO}.

lemma suffix_bad_eq &m :
  islossless UnblockedBad(A).W.post =>
  Pr[UnblockedBad(A).main() @ &m : BadState.bad] =
  Pr[UPreOnly(A).main() @ &m : res].
proof.
move=> ll.
byequiv => //.
proc.
seq 10 10 : (={glob A, BadState.bad, UBState.cstar, UBState.sk,
                UBState.phase, R1E.FunRO.f}).
- by sim.
wp.
case (BadState.bad{2}).
- call{1} (post_preserves_bad_phoare A true ll).
  by auto => />; smt().
- call{1} (post_preserves_bad_phoare A false ll).
  by auto => />; smt().
qed.
end section.
