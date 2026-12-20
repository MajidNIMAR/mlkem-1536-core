(* Candidate partial composition.  This file intentionally does not import
   the separate prechallenge bad-event bridge. *)
require import AllCore List.
require import R1_FO_Prephase_Envelope R1_Eager_CCA_Direct
  R1_FO_KEM_Operations R1_Source_Bad R1_Bad_Bridge R1_Bad_Event
  R1_Source_Prephase_AFree R1_Source_PreHit_Game R1_Source_PreHit_FullBound
  R1_Correction_Marginal.
require R1_PreChallenge_Hit.

section.
declare module A <: TwoStageAdv
  {-PreQueryLog,-UBState,-BBState,-BadState,-PreState,
   -R1E.FunRO,-R1OracleKEM,
   -R1_FO_Explicit.R1_FO.KEMROM.CCA,
   -R1_FO_Explicit.R1_FO.KEMROM.RO.RO,
   -R1_FO_Explicit.R1_FO.KEMROM.RO.FRO}.

lemma source_gap_unblocked_bad &m :
  (forall (H <: R1_FO_Explicit.R1_FO.KEMROM.POracle{-A})
          (O <: R1_FO_Explicit.R1_FO.KEMROM.CCA_ORC{-A}),
    islossless O.dec => islossless H.get =>
    islossless A(H,O).pre /\ islossless A(H,O).post) =>
  `|Pr[FullPre(A).main() @ &m : res] -
    Pr[R1_FO_Explicit.R1_FO.KEMROM.CCA(
      R1_FO_Explicit.R1_FO.KEMROM.RO.RO,
      R1OracleKEM,PrephaseEnvelope(A)).main() @ &m : res]| <=
  Pr[UnblockedBad(A).main() @ &m : BadState.bad].
proof.
move=> A_ll.
have hgap := source_gap_bound A &m A_ll.
have hevent := bad_event_equality A &m A_ll.
by smt().
qed.

lemma prehit_correction_overflow &m (cap : int) :
  0 <= cap =>
  (forall (H <: R1_FO_Explicit.R1_FO.KEMROM.POracle{-A})
          (O <: R1_FO_Explicit.R1_FO.KEMROM.CCA_ORC{-A}),
    islossless O.dec => islossless H.get =>
    islossless A(H,O).pre) =>
  Pr[R1PreHitGame(A).main() @ &m : res.`1] <=
    Pr[R1HonestCorr.main() @ &m : res] +
    cap%r * R1_PreChallenge_Hit.eps_msg +
    Pr[R1PreHitGame(A).main() @ &m : !(size PreQueryLog.qs <= cap)].
proof.
move=> cap_nonneg A_pre_ll.
have hhit := r1_hit_with_overflow_bound A &m cap cap_nonneg.
have hcorr := corr_marginal A &m A_pre_ll.
by smt().
qed.

end section.
