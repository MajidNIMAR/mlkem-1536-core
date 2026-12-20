(* Candidate source-hop composition.  Only a successful strict replay and
   import audit can certify this file.  This is an ideal-G statement. *)
require import AllCore List.
require import R1_FO_Prephase_Envelope R1_Eager_CCA_Direct
  R1_FO_KEM_Operations R1_Source_Bad R1_Source_Prephase_AFree
  R1_Source_PreHit_Game R1_PreHit_Bridge R1_Post_Suffix_Bridge_Direct
  R1_Correction_Marginal R1_Source_Composition_Partial.
require R1_PreChallenge_Hit.

section.
declare module A <: TwoStageAdv
  {-PreQueryLog,-UBState,-BBState,-BadState,-PreState,
   -R1E.FunRO,-R1OracleKEM,
   -R1_FO_Explicit.R1_FO.KEMROM.CCA,
   -R1_FO_Explicit.R1_FO.KEMROM.RO.RO,
   -R1_FO_Explicit.R1_FO.KEMROM.RO.FRO}.

lemma preonly_hit_prob &m :
  Pr[UPreOnly(A).main() @ &m : res] =
  Pr[R1PreHitGame(A).main() @ &m : res.`1].
proof.
have hearly :
  Pr[UPreOnly(A).main() @ &m : res] =
  Pr[R1PreHitEarly(A).main() @ &m : res.`1].
+ by byequiv (: ={glob A} ==> res{1} = res{2}.`1) => //;
     exact (u_preonly_early A).
have hlate :
  Pr[R1PreHitEarly(A).main() @ &m : res.`1] =
  Pr[R1PreHitGame(A).main() @ &m : res.`1].
+ by byequiv (: ={glob A} ==> ={res}) => //;
     exact (early_late_eq A).
by smt().
qed.

lemma source_gap_correction_overflow &m (cap : int) :
  0 <= cap =>
  (forall (H <: R1_FO_Explicit.R1_FO.KEMROM.POracle{-A})
          (O <: R1_FO_Explicit.R1_FO.KEMROM.CCA_ORC{-A}),
    islossless O.dec => islossless H.get =>
    islossless A(H,O).pre /\ islossless A(H,O).post) =>
  islossless UnblockedBad(A).W.post =>
  `|Pr[FullPre(A).main() @ &m : res] -
    Pr[R1_FO_Explicit.R1_FO.KEMROM.CCA(
      R1_FO_Explicit.R1_FO.KEMROM.RO.RO,
      R1OracleKEM,PrephaseEnvelope(A)).main() @ &m : res]| <=
    Pr[R1HonestCorr.main() @ &m : res] +
    cap%r * R1_PreChallenge_Hit.eps_msg +
    Pr[R1PreHitGame(A).main() @ &m : !(size PreQueryLog.qs <= cap)].
proof.
move=> cap_nonneg A_ll post_ll.
have hgap := source_gap_unblocked_bad A &m A_ll.
have hsuffix := suffix_bad_eq A &m post_ll.
have hpreonly := preonly_hit_prob &m.
have A_pre_ll :
  (forall (H <: R1_FO_Explicit.R1_FO.KEMROM.POracle{-A})
          (O <: R1_FO_Explicit.R1_FO.KEMROM.CCA_ORC{-A}),
    islossless O.dec => islossless H.get =>
    islossless A(H,O).pre).
+ by move=> H O llO llH; have [h _] := A_ll H O llO llH; exact h.
have hpre := prehit_correction_overflow A &m cap cap_nonneg A_pre_ll.
by smt().
qed.

end section.
