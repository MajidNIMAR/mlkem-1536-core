(* Duman et al. theorem 3.2 correctness input for exact R1 PKE syntax.
   This is a conditional source theorem. The three primitive-game gaps
   are independent obligations; no fixed SHA3/SHAKE assertion is made. *)
require import AllCore R1_Correction_Bad_Marginal
  R1_N25_Hybrid_Games R1_MGF_Ideal_Dyadic300
  R1_FO_Codec_Adapter R1_Ideal_N_Bad_Law.

section.
declare module A <: R1_FO_Codec_Adapter.R1_FO.UU.TT.PKE.CORR_ADV
  {-R1_Correction_Bad_Marginal.BadAlone}.

lemma duman_delta1_three_gap &m (aKG aN12 aN13 : real) :
  islossless A.find =>
  Pr[R1_N25_Hybrid_Games.KGExperimentReal.main() @ &m : res] -
    Pr[R1_N25_Hybrid_Games.KGExperimentIdeal.main() @ &m : res] <= aKG =>
  Pr[R1_N25_Hybrid_Games.N12ExperimentReal.main() @ &m : res] -
    Pr[R1_N25_Hybrid_Games.N12ExperimentIdeal.main() @ &m : res] <= aN12 =>
  Pr[R1_N25_Hybrid_Games.N13ExperimentReal.main() @ &m : res] -
    Pr[R1_N25_Hybrid_Games.N13ExperimentIdeal.main() @ &m : res] <= aN13 =>
  Pr[R1_FO_Codec_Adapter.R1_FO.UU.TT.PKE.Correctness_Adv(
    R1_FO_Codec_Adapter.R1_FO.UU.TT.BasePKE,A).main() @ &m : res] <=
    (1%r / 2%r) ^ 300 + aKG + aN12 + aN13.
proof.
move=> A_ll hKG hN12 hN13.
have hpoint := R1_Correction_Bad_Marginal.fo_correctness_exact_le_bad
  A &m A_ll.
have hhyb := R1_N25_Hybrid_Games.fo_three_primitive_bad_bound &m
  aKG aN12 aN13 hKG hN12 hN13.
have htail := R1_MGF_Ideal_Dyadic300.ideal_bad_dyadic300 &m.
by smt().
qed.

end section.
