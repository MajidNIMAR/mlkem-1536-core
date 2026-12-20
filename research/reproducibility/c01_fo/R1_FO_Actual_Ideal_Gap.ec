(* The only XOF premise compares two explicit games, not the desired
   correction probability to its own upper bound. No numerical claim. *)
require import AllCore R1_FO_Actual_Law R1_FO_Bad_Ideal_Gap
  R1_Ideal_N_Bad_Law R1_Correction_Bad_Marginal R1_PreChallenge_Hit.

lemma fo_actual_ideal_gap &m (eps_N : real) :
  0%r <= eps_N =>
  Pr[R1_FO_Actual_Law.ActualDirect.main() @ &m : res] -
    Pr[R1_Ideal_N_Bad_Law.SeededKG.main() @ &m : res.`2] <= eps_N =>
  Pr[R1_Correction_Bad_Marginal.BadAlone.main() @ &m : res] <=
    Pr[R1_Ideal_N_Bad_Law.BadAlone.main() @ &m : res] +
    R1_PreChallenge_Hit.eps_msg + eps_N.
proof.
move=> heps hgap.
have hfo := R1_FO_Actual_Law.fo_actual_direct_prob &m.
have hgapfo :
  Pr[R1_Correction_Bad_Marginal.BadAlone.main() @ &m : res] -
    Pr[R1_Ideal_N_Bad_Law.SeededKG.main() @ &m : res.`2] <= eps_N.
+ by rewrite hfo; exact hgap.
exact (R1_FO_Bad_Ideal_Gap.fo_bad_ideal_gap &m eps_N heps hgapfo).
qed.

lemma fo_actual_ideal_certificate &m (eps_N bound : real) :
  0%r <= eps_N =>
  Pr[R1_FO_Actual_Law.ActualDirect.main() @ &m : res] -
    Pr[R1_Ideal_N_Bad_Law.SeededKG.main() @ &m : res.`2] <= eps_N =>
  Pr[R1_Ideal_N_Bad_Law.BadAlone.main() @ &m : res] <= bound =>
  Pr[R1_Correction_Bad_Marginal.BadAlone.main() @ &m : res] <=
    bound + R1_PreChallenge_Hit.eps_msg + eps_N.
proof.
move=> heps hgap hbound.
have h := fo_actual_ideal_gap &m eps_N heps hgap.
by smt().
qed.
