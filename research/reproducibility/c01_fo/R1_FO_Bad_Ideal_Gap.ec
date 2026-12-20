(* Exact deterministic noise view of the FO correction marginal, followed
   by a symbolic game-distance interface. No claim about fixed SHAKE. *)
require import AllCore R1_Correction_Bad_Marginal R1_Ideal_N_Bad_Law
  R1_PreChallenge_Hit.

lemma fo_bad_honest_noise
  (d coins : R1_PKE_Codec_Semantics.bytes32) :
  R1_Correction_Bad_Marginal.bad_noise
    (R1_PKE_Codec_Semantics.kg_total d).`1
    (R1_PKE_Codec_Semantics.kg_total d).`2 coins =
  let sigma = (R1_PKE_Codec_Semantics.kg_expand d).`2 in
  R1_Ideal_N_Bad_Law.bad_eta
    (R1_PKE_Codec_Semantics.noise_vector sigma 0)
    (R1_PKE_Codec_Semantics.noise_vector sigma 6)
    (R1_PKE_Codec_Semantics.noise_vector coins 0)
    (R1_PKE_Codec_Semantics.noise_vector coins 6)
    (R1_PKE_Codec_Semantics.noise_poly coins 12).
proof.
rewrite /R1_Correction_Bad_Marginal.bad_noise
  /R1_PKE_Codec_Semantics.kg_total.
case (R1_PKE_Codec_Semantics.kg_expand d) => rho sigma /=.
by rewrite R1_Ideal_N_Bad_Law.honest_bad_eq.
qed.

(* Fixed declared R1 operators under the actual sigma law. Expanding the
   four vectors yields N(sigma,0..11) and N(coins,0..12): 25 outputs. *)
module ActualNoiseBad = {
  proc main() : bool = {
    var d, coins, sigma : R1_PKE_Codec_Semantics.bytes32;
    d <$ R1_FO_Codec_Adapter.d32;
    sigma <- (R1_PKE_Codec_Semantics.kg_expand d).`2;
    coins <$ R1_FO_Codec_Adapter.d32;
    return R1_Ideal_N_Bad_Law.bad_eta
      (R1_PKE_Codec_Semantics.noise_vector sigma 0)
      (R1_PKE_Codec_Semantics.noise_vector sigma 6)
      (R1_PKE_Codec_Semantics.noise_vector coins 0)
      (R1_PKE_Codec_Semantics.noise_vector coins 6)
      (R1_PKE_Codec_Semantics.noise_poly coins 12);
  }
}.

lemma fo_bad_ideal_gap &m (eps_N : real) :
  0%r <= eps_N =>
  Pr[R1_Correction_Bad_Marginal.BadAlone.main() @ &m : res] -
    Pr[R1_Ideal_N_Bad_Law.SeededKG.main() @ &m : res.`2] <= eps_N =>
  Pr[R1_Correction_Bad_Marginal.BadAlone.main() @ &m : res] <=
    Pr[R1_Ideal_N_Bad_Law.BadAlone.main() @ &m : res] +
    R1_PreChallenge_Hit.eps_msg + eps_N.
proof.
move=> heps hgap.
have hmodel := R1_Ideal_N_Bad_Law.ideal_n_bad_bound &m.
by smt().
qed.

lemma fo_bad_ideal_certificate &m (eps_N bound : real) :
  0%r <= eps_N =>
  Pr[R1_Correction_Bad_Marginal.BadAlone.main() @ &m : res] -
    Pr[R1_Ideal_N_Bad_Law.SeededKG.main() @ &m : res.`2] <= eps_N =>
  Pr[R1_Ideal_N_Bad_Law.BadAlone.main() @ &m : res] <= bound =>
  Pr[R1_Correction_Bad_Marginal.BadAlone.main() @ &m : res] <=
    bound + R1_PreChallenge_Hit.eps_msg + eps_N.
proof.
move=> heps hgap hcert.
have h := fo_bad_ideal_gap &m eps_N heps hgap.
by smt().
qed.
