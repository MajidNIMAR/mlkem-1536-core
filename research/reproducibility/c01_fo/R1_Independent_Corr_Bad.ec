(* Deterministic failure-to-noise implication in the fully independent
   CBD correction experiment; no matrix or message distribution enters
   the bad event. *)
require import AllCore R1_Seeded_Correction R1_Ideal_N_Bad_Law
  R1_Compression_Delta R1_Decode_Safety R1_Noise_Only_Deterministic.
from JazzEC require import Array256.

lemma eta_plus_delta_radius
  (s e r e1 : R1_PKE_Algebra.vector)
  (e2 v : R1_PKE_Algebra.poly) :
  !R1_Ideal_N_Bad_Law.bad_eta s e r e1 e2 =>
  forall i, 0 <= i < 256 =>
    -1919 <= R1_Decode_Safety.centered_coeff
      (R1_Ring.add (R1_Noise_Only_Deterministic.noise_eta s e r e1 e2)
        (R1_PKE_Codec_Semantics.compression_delta v)) i <= 1919.
proof.
rewrite /R1_Ideal_N_Bad_Law.bad_eta negbK => hbound i hi.
pose n := R1_Noise_Only_Deterministic.noise_eta s e r e1 e2.
pose d := R1_PKE_Codec_Semantics.compression_delta v.
have hn := hbound i hi.
rewrite R1_Compression_Delta.centered_coeff_eq in hn.
have hd := R1_Compression_Delta.compression_delta_centered v i hi.
rewrite R1_Compression_Delta.centered_coeff_eq in hd.
have hnc := R1_RingCodec.coefficients_canonical n i hi.
have hdc := R1_RingCodec.coefficients_canonical d i hi.
have ha := R1_Signed_Noise_Bridge.coefficients_add_local n d i hi.
rewrite R1_Compression_Delta.centered_coeff_eq ha.
exact (R1_Signed_Noise_Bridge.centered_add_radius
  (R1_RingCodec.coefficients n).[i]
  (R1_RingCodec.coefficients d).[i]
  hnc hdc hn hd).
qed.

lemma correction_failure_eq_decoded
  (rho : R1_PKE_Codec_Semantics.bytes32)
  (s e r e1 : R1_PKE_Algebra.vector)
  (e2 : R1_PKE_Algebra.poly)
  (m : R1_PKE_Codec_Semantics.bytes32) :
  R1_Seeded_Correction.correction_failure rho s e r e1 e2 m =
  R1_Noise_Only_Deterministic.decoded_failure rho s e r e1 e2 m.
proof.
by rewrite /R1_Seeded_Correction.correction_failure
  /R1_Noise_Only_Deterministic.decoded_failure.
qed.

lemma correction_failure_implies_bad
  (rho : R1_PKE_Codec_Semantics.bytes32)
  (s e r e1 : R1_PKE_Algebra.vector)
  (e2 : R1_PKE_Algebra.poly)
  (m : R1_PKE_Codec_Semantics.bytes32) :
  R1_Seeded_Correction.correction_failure rho s e r e1 e2 m =>
  R1_Ideal_N_Bad_Law.bad_eta s e r e1 e2.
proof.
move=> hfail.
have hsafe : !R1_Ideal_N_Bad_Law.bad_eta s e r e1 e2 =>
  !R1_Noise_Only_Deterministic.decoded_failure rho s e r e1 e2 m.
+ move=> hnoise.
  pose a := R1_PKE_Codec_Semantics.matrix_from_rho rho.
  pose v := R1_PKE_Algebra.encrypt_v
    (R1_PKE_Algebra.key_t a s e) r e2
    (R1_PKE_Codec_Semantics.message_poly m).
  have hr := eta_plus_delta_radius s e r e1 e2 v hnoise.
  have hs := R1_Decode_Safety.recover_under_centered_noise m
    (R1_Ring.add
      (R1_Noise_Only_Deterministic.noise_eta s e r e1 e2)
      (R1_PKE_Codec_Semantics.compression_delta v)) hr.
  rewrite R1_Compression_Delta.decoded_failure_noise_direct.
  rewrite R1_Ring.add_assoc.
  rewrite /R1_PKE_Codec_Semantics.recover_message
    /R1_PKE_Codec_Semantics.message_poly.
  by rewrite hs.
rewrite correction_failure_eq_decoded in hfail.
by smt().
qed.

module IndependentCorrBad = {
  proc main() : bool * bool = {
    var rho, sigma, coins, m : R1_PKE_Codec_Semantics.bytes32;
    var s, e, r, e1 : R1_PKE_Algebra.vector;
    var e2 : R1_PKE_Algebra.poly;
    rho <$ R1_Seeded_Correction.d32;
    sigma <$ R1_Seeded_Correction.d32;
    coins <$ R1_Seeded_Correction.d32;
    m <$ R1_Seeded_Correction.d32;
    s <$ R1_Seeded_Correction.dnoise_vector;
    e <$ R1_Seeded_Correction.dnoise_vector;
    r <$ R1_Seeded_Correction.dnoise_vector;
    e1 <$ R1_Seeded_Correction.dnoise_vector;
    e2 <$ R1_Seeded_Correction.dnoise_poly;
    return (R1_Seeded_Correction.correction_failure rho s e r e1 e2 m,
      R1_Ideal_N_Bad_Law.bad_eta s e r e1 e2);
  }
}.

lemma independent_corr_bad_pointwise :
  hoare[IndependentCorrBad.main : true ==> res.`1 => res.`2].
proof.
proc.
wp.
do 9! rnd.
skip => />.
move=> rho _ sigma _ coins _ m _ s _ e _ r _ e1 _ e2 _ hfail.
exact (correction_failure_implies_bad rho s e r e1 e2 m hfail).
qed.

lemma independent_corr_bad_fail_le_bad &m :
  Pr[IndependentCorrBad.main() @ &m : res.`1] <=
  Pr[IndependentCorrBad.main() @ &m : res.`2].
proof.
have hpoint := independent_corr_bad_pointwise.
have hzero :
  Pr[IndependentCorrBad.main() @ &m : res.`1 /\ !res.`2] = 0%r.
+ byphoare (_ : true ==> res.`1 /\ !res.`2) => //.
  hoare.
  conseq hpoint => /#.
have hsplit :
  Pr[IndependentCorrBad.main() @ &m : res.`1] =
  Pr[IndependentCorrBad.main() @ &m : res.`1 /\ res.`2] +
  Pr[IndependentCorrBad.main() @ &m : res.`1 /\ !res.`2].
+ by rewrite Pr[mu_split res.`2] => /#.
have hsub :
  Pr[IndependentCorrBad.main() @ &m : res.`1 /\ res.`2] <=
  Pr[IndependentCorrBad.main() @ &m : res.`2].
+ by rewrite Pr[mu_sub] => /#.
by smt().
qed.

lemma independent_corr_bad_failure_eq &m :
  Pr[R1_Seeded_Correction.IndependentCorr.main() @ &m : res.`2] =
  Pr[IndependentCorrBad.main() @ &m : res.`1].
proof.
byequiv (: true ==> (res.`2){1} = (res.`1){2}) => //.
proc.
by auto => />; smt().
by smt().
qed.

lemma independent_corr_bad_marginal &m :
  Pr[IndependentCorrBad.main() @ &m : res.`2] =
  Pr[R1_Ideal_N_Bad_Law.BadAlone.main() @ &m : res].
proof.
byequiv (: true ==> (res.`2){1} = res{2}) => //.
proc.
wp.
do 5! rnd.
do 4! rnd{1}.
by auto => />; smt(R1_FO_Explicit.d32_ll
  R1_Seeded_Correction.dnoise_poly_ll
  R1_Seeded_Correction.dnoise_vector_ll).
qed.

lemma independent_corr_failure_le_bad_alone &m :
  Pr[R1_Seeded_Correction.IndependentCorr.main() @ &m : res.`2] <=
  Pr[R1_Ideal_N_Bad_Law.BadAlone.main() @ &m : res].
proof.
rewrite (independent_corr_bad_failure_eq &m).
have h := independent_corr_bad_fail_le_bad &m.
rewrite (independent_corr_bad_marginal &m) in h.
exact h.
qed.
