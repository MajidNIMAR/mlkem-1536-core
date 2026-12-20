(* Honest KeyGen specialization of the arbitrary-key noise identity.
   No probability or sampler law is assumed. *)
require import AllCore R1_Ring R1_PKE_Algebra R1_PKE_Codec_Semantics
  R1_Noise_Only_Deterministic R1_Arbitrary_Key_Noise.

lemma honest_keypair_noise (rho : bytes32)
  (s e : R1_PKE_Algebra.vector) (coins : bytes32) :
  R1_Arbitrary_Key_Noise.keypair_noise
    (encode_vector
      (R1_PKE_Algebra.key_t (matrix_from_rho rho) s e),rho)
    (encode_vector s) coins =
  R1_Noise_Only_Deterministic.noise_eta s e
    (noise_vector coins 0) (noise_vector coins 6)
    (noise_poly coins 12).
proof.
rewrite /R1_Arbitrary_Key_Noise.keypair_noise /=.
rewrite !R1_Noise_Only_Deterministic.codec_vector_roundtrip.
rewrite R1_Noise_Only_Deterministic.raw_noise_identity.
by rewrite /R1_Ring.add /R1_Ring.zero;
   smt(R1_Ring.R1.PolyReduce.ComRingDflInv.addrC
       R1_Ring.R1.PolyReduce.ComRingDflInv.add0r).
qed.

lemma keygen_noise (d coins : bytes32) :
  R1_Arbitrary_Key_Noise.keypair_noise
    (kg_total d).`1 (kg_total d).`2 coins =
  let (rho,sigma) = kg_expand d in
  R1_Noise_Only_Deterministic.noise_eta
    (noise_vector sigma 0) (noise_vector sigma 6)
    (noise_vector coins 0) (noise_vector coins 6)
    (noise_poly coins 12).
proof.
rewrite /kg_total.
case (kg_expand d) => rho sigma /=.
by rewrite honest_keypair_noise.
qed.
