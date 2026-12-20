(* Message-independent decryption noise for any serialized PKE key pair.
   This is a deterministic statement; no validity or sampler law is assumed. *)
require import AllCore R1_Ring R1_PKE_Algebra R1_PKE_Codec_Semantics.
require R1_Noise_Only_Deterministic.

op keypair_noise (pk : publickey) (sk : secretpke)
  (coins : bytes32) : R1_Ring.poly =
  let (encoded_t,rho) = pk in
  let a = matrix_from_rho rho in
  let s = decode_vector sk in
  let t = decode_vector encoded_t in
  let r = noise_vector coins 0 in
  let e1 = noise_vector coins 6 in
  let e2 = noise_poly coins 12 in
  let u = R1_PKE_Algebra.encrypt_u a r e1 in
  let v0 = R1_PKE_Algebra.encrypt_v t r e2 R1_Ring.zero in
  R1_PKE_Algebra.decrypt_raw s u v0.

op encryption_v (pk : publickey) (coins m : bytes32) : R1_Ring.poly =
  let (encoded_t,rho) = pk in
  let t = decode_vector encoded_t in
  let r = noise_vector coins 0 in
  let e2 = noise_poly coins 12 in
  R1_PKE_Algebra.encrypt_v t r e2 (message_poly m).

lemma encrypt_v_message (t r : R1_PKE_Algebra.vector)
  (e2 m : R1_Ring.poly) :
  R1_PKE_Algebra.encrypt_v t r e2 m =
  R1_Ring.add
    (R1_PKE_Algebra.encrypt_v t r e2 R1_Ring.zero) m.
proof.
rewrite /R1_PKE_Algebra.encrypt_v.
by rewrite /R1_Ring.add /R1_Ring.zero;
   smt(R1_Ring.R1.PolyReduce.ComRingDflInv.addrA
       R1_Ring.R1.PolyReduce.ComRingDflInv.add0r).
qed.

lemma raw_keypair_noise (s u t r : R1_PKE_Algebra.vector)
  (e2 m : R1_Ring.poly) :
  R1_PKE_Algebra.decrypt_raw s u (R1_PKE_Algebra.encrypt_v t r e2 m) =
  R1_Ring.add m
    (R1_PKE_Algebra.decrypt_raw s u
      (R1_PKE_Algebra.encrypt_v t r e2 R1_Ring.zero)).
proof.
rewrite encrypt_v_message R1_PKE_Algebra.decrypt_raw_additive.
by rewrite R1_Ring.add_comm.
qed.

lemma compressed_keypair_noise (s u t r : R1_PKE_Algebra.vector)
  (e2 m : R1_Ring.poly) :
  R1_PKE_Algebra.decrypt_raw s u
    (decompress_v5 (compress_v5
      (R1_PKE_Algebra.encrypt_v t r e2 m))) =
  R1_Ring.add
    (R1_Ring.add m
      (R1_PKE_Algebra.decrypt_raw s u
        (R1_PKE_Algebra.encrypt_v t r e2 R1_Ring.zero)))
    (compression_delta (R1_PKE_Algebra.encrypt_v t r e2 m)).
proof.
rewrite -compression_delta_identity.
rewrite R1_PKE_Algebra.decrypt_raw_additive.
by rewrite raw_keypair_noise.
qed.

lemma arbitrary_keypair_noise_form (pk : publickey) (sk : secretpke)
  (coins m : bytes32) :
  decrypt_total sk (enc_total coins pk m) =
  recover_message
    (R1_Ring.add
      (R1_Ring.add (message_poly m) (keypair_noise pk sk coins))
      (compression_delta (encryption_v pk coins m))).
proof.
case pk => encoded_t rho.
rewrite /decrypt_total /enc_total /keypair_noise /encryption_v /=.
rewrite R1_Noise_Only_Deterministic.codec_vector_roundtrip.
by smt(compressed_keypair_noise
       R1_Noise_Only_Deterministic.codec_vector_roundtrip).
qed.
