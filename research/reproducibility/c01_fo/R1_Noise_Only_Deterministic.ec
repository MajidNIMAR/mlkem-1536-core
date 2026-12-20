(* Exact deterministic cancellation of the matrix and message-independent
   precompression PKE noise. No probabilistic sampler assumption. *)
require import AllCore R1_Ring R1_PKE_Algebra R1_PKE_Codec_Semantics.
require R1_VectorCodec.

op noise_eta (s e r e1 : R1_PKE_Algebra.vector)
  (e2 : R1_PKE_Algebra.poly) : R1_PKE_Algebra.poly =
  R1_Ring.add (R1_Ring.add (R1_PKE_Algebra.dot e r) e2)
    (R1_Ring.neg (R1_PKE_Algebra.dot s e1)).

lemma raw_noise_identity (a : R1_PKE_Algebra.matrix)
  (s e r e1 : R1_PKE_Algebra.vector)
  (e2 m : R1_PKE_Algebra.poly) :
  R1_PKE_Algebra.decrypt_raw s
    (R1_PKE_Algebra.encrypt_u a r e1)
    (R1_PKE_Algebra.encrypt_v
      (R1_PKE_Algebra.key_t a s e) r e2 m) =
  R1_Ring.add m (noise_eta s e r e1 e2).
proof.
rewrite /noise_eta R1_PKE_Algebra.decryption_error_identity.
by smt(R1_Ring.add_assoc).
qed.

lemma compressed_noise_identity (a : R1_PKE_Algebra.matrix)
  (s e r e1 : R1_PKE_Algebra.vector)
  (e2 m : R1_PKE_Algebra.poly) :
  let u = R1_PKE_Algebra.encrypt_u a r e1 in
  let v = R1_PKE_Algebra.encrypt_v
    (R1_PKE_Algebra.key_t a s e) r e2 m in
  R1_PKE_Algebra.decrypt_raw s u
    (decompress_v5 (compress_v5 v)) =
  R1_Ring.add (R1_Ring.add m (noise_eta s e r e1 e2))
    (compression_delta v).
proof.
move=> /=.
rewrite -compression_delta_identity.
rewrite R1_PKE_Algebra.decrypt_raw_additive.
by rewrite raw_noise_identity.
qed.

lemma compressed_noise_direct (a : R1_PKE_Algebra.matrix)
  (s e r e1 : R1_PKE_Algebra.vector)
  (e2 m : R1_PKE_Algebra.poly) :
  R1_PKE_Algebra.decrypt_raw s
    (R1_PKE_Algebra.encrypt_u a r e1)
    (decompress_v5 (compress_v5
      (R1_PKE_Algebra.encrypt_v
        (R1_PKE_Algebra.key_t a s e) r e2 m))) =
  R1_Ring.add (R1_Ring.add m (noise_eta s e r e1 e2))
    (compression_delta
      (R1_PKE_Algebra.encrypt_v
        (R1_PKE_Algebra.key_t a s e) r e2 m)).
proof.
by exact (compressed_noise_identity a s e r e1 e2 m).
qed.

lemma codec_vector_roundtrip (x : R1_PKE_Algebra.vector) :
  decode_vector (encode_vector x) = x.
proof.
by exact (R1_VectorCodec.decode_vector_encode_vector x).
qed.

op decoded_failure (rho : bytes32)
  (s e r e1 : R1_PKE_Algebra.vector)
  (e2 : R1_PKE_Algebra.poly) (m : bytes32) : bool =
  let a = matrix_from_rho rho in
  let t = decode_vector (encode_vector (R1_PKE_Algebra.key_t a s e)) in
  let u = encode_vector (R1_PKE_Algebra.encrypt_u a r e1) in
  let v = compress_v5 (R1_PKE_Algebra.encrypt_v t r e2 (message_poly m)) in
  decrypt_total (encode_vector s) (u,v) <> m.

lemma decoded_failure_noise_form (rho : bytes32)
  (s e r e1 : R1_PKE_Algebra.vector)
  (e2 : R1_PKE_Algebra.poly) (m : bytes32) :
  let a = matrix_from_rho rho in
  let v = R1_PKE_Algebra.encrypt_v
    (R1_PKE_Algebra.key_t a s e) r e2 (message_poly m) in
  decoded_failure rho s e r e1 e2 m =
    (recover_message
      (R1_Ring.add
        (R1_Ring.add (message_poly m) (noise_eta s e r e1 e2))
        (compression_delta v)) <> m).
proof.
rewrite /decoded_failure /decrypt_total /=.
rewrite !codec_vector_roundtrip.
by rewrite compressed_noise_direct.
qed.
