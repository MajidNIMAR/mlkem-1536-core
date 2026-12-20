(* Uniform deterministic correction implication for any serialized PKE key
   pair. No validity premise or sampling law. *)
require import AllCore R1_Compression_Delta R1_Arbitrary_Key_Noise.
from JazzEC require import Array256.

op bad_noise (pk : R1_PKE_Codec_Semantics.publickey)
  (sk : R1_PKE_Codec_Semantics.secretpke)
  (coins : R1_PKE_Codec_Semantics.bytes32) : bool =
  ! (forall i, 0 <= i < 256 =>
     -1799 <= R1_Decode_Safety.centered_coeff
       (R1_Arbitrary_Key_Noise.keypair_noise pk sk coins) i <= 1799).

lemma keypair_noise_plus_delta_radius
  (pk : R1_PKE_Codec_Semantics.publickey)
  (sk : R1_PKE_Codec_Semantics.secretpke)
  (coins m : R1_PKE_Codec_Semantics.bytes32) :
  (forall i, 0 <= i < 256 =>
    -1799 <= R1_Decode_Safety.centered_coeff
      (R1_Arbitrary_Key_Noise.keypair_noise pk sk coins) i <= 1799) =>
  forall i, 0 <= i < 256 =>
    -1919 <= R1_Decode_Safety.centered_coeff
      (R1_Ring.add (R1_Arbitrary_Key_Noise.keypair_noise pk sk coins)
        (R1_PKE_Codec_Semantics.compression_delta
          (R1_Arbitrary_Key_Noise.encryption_v pk coins m))) i <= 1919.
proof.
move=> hbound i hi.
pose n := R1_Arbitrary_Key_Noise.keypair_noise pk sk coins.
pose d := R1_PKE_Codec_Semantics.compression_delta
  (R1_Arbitrary_Key_Noise.encryption_v pk coins m).
have hn := hbound i hi.
rewrite R1_Compression_Delta.centered_coeff_eq in hn.
have hd := R1_Compression_Delta.compression_delta_centered
  (R1_Arbitrary_Key_Noise.encryption_v pk coins m) i hi.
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

lemma arbitrary_decoding_safe
  (pk : R1_PKE_Codec_Semantics.publickey)
  (sk : R1_PKE_Codec_Semantics.secretpke)
  (coins m : R1_PKE_Codec_Semantics.bytes32) :
  (forall i, 0 <= i < 256 =>
    -1799 <= R1_Decode_Safety.centered_coeff
      (R1_Arbitrary_Key_Noise.keypair_noise pk sk coins) i <= 1799) =>
  R1_PKE_Codec_Semantics.decrypt_total sk
    (R1_PKE_Codec_Semantics.enc_total coins pk m) = m.
proof.
move=> hbound.
have hr := keypair_noise_plus_delta_radius pk sk coins m hbound.
have hs := R1_Decode_Safety.recover_under_centered_noise m
  (R1_Ring.add (R1_Arbitrary_Key_Noise.keypair_noise pk sk coins)
    (R1_PKE_Codec_Semantics.compression_delta
      (R1_Arbitrary_Key_Noise.encryption_v pk coins m))) hr.
rewrite R1_Arbitrary_Key_Noise.arbitrary_keypair_noise_form
  R1_Ring.add_assoc.
rewrite /R1_PKE_Codec_Semantics.recover_message
  /R1_PKE_Codec_Semantics.message_poly.
by rewrite hs.
qed.

lemma arbitrary_failure_implies_bad
  (pk : R1_PKE_Codec_Semantics.publickey)
  (sk : R1_PKE_Codec_Semantics.secretpke)
  (coins m : R1_PKE_Codec_Semantics.bytes32) :
  R1_PKE_Codec_Semantics.dec_total sk
    (R1_PKE_Codec_Semantics.enc_total coins pk m) <> Some m =>
  bad_noise pk sk coins.
proof.
rewrite /R1_PKE_Codec_Semantics.dec_total /bad_noise.
have hsafe := arbitrary_decoding_safe pk sk coins m.
by smt().
qed.
