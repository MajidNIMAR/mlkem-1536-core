(* Exact coefficient relation for the five-bit compression residual. *)
require import AllCore IntDiv R1_Signed_Noise_Bridge.
require import R1_Decode_Safety.
require R1_PolyCompression R1_Quantize.
from JazzEC require import Array256.

lemma modular_sub_step (x y z : int) :
  z = (-y) %% 7681 =>
  (x+z) %% 7681 = (x-y) %% 7681.
proof.
move=> ->.
by rewrite modzDmr.
qed.

lemma compression_delta_poly_mod (v : R1_Ring.poly) i :
  0 <= i < 256 =>
  (R1_RingCodec.coefficients
    (R1_Ring.add
      (R1_PolyCompression.decompress_v5
        (R1_PolyCompression.compress_v5 v))
      (R1_Ring.neg v))).[i] =
  R1_Quantize.residual5 (R1_RingCodec.coefficients v).[i].
proof.
move=> hi.
have hadd := R1_Signed_Noise_Bridge.coefficients_add_local
  (R1_PolyCompression.decompress_v5
    (R1_PolyCompression.compress_v5 v))
  (R1_Ring.neg v) i hi.
have hneg := R1_Signed_Noise_Bridge.coefficients_neg v i hi.
have hstep := modular_sub_step
  (R1_RingCodec.coefficients
    (R1_PolyCompression.decompress_v5
      (R1_PolyCompression.compress_v5 v))).[i]
  (R1_RingCodec.coefficients v).[i]
  (R1_RingCodec.coefficients (R1_Ring.neg v)).[i] hneg.
have hres := R1_PolyCompression.coefficient_residual5_exact v i hi.
by smt().
qed.

lemma compression_delta_mod (v : R1_Ring.poly) i :
  0 <= i < 256 =>
  (R1_RingCodec.coefficients
    (R1_PKE_Codec_Semantics.compression_delta v)).[i] =
  R1_Quantize.residual5 (R1_RingCodec.coefficients v).[i].
proof.
move=> hi.
by exact (compression_delta_poly_mod v i hi).
qed.

lemma compression_delta_centered (v : R1_Ring.poly) i :
  0 <= i < 256 =>
  -120 <= R1_Decode_Safety.centered_coeff
    (R1_PKE_Codec_Semantics.compression_delta v) i <= 120.
proof.
move=> hi.
have hm := compression_delta_mod v i hi.
have hx := R1_RingCodec.coefficients_canonical v i hi.
have hb := R1_Quantize.centered_residual5_bound
  (R1_RingCodec.coefficients v).[i] hx.
rewrite /R1_Quantize.centered_residual5 in hb.
rewrite /R1_Decode_Safety.centered_coeff hm.
exact hb.
qed.

lemma centered_coeff_eq (p : R1_Ring.poly) i :
  R1_Decode_Safety.centered_coeff p i =
  R1_Signed_Noise_Bridge.center_mod
    (R1_RingCodec.coefficients p).[i].
proof.
by rewrite /R1_Decode_Safety.centered_coeff
  /R1_Signed_Noise_Bridge.center_mod.
qed.

lemma signed_noise_plus_delta_radius
  (s e r e1 : R1_PKE_Algebra.vector)
  (e2 v : R1_Ring.poly) (b : int Array256.t) :
  R1_Signed_Noise_Bridge.signed_noise_congruent s e r e1 e2 b =>
  (forall i, 0 <= i < 256 => -1799 <= b.[i] <= 1799) =>
  forall i, 0 <= i < 256 =>
    -1919 <= R1_Decode_Safety.centered_coeff
      (R1_Ring.add
        (R1_Noise_Only_Deterministic.noise_eta s e r e1 e2)
        (R1_PKE_Codec_Semantics.compression_delta v)) i <= 1919.
proof.
move=> hcon hbound i hi.
pose n := R1_Noise_Only_Deterministic.noise_eta s e r e1 e2.
pose d := R1_PKE_Codec_Semantics.compression_delta v.
have hn := R1_Signed_Noise_Bridge.signed_noise_radius
  s e r e1 e2 b hcon hbound i hi.
have hd := compression_delta_centered v i hi.
rewrite centered_coeff_eq in hd.
have hnc := R1_RingCodec.coefficients_canonical n i hi.
have hdc := R1_RingCodec.coefficients_canonical d i hi.
have ha := R1_Signed_Noise_Bridge.coefficients_add_local n d i hi.
rewrite centered_coeff_eq ha.
exact (R1_Signed_Noise_Bridge.centered_add_radius
  (R1_RingCodec.coefficients n).[i]
  (R1_RingCodec.coefficients d).[i]
  hnc hdc hn hd).
qed.

lemma decoded_failure_noise_direct (rho : R1_PKE_Codec_Semantics.bytes32)
  (s e r e1 : R1_PKE_Algebra.vector)
  (e2 : R1_Ring.poly) (m : R1_PKE_Codec_Semantics.bytes32) :
  R1_Noise_Only_Deterministic.decoded_failure rho s e r e1 e2 m =
  (R1_PKE_Codec_Semantics.recover_message
    (R1_Ring.add
      (R1_Ring.add
        (R1_PKE_Codec_Semantics.message_poly m)
        (R1_Noise_Only_Deterministic.noise_eta s e r e1 e2))
      (R1_PKE_Codec_Semantics.compression_delta
        (R1_PKE_Algebra.encrypt_v
          (R1_PKE_Algebra.key_t
            (R1_PKE_Codec_Semantics.matrix_from_rho rho) s e)
          r e2 (R1_PKE_Codec_Semantics.message_poly m)))) <> m).
proof.
by exact (R1_Noise_Only_Deterministic.decoded_failure_noise_form
  rho s e r e1 e2 m).
qed.

lemma honest_decoding_safe (rho : R1_PKE_Codec_Semantics.bytes32)
  (s e r e1 : R1_PKE_Algebra.vector)
  (e2 : R1_Ring.poly) (m : R1_PKE_Codec_Semantics.bytes32)
  (b : int Array256.t) :
  R1_Signed_Noise_Bridge.signed_noise_congruent s e r e1 e2 b =>
  (forall i, 0 <= i < 256 => -1799 <= b.[i] <= 1799) =>
  !R1_Noise_Only_Deterministic.decoded_failure rho s e r e1 e2 m.
proof.
move=> hcon hbound.
pose a := R1_PKE_Codec_Semantics.matrix_from_rho rho.
pose v := R1_PKE_Algebra.encrypt_v
  (R1_PKE_Algebra.key_t a s e) r e2
  (R1_PKE_Codec_Semantics.message_poly m).
have hr := signed_noise_plus_delta_radius s e r e1 e2 v b
  hcon hbound.
have hs := R1_Decode_Safety.recover_under_centered_noise m
  (R1_Ring.add
    (R1_Noise_Only_Deterministic.noise_eta s e r e1 e2)
    (R1_PKE_Codec_Semantics.compression_delta v)) hr.
rewrite decoded_failure_noise_direct.
rewrite R1_Ring.add_assoc.
rewrite /R1_PKE_Codec_Semantics.recover_message
  /R1_PKE_Codec_Semantics.message_poly.
by rewrite hs.
qed.

op signed_bad (b : int Array256.t) : bool =
  ! (forall i, 0 <= i < 256 => -1799 <= b.[i] <= 1799).

lemma honest_failure_implies_signed_bad
  (rho : R1_PKE_Codec_Semantics.bytes32)
  (s e r e1 : R1_PKE_Algebra.vector)
  (e2 : R1_Ring.poly) (m : R1_PKE_Codec_Semantics.bytes32)
  (b : int Array256.t) :
  R1_Signed_Noise_Bridge.signed_noise_congruent s e r e1 e2 b =>
  R1_Noise_Only_Deterministic.decoded_failure rho s e r e1 e2 m =>
  signed_bad b.
proof.
move=> hcon hfail.
rewrite /signed_bad.
have hsafe := honest_decoding_safe rho s e r e1 e2 m b hcon.
by smt().
qed.
