(* Exact signed-integer congruence for the precompression R1 noise. *)
require import AllCore IntDiv R1_Convolution_Base.
from JazzEC require import Array256.

op signed_noise_arrays
  (s e r e1 : int -> int Array256.t) (e2 : int Array256.t)
  (j : int) : int =
  signed_dot_arrays e r j + e2.[j] - signed_dot_arrays s e1 j.

lemma mod_sum_sub (a b c : int) :
  (((a %% 7681 + b %% 7681) %% 7681) +
    (-(c %% 7681)) %% 7681) %% 7681 =
  (a + b - c) %% 7681.
proof.
by smt(modzDml modzDmr modzNm).
qed.

lemma mod_sum_sub_simple (a b c : int) :
  (a %% 7681 + b %% 7681 - c %% 7681) %% 7681 =
  (a + b - c) %% 7681.
proof.
by smt(modzDml modzDmr).
qed.

lemma generic_noise_mod
  (s e r e1 : R1_PKE_Algebra.vector) (e2 : R1_Ring.poly) j :
  0 <= j < 256 =>
  (R1_RingCodec.coefficients
    (R1_Noise_Only_Deterministic.noise_eta s e r e1 e2)).[j] =
  ((R1_RingCodec.coefficients (R1_PKE_Algebra.dot e r)).[j] +
   (R1_RingCodec.coefficients e2).[j] -
   (R1_RingCodec.coefficients (R1_PKE_Algebra.dot s e1)).[j]) %% 7681.
proof.
move=> hj.
rewrite /R1_Noise_Only_Deterministic.noise_eta.
rewrite coefficients_add_local // coefficients_add_local //
  coefficients_neg_local //.
pose a := (R1_RingCodec.coefficients (R1_PKE_Algebra.dot e r)).[j].
pose b := (R1_RingCodec.coefficients e2).[j].
pose c := (R1_RingCodec.coefficients (R1_PKE_Algebra.dot s e1)).[j].
have ha : 0 <= a < 7681
  by exact (R1_RingCodec.coefficients_canonical (R1_PKE_Algebra.dot e r) j hj).
have hb : 0 <= b < 7681
  by exact (R1_RingCodec.coefficients_canonical e2 j hj).
have hc : 0 <= c < 7681
  by exact (R1_RingCodec.coefficients_canonical (R1_PKE_Algebra.dot s e1) j hj).
have hma : a %% 7681 = a by smt(pmod_small).
have hmb : b %% 7681 = b by smt(pmod_small).
have hmc : c %% 7681 = c by smt(pmod_small).
have h := mod_sum_sub a b c.
rewrite hma hmb hmc in h.
exact h.
qed.

lemma noise_arrays_signed_mod
  (s e r e1 : int -> int Array256.t) (e2 : int Array256.t) j :
  0 <= j < 256 =>
  (R1_RingCodec.coefficients
    (R1_Noise_Only_Deterministic.noise_eta
      (vector_of_coeff_arrays s)
      (vector_of_coeff_arrays e)
      (vector_of_coeff_arrays r)
      (vector_of_coeff_arrays e1)
      (R1_RingCodec.of_coefficients e2))).[j] =
  signed_noise_arrays s e r e1 e2 j %% 7681.
proof.
move=> hj.
rewrite (generic_noise_mod
  (vector_of_coeff_arrays s)
  (vector_of_coeff_arrays e)
  (vector_of_coeff_arrays r)
  (vector_of_coeff_arrays e1)
  (R1_RingCodec.of_coefficients e2) j hj).
rewrite (dot_arrays_signed_mod e r j hj)
  (dot_arrays_signed_mod s e1 j hj)
  (coefficients_of_int_mod e2 j hj).
rewrite /signed_noise_arrays.
exact (mod_sum_sub_simple (signed_dot_arrays e r j) e2.[j]
  (signed_dot_arrays s e1 j)).
qed.
