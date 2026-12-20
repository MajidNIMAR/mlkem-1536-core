(* Pointwise CBD(3)-byte instantiation of the exact signed-noise bridge.
   This is independent of claims about fixed SHAKE output distributions. *)
require import AllCore IntDiv R1_Convolution_Base R1_Convolution_Noise R1_Seeded_Correction
  R1_Sampler_Core.
from Jasmin require import JWord.
from JazzEC require import Array192 Array256.

op signed_cbd (b : W8.t Array192.t) : int Array256.t =
  Array256.init (fun j => R1_Sampler_Core.cbd3_coeff b j).

lemma poly_of_noise_bytes_signed (b : W8.t Array192.t) :
  R1_Seeded_Correction.poly_of_noise_bytes b =
  R1_RingCodec.of_coefficients (signed_cbd b).
proof.
apply/R1_Ring.R1.PolyReduce.polyXnD1_eqP => j hj.
rewrite /R1_Seeded_Correction.poly_of_noise_bytes
  !R1_RingCodec.of_coefficientsE //.
rewrite /signed_cbd !Array256.initiE //.
apply/R1_Ring.R1.Zp.eq_inzmod.
rewrite /R1_Sampler_Core.cbd3_canonical /R1_Sampler_Core.q.
by smt(modzDr).
qed.

op byte_noise_vector (b : int -> W8.t Array192.t) :
  R1_PKE_Algebra.vector =
  R1_PKE_Algebra.M6.Vector.offunv
    (fun row => R1_Seeded_Correction.poly_of_noise_bytes (b row)).

lemma byte_noise_vector_signed (b : int -> W8.t Array192.t) :
  byte_noise_vector b =
  vector_of_coeff_arrays (fun row => signed_cbd (b row)).
proof.
apply/R1_PKE_Algebra.M6.Vector.eq_vectorP => row hrow.
rewrite /byte_noise_vector /vector_of_coeff_arrays
  !R1_PKE_Algebra.M6.Vector.offunvE //=.
by rewrite poly_of_noise_bytes_signed.
qed.

lemma cbd_bytes_noise_signed_mod
  (s e r e1 : int -> W8.t Array192.t) (e2 : W8.t Array192.t) j :
  0 <= j < 256 =>
  (R1_RingCodec.coefficients
    (R1_Noise_Only_Deterministic.noise_eta
      (byte_noise_vector s) (byte_noise_vector e)
      (byte_noise_vector r) (byte_noise_vector e1)
      (R1_Seeded_Correction.poly_of_noise_bytes e2))).[j] =
  signed_noise_arrays
    (fun row => signed_cbd (s row))
    (fun row => signed_cbd (e row))
    (fun row => signed_cbd (r row))
    (fun row => signed_cbd (e1 row))
    (signed_cbd e2) j %% 7681.
proof.
move=> hj.
rewrite !byte_noise_vector_signed poly_of_noise_bytes_signed.
exact (noise_arrays_signed_mod
  (fun row => signed_cbd (s row))
  (fun row => signed_cbd (e row))
  (fun row => signed_cbd (r row))
  (fun row => signed_cbd (e1 row))
  (signed_cbd e2) j hj).
qed.
