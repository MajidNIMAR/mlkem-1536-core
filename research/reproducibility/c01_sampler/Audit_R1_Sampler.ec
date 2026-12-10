(* Separate import and theorem-statement audit of the sampler model. *)
require import AllCore List R1_Sampler_Core R1_Matrix_Cap R1_Noise_Adapter.
from JazzEC require import Array256.

print R1_Sampler_Core.candidate_range.
print R1_Sampler_Core.capped_row_success.
print R1_Sampler_Core.capped_row_failure.
print R1_Sampler_Core.capped_row_size.
print R1_Sampler_Core.bit_at_range.
print R1_Sampler_Core.cbd3_coeff_range.
print R1_Sampler_Core.cbd3_canonical_exact.
print R1_Sampler_Core.nonce_disjoint.
print R1_Sampler_Core.matrix_index_injective.
print R1_Matrix_Cap.capped_matrix_row_size.
print R1_Matrix_Cap.capped_row_matches_first_accepted.
print R1_Noise_Adapter.noise_poly_coefficient.
print R1_Noise_Adapter.keygen_nonce_schedule.

lemma independent_capped_size rho i j :
  size (R1_Matrix_Cap.capped_matrix_row rho i j) = 256.
proof. by apply R1_Matrix_Cap.capped_matrix_row_size. qed.

lemma independent_noise_range seed nonce j :
  0 <= j < 256 =>
  0 <= (R1_Noise_Adapter.noise_coefficients seed nonce).[j] < 7681.
proof. by apply R1_Noise_Adapter.noise_coefficients_range. qed.

print independent_capped_size.
print independent_noise_range.
