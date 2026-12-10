(* A total 512-candidate comparison for the unbounded R1 matrix sampler.
   xof_a_prefix is a declared SHAKE128 byte interface. The actual Rust
   sampler has no cap; this model agrees only on the explicit success event. *)
require import AllCore IntDiv List R1_Sampler_Core.
from Jasmin require import JWord.
from JazzEC require import Array32 Array1024.

type bytes32 = W8.t Array32.t.
op xof_a_prefix : bytes32 -> int -> int -> W8.t Array1024.t.

op candidate_at (rho : bytes32) (i j k : int) : int =
  R1_Sampler_Core.candidate
    (xof_a_prefix rho i j).[2*k]
    (xof_a_prefix rho i j).[2*k+1].

op candidates (rho : bytes32) (i j : int) : int list =
  map (candidate_at rho i j) (iota_ 0 512).

op cap_success (rho : bytes32) (i j : int) : bool =
  256 <= size (R1_Sampler_Core.accepted (candidates rho i j)).

op capped_matrix_row (rho : bytes32) (i j : int) : int list =
  R1_Sampler_Core.capped_row (candidates rho i j).

lemma candidate_at_range rho i j k :
  0 <= k < 512 => 0 <= candidate_at rho i j k < 8192.
proof.
move=> hk; rewrite /candidate_at.
by apply R1_Sampler_Core.candidate_range.
qed.

lemma capped_matrix_row_size rho i j :
  size (capped_matrix_row rho i j) = 256.
proof. by rewrite /capped_matrix_row R1_Sampler_Core.capped_row_size. qed.

lemma capped_row_matches_first_accepted rho i j :
  cap_success rho i j =>
  capped_matrix_row rho i j =
  take 256 (R1_Sampler_Core.accepted (candidates rho i j)).
proof.
rewrite /cap_success /capped_matrix_row.
by apply R1_Sampler_Core.capped_row_success.
qed.

lemma capped_row_fallback rho i j :
  ! cap_success rho i j =>
  capped_matrix_row rho i j = nseq 256 0.
proof.
rewrite /cap_success /capped_matrix_row.
move=> h.
apply R1_Sampler_Core.capped_row_failure.
by smt().
qed.

