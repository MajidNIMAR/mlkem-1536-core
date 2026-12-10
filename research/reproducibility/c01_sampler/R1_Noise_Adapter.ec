(* Exact R1 CBD(3) conversion from the 192 bytes of the N XOF role.
   noise_bytes is a declared interface for tagged SHAKE256; no distribution
   or fixed-function guarantee is attached to it. *)
require import AllCore R1_Sampler_Core R1_RingCodec R1_PKE_Algebra.
from Jasmin require import JWord.
from JazzEC require import Array32 Array192 Array256.
import R1_PKE_Algebra.M6.Vector.

type bytes32 = W8.t Array32.t.
op noise_bytes : bytes32 -> int -> W8.t Array192.t.

op noise_coefficients (seed : bytes32) (nonce : int) : int Array256.t =
  Array256.init (fun j =>
    R1_Sampler_Core.cbd3_canonical (noise_bytes seed nonce) j).

op noise_poly (seed : bytes32) (nonce : int) : R1_Ring.poly =
  R1_RingCodec.of_coefficients (noise_coefficients seed nonce).

lemma noise_coefficientsE seed nonce j :
  0 <= j < 256 =>
  (noise_coefficients seed nonce).[j] =
    R1_Sampler_Core.cbd3_canonical (noise_bytes seed nonce) j.
proof. move=> hj; by rewrite /noise_coefficients Array256.initiE. qed.

lemma noise_coefficients_range seed nonce j :
  0 <= j < 256 =>
  0 <= (noise_coefficients seed nonce).[j] < 7681.
proof.
move=> hj; rewrite noise_coefficientsE //.
by apply R1_Sampler_Core.cbd3_canonical_range.
qed.

lemma noise_poly_coefficient seed nonce j :
  0 <= j < 256 =>
  R1_Ring.R1.PolyReduce."_.[_]" (noise_poly seed nonce) j =
  R1_Ring.R1.Zp.inzmod
    (R1_Sampler_Core.cbd3_canonical (noise_bytes seed nonce) j).
proof.
move=> hj; rewrite /noise_poly.
by rewrite R1_RingCodec.of_coefficientsE // noise_coefficientsE.
qed.

(* This is a purely syntactic schedule theorem. If two seeds coincide,
   calls at equal nonces use the same deterministic noise_bytes output. *)
op noise_vector (seed : bytes32) (base : int) : R1_PKE_Algebra.vector =
  R1_PKE_Algebra.M6.Vector.offunv
    (fun i => noise_poly seed (base + i)).

lemma keygen_nonce_schedule seed i :
  0 <= i < 6 =>
  (noise_vector seed 0).[i] = noise_poly seed i /\
  (noise_vector seed 6).[i] = noise_poly seed (6+i).
proof.
move=> hi; rewrite /noise_vector.
by rewrite !R1_PKE_Algebra.M6.Vector.offunvE //; smt().
qed.

lemma encryption_nonce_schedule seed i :
  0 <= i < 6 =>
  (noise_vector seed 0).[i] = noise_poly seed i /\
  (noise_vector seed 6).[i] = noise_poly seed (6+i) /\
  R1_Sampler_Core.nonce_e2 = 12.
proof.
move=> hi.
have h := keygen_nonce_schedule seed i hi.
rewrite /R1_Sampler_Core.nonce_e2.
by smt().
qed.
