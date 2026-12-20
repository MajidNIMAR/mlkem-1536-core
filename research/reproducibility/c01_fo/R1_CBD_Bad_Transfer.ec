(* Ideal-byte deterministic transfer; no fixed-SHAKE distribution claim. *)
require import AllCore Distr DList List R1_Seeded_Correction
  R1_Convolution_Base R1_Convolution_Noise
  R1_Convolution_CBD R1_Signed_Noise_Bridge
  R1_Ideal_N_Bad_Law R1_Compression_Delta.
from Jasmin require import JWord.
from JazzEC require import Array192 Array256.

op signed_noise_coeff_array
  (s e r e1 : int -> W8.t Array192.t) (e2 : W8.t Array192.t) :
  int Array256.t =
  Array256.init (fun j =>
    signed_noise_arrays
      (fun row => signed_cbd (s row))
      (fun row => signed_cbd (e row))
      (fun row => signed_cbd (r row))
      (fun row => signed_cbd (e1 row))
      (signed_cbd e2) j).

lemma byte_noise_signed_congruent
  (s e r e1 : int -> W8.t Array192.t) (e2 : W8.t Array192.t) :
  R1_Signed_Noise_Bridge.signed_noise_congruent
    (byte_noise_vector s) (byte_noise_vector e)
    (byte_noise_vector r) (byte_noise_vector e1)
    (R1_Seeded_Correction.poly_of_noise_bytes e2)
    (signed_noise_coeff_array s e r e1 e2).
proof.
rewrite /R1_Signed_Noise_Bridge.signed_noise_congruent => j hj.
rewrite /signed_noise_coeff_array Array256.initiE //=.
by rewrite cbd_bytes_noise_signed_mod //.
qed.

op byte_vector_from_list (xs : W8.t Array192.t list) :
  R1_PKE_Algebra.vector =
  byte_noise_vector (fun row => nth witness xs row).

lemma dnoise_vector_as_six_bytes :
  R1_Seeded_Correction.dnoise_vector =
  dmap (dlist R1_Seeded_Correction.dbytes192 6) byte_vector_from_list.
proof.
rewrite /R1_Seeded_Correction.dnoise_vector
  /R1_Seeded_Correction.dnoise_poly DList.dlist_dmap dmap_comp.
apply/eq_dmap_in => xs hxs.
have hsize : size xs = 6
  by apply (DList.supp_dlist_size R1_Seeded_Correction.dbytes192 6 xs); smt().
rewrite /(\o) /=.
apply/R1_PKE_Algebra.M6.Vector.eq_vectorP => row hrow.
rewrite /byte_vector_from_list /byte_noise_vector
  !R1_PKE_Algebra.M6.Vector.offunvE //=.
have hindex : 0 <= row < size xs by smt().
by rewrite (nth_map witness R1_Ring.zero
  R1_Seeded_Correction.poly_of_noise_bytes row xs) 1:hindex.
qed.

lemma byte_bad_eta_implies_signed_bad
  (s e r e1 : int -> W8.t Array192.t) (e2 : W8.t Array192.t) :
  R1_Ideal_N_Bad_Law.bad_eta
    (byte_noise_vector s) (byte_noise_vector e)
    (byte_noise_vector r) (byte_noise_vector e1)
    (R1_Seeded_Correction.poly_of_noise_bytes e2) =>
  R1_Compression_Delta.signed_bad
    (signed_noise_coeff_array s e r e1 e2).
proof.
move=> hbad.
rewrite /R1_Compression_Delta.signed_bad.
apply/negP => hbound.
have hcon := byte_noise_signed_congruent s e r e1 e2.
have hr := R1_Signed_Noise_Bridge.signed_noise_radius
  (byte_noise_vector s) (byte_noise_vector e)
  (byte_noise_vector r) (byte_noise_vector e1)
  (R1_Seeded_Correction.poly_of_noise_bytes e2)
  (signed_noise_coeff_array s e r e1 e2) hcon hbound.
rewrite /R1_Ideal_N_Bad_Law.bad_eta in hbad.
have hsafe : forall j, 0 <= j < 256 =>
  -1799 <= R1_Decode_Safety.centered_coeff
    (R1_Noise_Only_Deterministic.noise_eta
      (byte_noise_vector s) (byte_noise_vector e)
      (byte_noise_vector r) (byte_noise_vector e1)
      (R1_Seeded_Correction.poly_of_noise_bytes e2)) j <= 1799.
+ move=> j hj.
  have hb := hr j hj.
  rewrite /R1_Decode_Safety.centered_coeff
    /R1_Signed_Noise_Bridge.center_mod.
  exact hb.
by smt().
qed.

lemma byte_list_bad_implies_signed
  (bs be br be1 : W8.t Array192.t list) (be2 : W8.t Array192.t) :
  R1_Ideal_N_Bad_Law.bad_eta
    (byte_vector_from_list bs) (byte_vector_from_list be)
    (byte_vector_from_list br) (byte_vector_from_list be1)
    (R1_Seeded_Correction.poly_of_noise_bytes be2) =>
  R1_Compression_Delta.signed_bad
    (signed_noise_coeff_array
      (fun row => nth witness bs row)
      (fun row => nth witness be row)
      (fun row => nth witness br row)
      (fun row => nth witness be1 row) be2).
proof.
rewrite /byte_vector_from_list.
exact (byte_bad_eta_implies_signed_bad
  (fun row => nth witness bs row)
  (fun row => nth witness be row)
  (fun row => nth witness br row)
  (fun row => nth witness be1 row) be2).
qed.

