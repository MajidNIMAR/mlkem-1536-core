require import AllCore Distr DList List StdBigop DistrExtra
  R1_CBD_Sampler_Bridge R1_MGF_Outer12 R1_Convolution_CBD
  R1_Convolution_Noise.
from Jasmin require import JWord.
from JazzEC require import Array192 Array256.

op byte_coeffs (b : W8.t Array192.t) : int list =
  mkseq (fun j => R1_Sampler_Core.cbd3_coeff b j) 256.

lemma byte_coeffs_iid :
  dmap R1_Seeded_Correction.dbytes192 byte_coeffs =
  R1_MGF_Outer12.dcoeff_poly.
proof.
by rewrite /byte_coeffs /R1_MGF_Outer12.dcoeff_poly
  R1_CBD_Sampler_Bridge.dbytes192_signed_iid.
qed.

lemma signed_cbd_of_byte_coeffs (b : W8.t Array192.t) :
  R1_Convolution_CBD.signed_cbd b =
  Array256.of_list 0 (byte_coeffs b).
proof.
apply Array256.tP => i hi.
by rewrite /R1_Convolution_CBD.signed_cbd
  Array256.initiE // Array256.get_of_list //
  /byte_coeffs nth_mkseq //.
qed.

op coeff_vector_at (xs : int list list) (row : int) : int Array256.t =
  Array256.of_list 0 (nth witness xs row).

op byte_vector_at (bs : W8.t Array192.t list) (row : int) :
  int Array256.t =
  R1_Convolution_CBD.signed_cbd (nth witness bs row).

lemma byte_vector_at_map (bs : W8.t Array192.t list) (row : int) :
  0 <= row < size bs =>
  byte_vector_at bs row = coeff_vector_at (map byte_coeffs bs) row.
proof.
move=> hr.
rewrite /byte_vector_at /coeff_vector_at signed_cbd_of_byte_coeffs.
by rewrite (nth_map witness witness byte_coeffs row bs) 1:hr.
qed.

lemma signed_dot_arrays_ext
  (a b a' b' : int -> int Array256.t) (j : int) :
  (forall row, 0 <= row < 6 => a row = a' row /\ b row = b' row) =>
  R1_Convolution_Base.signed_dot_arrays a b j =
  R1_Convolution_Base.signed_dot_arrays a' b' j.
proof.
move=> heq.
rewrite /R1_Convolution_Base.signed_dot_arrays.
apply StdBigop.Bigint.BIA.eq_big_int => row hr /=.
by have [-> ->] := heq row hr.
qed.

lemma signed_noise_arrays_ext
  (s e r e1 s' e' r' e1' : int -> int Array256.t)
  (e2 e2' : int Array256.t) (j : int) :
  (forall row, 0 <= row < 6 =>
    s row = s' row /\ e row = e' row /\
    r row = r' row /\ e1 row = e1' row) =>
  e2 = e2' =>
  R1_Convolution_Noise.signed_noise_arrays s e r e1 e2 j =
  R1_Convolution_Noise.signed_noise_arrays s' e' r' e1' e2' j.
proof.
move=> heq ->.
rewrite /R1_Convolution_Noise.signed_noise_arrays.
have her : forall row, 0 <= row < 6 =>
  e row = e' row /\ r row = r' row
  by move=> row hr; have := heq row hr; smt().
have hse1 : forall row, 0 <= row < 6 =>
  s row = s' row /\ e1 row = e1' row
  by move=> row hr; have := heq row hr; smt().
by rewrite (signed_dot_arrays_ext e r e' r' j her)
  (signed_dot_arrays_ext s e1 s' e1' j hse1).
qed.

lemma byte_vector_iid :
  dmap (dlist R1_Seeded_Correction.dbytes192 6)
    (map byte_coeffs) =
  R1_MGF_Outer12.dcoeff_vector.
proof.
rewrite /R1_MGF_Outer12.dcoeff_vector
  -DList.dlist_dmap byte_coeffs_iid.
by [].
qed.

op byte_noise_j
  (bs be br be1 : W8.t Array192.t list)
  (be2 : W8.t Array192.t) (j : int) : int =
  R1_Convolution_Noise.signed_noise_arrays
    (byte_vector_at bs) (byte_vector_at be)
    (byte_vector_at br) (byte_vector_at be1)
    (R1_Convolution_CBD.signed_cbd be2) j.

op coeff_noise_j
  (xs xe xr xe1 : int list list) (x2 : int list)
  (j : int) : int =
  R1_Convolution_Noise.signed_noise_arrays
    (coeff_vector_at xs) (coeff_vector_at xe)
    (coeff_vector_at xr) (coeff_vector_at xe1)
    (Array256.of_list 0 x2) j.

lemma byte_noise_coeff_map
  (bs be br be1 : W8.t Array192.t list)
  (be2 : W8.t Array192.t) (j : int) :
  size bs = 6 => size be = 6 =>
  size br = 6 => size be1 = 6 =>
  byte_noise_j bs be br be1 be2 j =
  coeff_noise_j
    (map byte_coeffs bs) (map byte_coeffs be)
    (map byte_coeffs br) (map byte_coeffs be1)
    (byte_coeffs be2) j.
proof.
move=> hbs hbe hbr hbe1.
rewrite /byte_noise_j /coeff_noise_j.
apply signed_noise_arrays_ext.
+ move=> row hr.
  have hrbs : 0 <= row < size bs by smt().
  have hrbe : 0 <= row < size be by smt().
  have hrbr : 0 <= row < size br by smt().
  have hrbe1 : 0 <= row < size be1 by smt().
  by rewrite (byte_vector_at_map bs row hrbs)
    (byte_vector_at_map be row hrbe)
    (byte_vector_at_map br row hrbr)
    (byte_vector_at_map be1 row hrbe1).
+ exact (signed_cbd_of_byte_coeffs be2).
qed.

