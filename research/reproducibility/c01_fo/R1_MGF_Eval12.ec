require import AllCore Distr DList List StdBigop DistrExtra
  R1_MGF_Byte25 R1_MGF_Outer12 R1_MGF_Pair_Array.
from JazzEC require import Array256.

lemma sumz_flatten (xss : int list list) :
  sumz (flatten xss) = sumz (map sumz xss).
proof.
rewrite !StdBigop.Bigint.sumzE
  StdBigop.Bigint.BIA.big_flatten
  StdBigop.Bigint.BIA.big_map /(\o) /=.
by apply StdBigop.Bigint.BIA.eq_bigr => xs _ /=;
  rewrite StdBigop.Bigint.sumzE.
qed.

lemma bigi_sumz (f : int -> int) (n : int) :
  StdBigop.Bigint.BIA.bigi predT f 0 n = sumz (mkseq f n).
proof.
by rewrite StdBigop.Bigint.sumzE /mkseq
  StdBigop.Bigint.BIA.big_map /(\o) /=.
qed.

op paired_blocks (j : int) (xs ys : int list list) : int list list =
  map (R1_MGF_Signed_Pair.signed_pair_products j) (zip xs ys).

lemma signed_dot_from_lists (j : int) (xs ys : int list list) :
  0 <= j < 256 => size xs = 6 => size ys = 6 =>
  (forall row, 0 <= row < 6 => size (nth witness xs row) = 256) =>
  R1_Convolution_Base.signed_dot_arrays
    (R1_MGF_Byte25.coeff_vector_at xs)
    (R1_MGF_Byte25.coeff_vector_at ys) j =
  sumz (flatten (paired_blocks j xs ys)).
proof.
move=> hj hxs hys hinner.
rewrite /R1_Convolution_Base.signed_dot_arrays bigi_sumz
  sumz_flatten.
have hzip : size (zip xs ys) = 6 by rewrite size_zip hxs hys.
have hblocks : size (paired_blocks j xs ys) = 6
  by rewrite /paired_blocks size_map hzip.
have hlist :
  mkseq (fun row =>
    R1_Convolution_Base.signed_conv
      (R1_MGF_Byte25.coeff_vector_at xs row)
      (R1_MGF_Byte25.coeff_vector_at ys row) j) 6 =
  map sumz (paired_blocks j xs ys).
+ apply (eq_from_nth 0) => [|row hr].
  + by rewrite size_mkseq size_map hblocks /=.
  have hr6 : 0 <= row < 6 by rewrite size_mkseq in hr; smt().
  have hrb : 0 <= row < size (paired_blocks j xs ys)
    by rewrite hblocks.
  have hrz : 0 <= row < size (zip xs ys) by rewrite hzip.
  rewrite nth_mkseq 1:hr6.
  rewrite (nth_map witness 0 sumz row (paired_blocks j xs ys))
    1:hrb.
  rewrite /paired_blocks
    (nth_map (witness,witness) witness
      (R1_MGF_Signed_Pair.signed_pair_products j) row (zip xs ys))
    1:hrz.
  rewrite (nth_zip witness witness xs ys row) 1:/#.
  rewrite /R1_MGF_Byte25.coeff_vector_at.
  exact (R1_MGF_Pair_Array.signed_conv_from_lists j
    (nth witness xs row) (nth witness ys row) hj
    (hinner row hr6)).
by rewrite hlist.
qed.

lemma sumz_cat (xs ys : int list) :
  sumz (xs ++ ys) = sumz xs + sumz ys.
proof.
by rewrite !StdBigop.Bigint.sumzE StdBigop.Bigint.BIA.big_cat.
qed.

lemma sumz_map_neg (xs : int list) :
  sumz (map (fun x => -x) xs) = -sumz xs.
proof.
elim: xs => [|x xs ih].
+ by rewrite /sumz /=.
rewrite !StdBigop.Bigint.sumzE /= !StdBigop.Bigint.BIA.big_cons /predT /=.
rewrite -!StdBigop.Bigint.sumzE ih.
by ring.
qed.

op signed_blocks12 (j : int)
  (xs xe xr xe1 : int list list) : int list list =
  paired_blocks j xe xr ++
  map (map (fun x => -x)) (paired_blocks j xs xe1).

lemma sumz_signed_blocks12 (j : int)
  (xs xe xr xe1 : int list list) :
  sumz (flatten (signed_blocks12 j xs xe xr xe1)) =
  sumz (flatten (paired_blocks j xe xr)) -
  sumz (flatten (paired_blocks j xs xe1)).
proof.
rewrite /signed_blocks12 flatten_cat sumz_cat
  -map_flatten sumz_map_neg.
by ring.
qed.

op coeff_eval12_j
  (xs xe xr xe1 : int list list) (x2 : int list)
  (j : int) : int =
  sumz (flatten (signed_blocks12 j xs xe xr xe1)) + nth 0 x2 j.

lemma coeff_noise_as_eval12 (j : int)
  (xs xe xr xe1 : int list list) (x2 : int list) :
  0 <= j < 256 =>
  size xs = 6 => size xe = 6 =>
  size xr = 6 => size xe1 = 6 =>
  (forall row, 0 <= row < 6 =>
    size (nth witness xs row) = 256 /\
    size (nth witness xe row) = 256) =>
  R1_MGF_Byte25.coeff_noise_j xs xe xr xe1 x2 j =
  coeff_eval12_j xs xe xr xe1 x2 j.
proof.
move=> hj hxs hxe hxr hxe1 hinner.
rewrite /R1_MGF_Byte25.coeff_noise_j
  /R1_Convolution_Noise.signed_noise_arrays
  /coeff_eval12_j sumz_signed_blocks12.
have he : forall row, 0 <= row < 6 =>
  size (nth witness xe row) = 256
  by move=> row hr; have := hinner row hr; smt().
have hs : forall row, 0 <= row < 6 =>
  size (nth witness xs row) = 256
  by move=> row hr; have := hinner row hr; smt().
rewrite (signed_dot_from_lists j xe xr hj hxe hxr he)
  (signed_dot_from_lists j xs xe1 hj hxs hxe1 hs).
rewrite Array256.get_of_list 1:hj.
by ring.
qed.
