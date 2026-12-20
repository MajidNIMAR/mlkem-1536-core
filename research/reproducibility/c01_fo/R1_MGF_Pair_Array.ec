require import AllCore Distr DList List StdBigop DistrExtra
  R1_MGF_Signed_Pair R1_MGF_Signed_Conv.
from JazzEC require import Array256.

op product_at (j : int) (xs ys : int list) (i : int) : int =
  nth 0 xs i * nth 0 ys (R1_Convolution_Pairing.partner j i).

lemma unsigned_pair_products_mkseq (j : int) (xs ys : int list) :
  size xs = 256 =>
  R1_MGF_Signed_Pair.unsigned_pair_products j (xs, ys) =
  mkseq (product_at j xs ys) 256.
proof.
move=> hxs.
pose ps := mkseq
  (fun i => nth 0 ys (R1_Convolution_Pairing.partner j i)) 256.
have hps : size ps = 256 by rewrite /ps size_mkseq.
have hz : size (zip xs ps) = 256 by rewrite size_zip hxs hps.
have hleft : size (R1_MGF_Signed_Pair.unsigned_pair_products j (xs, ys)) = 256.
+ by rewrite /R1_MGF_Signed_Pair.unsigned_pair_products
    size_map -/ps hz.
apply (eq_from_nth 0) => [|i hi].
+ by rewrite hleft size_mkseq /=.
have hi256 : 0 <= i < 256 by rewrite hleft in hi.
have hzi : 0 <= i < size (zip xs ps) by rewrite hz.
rewrite /R1_MGF_Signed_Pair.unsigned_pair_products.
rewrite (nth_map (0,0) 0 (fun (p : int * int) => p.`1 * p.`2)
  i (zip xs ps)) 1:hzi.
rewrite (nth_zip 0 0 xs ps i) 1:/#.
rewrite /ps nth_mkseq 1:hi256.
by rewrite /product_at nth_mkseq 1:hi256.
qed.

op signed_product_at (j : int) (xs ys : int list) (i : int) : int =
  (if i <= j then 1 else -1) * product_at j xs ys i.

lemma signed_pair_products_mkseq (j : int) (xs ys : int list) :
  0 <= j < 256 => size xs = 256 =>
  R1_MGF_Signed_Pair.signed_pair_products j (xs, ys) =
  mkseq (signed_product_at j xs ys) 256.
proof.
move=> hj hxs.
rewrite /R1_MGF_Signed_Pair.signed_pair_products
  (unsigned_pair_products_mkseq j xs ys hxs).
rewrite (take_mkseq (product_at j xs ys) (j + 1) 256) 1:/#.
rewrite (drop_mkseq (product_at j xs ys) (j + 1) 256) 1:/#.
rewrite map_mkseq /(\o) /=.
have hlen : j + 1 + (255 - j) = 256 by ring.
have htarget := mkseq_add (signed_product_at j xs ys)
  (j + 1) (255 - j) _ _.
+ by smt().
+ by smt().
rewrite hlen in htarget.
rewrite htarget.
have hhead :
  mkseq (product_at j xs ys) (j+1) =
  mkseq (signed_product_at j xs ys) (j+1).
+ apply eq_in_mkseq => i hi /=.
  rewrite /signed_product_at.
  have hij : i <= j by smt().
  by rewrite hij /=.
rewrite hhead.
have htail :
  mkseq (fun i => - product_at j xs ys (j + 1 + i)) (255-j) =
  mkseq (fun i => signed_product_at j xs ys (j + 1 + i)) (255-j).
+ apply eq_in_mkseq => i hi /=.
  rewrite /signed_product_at.
  have hji : !(j+1+i <= j) by smt().
  by rewrite hji /=; ring.
have hlen2 : 256 - (j + 1) = 255 - j by ring.
by rewrite hlen2 htail.
qed.

lemma signed_conv_from_lists (j : int) (xs ys : int list) :
  0 <= j < 256 => size xs = 256 =>
  R1_Convolution_Base.signed_conv
    (Array256.of_list 0 xs) (Array256.of_list 0 ys) j =
  sumz (R1_MGF_Signed_Pair.signed_pair_products j (xs, ys)).
proof.
move=> hj hxs.
rewrite (R1_MGF_Signed_Conv.signed_conv_as_sumz
  (Array256.of_list 0 xs) (Array256.of_list 0 ys) j).
rewrite (signed_pair_products_mkseq j xs ys hj hxs).
have hlist :
  mkseq (fun i =>
    (if i <= j then 1 else -1) * (Array256.of_list 0 xs).[i] *
      (Array256.of_list 0 ys).[R1_Convolution_Pairing.partner j i]) 256 =
  mkseq (signed_product_at j xs ys) 256.
+ apply eq_in_mkseq => i hi /=.
  have hpi := R1_Convolution_Pairing.partner_range j i hj hi.
  rewrite /signed_product_at /product_at
    (Array256.get_of_list 0 xs i hi)
    (Array256.get_of_list 0 ys
      (R1_Convolution_Pairing.partner j i) hpi).
  by ring.
by rewrite hlist.
qed.
