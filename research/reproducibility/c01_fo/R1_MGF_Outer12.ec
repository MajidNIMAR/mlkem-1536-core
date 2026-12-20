require import AllCore Distr DList List DistrExtra
  R1_MGF_Zip R1_MGF_Signed_Pair R1_MGF_Product_Sign R1_MGF_Signed_List
  R1_MGF_Abstract_3072.

op dcoeff_poly : int list distr = dlist (dcbd 3) 256.
op dcoeff_vector : int list list distr = dlist dcoeff_poly 6.

op dsigned6 (j : int) : int list list distr =
  dmap (dcoeff_vector `*` dcoeff_vector)
    (fun (xy : int list list * int list list) =>
      map (R1_MGF_Signed_Pair.signed_pair_products j)
        (zip xy.`1 xy.`2)).

lemma signed6_iid (j : int) :
  0 <= j < 256 =>
  dsigned6 j = dlist (dlist R1_MGF_Abstract_3072.dproduct_cbd3 256) 6.
proof.
move=> hj.
have hzip := R1_MGF_Zip.dlist_product_zip
  dcoeff_poly dcoeff_poly 6 _.
+ by smt().
have houter := DList.dlist_dmap
  (dcoeff_poly `*` dcoeff_poly)
  (R1_MGF_Signed_Pair.signed_pair_products j) 6.
rewrite /dcoeff_poly (R1_MGF_Signed_Pair.signed_pair_products_iid j hj)
  -/dcoeff_poly in houter.
rewrite -hzip dmap_comp /(\o) /= in houter.
by rewrite /dsigned6; rewrite houter.
qed.

lemma signed6_flat_iid (j : int) :
  0 <= j < 256 =>
  dmap (dsigned6 j) flatten =
  dlist R1_MGF_Abstract_3072.dproduct_cbd3 1536.
proof.
move=> hj.
rewrite (signed6_iid j hj).
rewrite (DList.dlist_dlist
  R1_MGF_Abstract_3072.dproduct_cbd3 256 6) 1:/# 1:/#.
by rewrite (_:256*6=1536) 1:/#.
qed.

op dproduct_block : int list distr =
  dlist R1_MGF_Abstract_3072.dproduct_cbd3 256.

op dsigned12 (j : int) : int list list distr =
  dmap (dsigned6 j `*` dsigned6 j)
    (fun (xy : int list list * int list list) =>
      xy.`1 ++ map (map (fun (x : int) => -x)) xy.`2).

lemma product_block_neg_invariant :
  dmap dproduct_block (map (fun (x : int) => -x)) = dproduct_block.
proof.
rewrite /dproduct_block.
exact (R1_MGF_Signed_List.dlist_neg_invariant
  R1_MGF_Abstract_3072.dproduct_cbd3 256
  R1_MGF_Product_Sign.cbd3_product_symmetric).
qed.

lemma product_blocks6_neg_invariant :
  dmap (dlist dproduct_block 6)
    (map (map (fun (x : int) => -x))) =
  dlist dproduct_block 6.
proof.
by rewrite -DList.dlist_dmap product_block_neg_invariant.
qed.

lemma signed12_iid (j : int) :
  0 <= j < 256 =>
  dsigned12 j = dlist dproduct_block 12.
proof.
move=> hj.
rewrite /dsigned12 (signed6_iid j hj) -/dproduct_block.
have hmap :
  dmap (dlist dproduct_block 6 `*` dlist dproduct_block 6)
    (fun (xy : int list list * int list list) =>
      xy.`1 ++ map (map (fun (x : int) => -x)) xy.`2) =
  dmap (dlist dproduct_block 6 `*`
    dmap (dlist dproduct_block 6)
      (map (map (fun (x : int) => -x))))
    (fun (xy : int list list * int list list) => xy.`1 ++ xy.`2).
+ by rewrite dmap_dprodR dmap_comp /(\o) /=.
rewrite hmap product_blocks6_neg_invariant.
by rewrite -(DList.dlist_add dproduct_block 6 6) 1:/# 1:/#.
qed.

lemma signed12_flat_iid (j : int) :
  0 <= j < 256 =>
  dmap (dsigned12 j) flatten =
  dlist R1_MGF_Abstract_3072.dproduct_cbd3 3072.
proof.
move=> hj.
rewrite (signed12_iid j hj) /dproduct_block.
rewrite (DList.dlist_dlist
  R1_MGF_Abstract_3072.dproduct_cbd3 256 12) 1:/# 1:/#.
by rewrite (_:256*12=3072) 1:/#.
qed.

op dcorrect12 (j : int) : int distr =
  dmap (dmap (dsigned12 j) flatten `*` dcbd 3)
    (fun (xy : int list * int) => sumz xy.`1 + xy.`2).

lemma correct12_abstract_law (j : int) :
  0 <= j < 256 =>
  dcorrect12 j = R1_MGF_Abstract_3072.dcorrect_abstract.
proof.
move=> hj.
rewrite /dcorrect12 (signed12_flat_iid j hj).
rewrite /R1_MGF_Abstract_3072.dcorrect_abstract
  /R1_MGF_Abstract_3072.dsum3072
  dmap_dprodL dmap_comp /(\o) /=.
by [].
qed.
