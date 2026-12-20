require import AllCore Distr DList List DistrExtra
  R1_MGF_Sign R1_MGF_Abstract_3072.

lemma cbd3_pair_neg_first :
  dmap (dcbd 3 `*` dcbd 3)
    (fun (xy : int * int) => (-xy.`1, xy.`2)) =
  dcbd 3 `*` dcbd 3.
proof.
rewrite -dmap_dprodL.
by rewrite R1_MGF_Sign.cbd3_neg_distribution.
qed.

lemma cbd3_product_symmetric :
  dmap R1_MGF_Abstract_3072.dproduct_cbd3
    (fun (x : int) => -x) =
  R1_MGF_Abstract_3072.dproduct_cbd3.
proof.
rewrite /R1_MGF_Abstract_3072.dproduct_cbd3 dmap_comp /(\o) /=.
rewrite -{2}cbd3_pair_neg_first dmap_comp /(\o) /=.
by apply eq_dmap => -[a b] /=; ring.
qed.
