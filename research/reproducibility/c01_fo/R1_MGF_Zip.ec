require import AllCore Distr DList List DistrExtra DistrExtras
  R1_MGF_Pairing R1_MGF_Abstract_3072.

lemma djoinmap_const ['a] (d : 'a distr) (n : int) :
  0 <= n =>
  djoinmap (fun (_ : int) => d) (nseq n 0) = dlist d n.
proof.
move=> hn.
rewrite dlist_djoin //.
rewrite map_nseq size_nseq.
have -> : max 0 n = n by smt().
by [].
qed.

lemma dlist_product_zip ['a 'b] (da : 'a distr) (db : 'b distr)
  (n : int) :
  0 <= n =>
  dmap (dlist da n `*` dlist db n)
    (fun (xy : 'a list * 'b list) => zip xy.`1 xy.`2) =
  dlist (da `*` db) n.
proof.
move=> hn.
have h := DistrExtras.djoinmap_prod
  (fun (_ : int) => da) (fun (_ : int) => db) (nseq n 0).
rewrite /= (djoinmap_const (da `*` db) n hn)
  (djoinmap_const da n hn) (djoinmap_const db n hn) in h.
by rewrite h.
qed.

lemma cbd3_partner_pairs_iid (j : int) :
  0 <= j < 256 =>
  dmap (dlist (dcbd 3) 256 `*` dlist (dcbd 3) 256)
    (fun (xy : int list * int list) =>
      zip xy.`1 (mkseq
        (fun i => nth 0 xy.`2 (R1_Convolution_Pairing.partner j i)) 256)) =
  dlist (dcbd 3 `*` dcbd 3) 256.
proof.
move=> hj.
have hp := R1_MGF_Pairing.cbd3_partner_iid j hj.
have hzip := dlist_product_zip (dcbd 3) (dcbd 3) 256 _.
+ by smt().
rewrite -{2}hp in hzip.
rewrite dmap_dprodR dmap_comp /(\o) /= in hzip.
exact hzip.
qed.

lemma cbd3_partner_products_iid (j : int) :
  0 <= j < 256 =>
  dmap (dlist (dcbd 3) 256 `*` dlist (dcbd 3) 256)
    (fun (xy : int list * int list) =>
      map (fun (p : int * int) => p.`1 * p.`2)
        (zip xy.`1 (mkseq
          (fun i => nth 0 xy.`2 (R1_Convolution_Pairing.partner j i)) 256))) =
  dlist R1_MGF_Abstract_3072.dproduct_cbd3 256.
proof.
move=> hj.
have hdm := DList.dlist_dmap (dcbd 3 `*` dcbd 3)
  (fun (xy : int * int) => xy.`1 * xy.`2) 256.
rewrite /R1_MGF_Abstract_3072.dproduct_cbd3 hdm.
rewrite -(cbd3_partner_pairs_iid j hj) dmap_comp /(\o) /=.
by [].
qed.
