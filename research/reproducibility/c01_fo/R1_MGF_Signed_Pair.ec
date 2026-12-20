require import AllCore Distr DList List DistrExtra
  R1_MGF_Zip R1_MGF_Signed_List R1_Convolution_Pairing.

op unsigned_pair_products (j : int) (xy : int list * int list) : int list =
  map (fun (p : int * int) => p.`1 * p.`2)
    (zip xy.`1 (mkseq
      (fun i => nth 0 xy.`2 (R1_Convolution_Pairing.partner j i)) 256)).

op signed_pair_products (j : int) (xy : int list * int list) : int list =
  take (j + 1) (unsigned_pair_products j xy) ++
  map (fun (x : int) => -x)
    (drop (j + 1) (unsigned_pair_products j xy)).

lemma signed_pair_products_iid (j : int) :
  0 <= j < 256 =>
  dmap (dlist (dcbd 3) 256 `*` dlist (dcbd 3) 256)
    (signed_pair_products j) =
  dlist R1_MGF_Abstract_3072.dproduct_cbd3 256.
proof.
move=> hj.
have hcomp :
  dmap (dlist (dcbd 3) 256 `*` dlist (dcbd 3) 256)
    (signed_pair_products j) =
  dmap (dmap (dlist (dcbd 3) 256 `*` dlist (dcbd 3) 256)
      (unsigned_pair_products j))
    (fun xs => take (j + 1) xs ++
      map (fun (x : int) => -x) (drop (j + 1) xs)).
+ by rewrite dmap_comp /(\o) /signed_pair_products.
rewrite hcomp.
rewrite (R1_MGF_Zip.cbd3_partner_products_iid j hj).
exact (R1_MGF_Signed_List.cbd3_negacyclic_signs_iid j hj).
qed.
