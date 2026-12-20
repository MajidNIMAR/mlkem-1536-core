require import AllCore Distr DList List DistrExtra
  R1_MGF_Product_Sign R1_MGF_Abstract_3072.

lemma dlist_neg_invariant (d : int distr) (n : int) :
  dmap d (fun (x : int) => -x) = d =>
  dmap (dlist d n) (map (fun (x : int) => -x)) = dlist d n.
proof.
move=> hd.
by rewrite -DList.dlist_dmap hd.
qed.

lemma dlist_flip_suffix (d : int distr) (a b : int) :
  0 <= a => 0 <= b =>
  dmap d (fun (x : int) => -x) = d =>
  dmap (dlist d (a + b))
    (fun xs => take a xs ++ map (fun (x : int) => -x) (drop a xs)) =
  dlist d (a + b).
proof.
move=> ha hb hd.
rewrite (dlist_add d a b ha hb) dmap_comp /(\o) /=.
have hfun :
  dmap (dlist d a `*` dlist d b)
    (fun (xy : int list * int list) =>
      take a (xy.`1 ++ xy.`2) ++
      map (fun (x : int) => -x) (drop a (xy.`1 ++ xy.`2))) =
  dmap (dlist d a `*` dlist d b)
    (fun (xy : int list * int list) =>
      xy.`1 ++ map (fun (x : int) => -x) xy.`2).
+ apply eq_dmap_in => [[xs ys]] hxy /=.
  have hxs : xs \in dlist d a by move: hxy; rewrite supp_dprod; smt().
  have hsz : size xs = a by exact (supp_dlist_size d a xs ha hxs).
  rewrite (take_catl xs ys a) 1:/# (drop_catl xs ys a) 1:/#.
  by rewrite -hsz take_size drop_size /=.
rewrite hfun.
have hneg := dlist_neg_invariant d b hd.
have hmap :
  dmap (dlist d a `*` dlist d b)
    (fun (xy : int list * int list) =>
      xy.`1 ++ map (fun (x : int) => -x) xy.`2) =
  dmap (dlist d a `*`
    dmap (dlist d b) (map (fun (x : int) => -x)))
    (fun (xy : int list * int list) => xy.`1 ++ xy.`2).
+ by rewrite dmap_dprodR dmap_comp /(\o) /=.
rewrite hmap hneg.
by rewrite -(dlist_add d a b ha hb).
qed.

lemma cbd3_negacyclic_signs_iid (j : int) :
  0 <= j < 256 =>
  dmap (dlist R1_MGF_Abstract_3072.dproduct_cbd3 256)
    (fun xs => take (j + 1) xs ++
      map (fun (x : int) => -x) (drop (j + 1) xs)) =
  dlist R1_MGF_Abstract_3072.dproduct_cbd3 256.
proof.
move=> hj.
have h := dlist_flip_suffix R1_MGF_Abstract_3072.dproduct_cbd3
  (j + 1) (255 - j) _ _ R1_MGF_Product_Sign.cbd3_product_symmetric.
+ by smt().
+ by smt().
by rewrite (_:j+1+(255-j)=256) 1:/# in h.
qed.
