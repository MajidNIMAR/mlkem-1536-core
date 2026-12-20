require import AllCore Distr DistrExtra.

lemma cbd3_symmetric_mass (x : int) :
  mu1 (dcbd 3) (-x) = mu1 (dcbd 3) x.
proof.
case: (-3 <= x <= 3) => hx.
+ have [->|[->|[->|[->|[->|[->|->]]]]]] :
    x = -3 \/ x = -2 \/ x = -1 \/ x = 0 \/
    x = 1 \/ x = 2 \/ x = 3 by smt().
  + by rewrite !dcbd1E /= mcbd_3_3 mcbd_3_3N.
  + by rewrite !dcbd1E /= mcbd_3_2 mcbd_3_2N.
  + by rewrite !dcbd1E /= mcbd_3_1 mcbd_3_1N.
  + by rewrite !dcbd1E /=.
  + by rewrite !dcbd1E /= mcbd_3_1N mcbd_3_1.
  + by rewrite !dcbd1E /= mcbd_3_2N mcbd_3_2.
  + by rewrite !dcbd1E /= mcbd_3_3N mcbd_3_3.
have hnot : x \notin dcbd 3 by rewrite supp_dcbd; smt().
have hnotneg : -x \notin dcbd 3 by rewrite supp_dcbd; smt().
have hzero : mu1 (dcbd 3) x = 0%r by rewrite -supportPn.
have hzeroneg : mu1 (dcbd 3) (-x) = 0%r by rewrite -supportPn.
by rewrite hzero hzeroneg.
qed.

lemma cbd3_neg_distribution :
  dmap (dcbd 3) (fun (x : int) => -x) = dcbd 3.
proof.
rewrite eq_distr => x.
rewrite (dmap1E_can (dcbd 3)
  (fun (y : int) => -y) (fun (y : int) => -y) x).
+ by rewrite /cancel.
+ by move=> y _ /=; smt().
exact (cbd3_symmetric_mass x).
qed.
