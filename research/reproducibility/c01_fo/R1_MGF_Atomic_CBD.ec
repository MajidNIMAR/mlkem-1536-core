require import AllCore Distr DistrExtra RealSeries List StdBigop.
import Bigreal.BRA.

op cbd3_poly (z : real) =
  (z ^ (-3) + 6%r * z ^ (-2) + 15%r * z ^ (-1) + 20%r +
    15%r * z + 6%r * z ^ 2 + z ^ 3) / 64%r.

lemma cbd3_moment_explicit (z : real) :
  E (dcbd 3) (fun x => z ^ x) = cbd3_poly z.
proof.
rewrite /E (@sumE_fin _ [-3; -2; -1; 0; 1; 2; 3]).
+ by smt().
+ move=> x hx.
  have hs : x \in dcbd 3.
  + rewrite supportP.
    by smt().
  rewrite supp_dcbd in hs.
  have hcase : x = -3 \/ x = -2 \/ x = -1 \/ x = 0 \/
    x = 1 \/ x = 2 \/ x = 3 by smt().
  by smt().
rewrite /cbd3_poly !big_consT big_nil /= !dcbd1E.
rewrite mcbd_3_3N mcbd_3_2N mcbd_3_1N mcbd_3_0
  mcbd_3_1 mcbd_3_2 mcbd_3_3.
by ring.
qed.
