require import AllCore Distr DList List DistrExtra
  R1_Convolution_Pairing.

(* For a fixed output coefficient, the negacyclic partner map permutes
   the 256 independent coordinates of the second CBD polynomial. *)
lemma cbd3_partner_iid (j : int) :
  0 <= j < 256 =>
  dmap (dlist (dcbd 3) 256)
    (fun ys => mkseq
      (fun i => nth 0 ys (R1_Convolution_Pairing.partner j i)) 256) =
  dlist (dcbd 3) 256.
proof.
move=> hj.
apply DList.dmap_dlist_partial_perm.
+ by smt().
+ by smt().
+ exact (ll_dcbd 3).
+ move=> i1 i2 hi1 hi2.
  by apply (R1_Convolution_Pairing.partner_injective j i1 i2 hj hi1 hi2).
+ move=> i hi.
  by apply (R1_Convolution_Pairing.partner_range j i hj hi).
qed.
