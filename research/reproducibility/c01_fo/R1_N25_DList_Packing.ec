(* Packing six ideal polynomial draws into one R1 vector. *)
require import AllCore Distr DList List R1_N25_Joint_Game
  R1_N25_PRG_Game R1_Seeded_Correction.

lemma list_vec6_from_list (xs : R1_PKE_Algebra.poly list) :
  R1_N25_Joint_Game.list_vec6 xs 0 =
  R1_PKE_Algebra.M6.Vector.offunv
    (fun i => nth R1_Ring.zero xs i).
proof.
apply/R1_PKE_Algebra.M6.Vector.eq_vectorP => i hi.
rewrite /R1_N25_Joint_Game.list_vec6
  /R1_N25_Lazy_Instance.vec6
  !R1_PKE_Algebra.M6.Vector.offunvE //=.
by smt().
qed.

lemma vector6_law :
  dmap (dlist R1_Seeded_Correction.dnoise_poly 6)
    (fun xs => R1_N25_Joint_Game.list_vec6 xs 0) =
  R1_Seeded_Correction.dnoise_vector.
proof.
rewrite /R1_Seeded_Correction.dnoise_vector.
congr.
by apply/fun_ext=> xs; exact (list_vec6_from_list xs).
qed.

lemma list_vec6_cat_left (xs ys : R1_PKE_Algebra.poly list) :
  size xs = 6 =>
  R1_N25_Joint_Game.list_vec6 (xs ++ ys) 0 =
  R1_N25_Joint_Game.list_vec6 xs 0.
proof.
move=> hx.
by rewrite /R1_N25_Joint_Game.list_vec6 !nth_cat hx //=.
qed.

lemma list_vec6_cat_right (xs ys : R1_PKE_Algebra.poly list) :
  size xs = 6 =>
  R1_N25_Joint_Game.list_vec6 (xs ++ ys) 6 =
  R1_N25_Joint_Game.list_vec6 ys 0.
proof.
move=> hx.
by rewrite /R1_N25_Joint_Game.list_vec6 !nth_cat hx //=.
qed.

lemma pair6_law :
  dmap (dlist R1_Seeded_Correction.dnoise_poly 12)
    (fun xs => (R1_N25_Joint_Game.list_vec6 xs 0,
      R1_N25_Joint_Game.list_vec6 xs 6)) =
  R1_Seeded_Correction.dnoise_vector `*`
    R1_Seeded_Correction.dnoise_vector.
proof.
rewrite (DList.dlist_add R1_Seeded_Correction.dnoise_poly 6 6) //.
rewrite dmap_comp.
have hmap :
  dmap (dlist R1_Seeded_Correction.dnoise_poly 6 `*`
      dlist R1_Seeded_Correction.dnoise_poly 6)
    ((fun xs => (R1_N25_Joint_Game.list_vec6 xs 0,
      R1_N25_Joint_Game.list_vec6 xs 6)) \o
      (fun (p : R1_PKE_Algebra.poly list * R1_PKE_Algebra.poly list) =>
        p.`1 ++ p.`2)) =
  dmap (dlist R1_Seeded_Correction.dnoise_poly 6 `*`
      dlist R1_Seeded_Correction.dnoise_poly 6)
    (fun (p : R1_PKE_Algebra.poly list * R1_PKE_Algebra.poly list) =>
      (R1_N25_Joint_Game.list_vec6 p.`1 0,
      R1_N25_Joint_Game.list_vec6 p.`2 0)).
  apply eq_dmap_in => p hp.
  have hs : size p.`1 = 6
    by apply (DList.supp_dlist_size R1_Seeded_Correction.dnoise_poly 6);
      rewrite supp_dprod in hp; smt().
  by rewrite /(\o) (list_vec6_cat_left p.`1 p.`2 hs)
    (list_vec6_cat_right p.`1 p.`2 hs).
by rewrite hmap -!vector6_law dmap_dprod.
qed.

lemma list_vec6_cat12_left (xs ys : R1_PKE_Algebra.poly list) :
  size xs = 12 =>
  R1_N25_Joint_Game.list_vec6 (xs ++ ys) 0 =
  R1_N25_Joint_Game.list_vec6 xs 0.
proof.
move=> hx.
by rewrite /R1_N25_Joint_Game.list_vec6 !nth_cat hx //=.
qed.

lemma list_vec6_cat12_middle (xs ys : R1_PKE_Algebra.poly list) :
  size xs = 12 =>
  R1_N25_Joint_Game.list_vec6 (xs ++ ys) 6 =
  R1_N25_Joint_Game.list_vec6 xs 6.
proof.
move=> hx.
by rewrite /R1_N25_Joint_Game.list_vec6 !nth_cat hx //=.
qed.

lemma list_vec6_cat12_right (xs ys : R1_PKE_Algebra.poly list) :
  size xs = 12 =>
  R1_N25_Joint_Game.list_vec6 (xs ++ ys) 12 =
  R1_N25_Joint_Game.list_vec6 ys 0.
proof.
move=> hx.
by rewrite /R1_N25_Joint_Game.list_vec6 !nth_cat hx //=.
qed.

lemma list_vec6_cat12_far (xs ys : R1_PKE_Algebra.poly list) :
  size xs = 12 =>
  R1_N25_Joint_Game.list_vec6 (xs ++ ys) 18 =
  R1_N25_Joint_Game.list_vec6 ys 6.
proof.
move=> hx.
by rewrite /R1_N25_Joint_Game.list_vec6 !nth_cat hx //=.
qed.

op pack12 (xs : R1_PKE_Algebra.poly list) :
  R1_PKE_Algebra.vector * R1_PKE_Algebra.vector =
  (R1_N25_Joint_Game.list_vec6 xs 0,
   R1_N25_Joint_Game.list_vec6 xs 6).

op pack13 (xs : R1_PKE_Algebra.poly list) :
  (R1_PKE_Algebra.vector * R1_PKE_Algebra.vector) *
    R1_PKE_Algebra.poly =
  (pack12 xs, nth R1_Ring.zero xs 12).

lemma pack13_rcons (xs : R1_PKE_Algebra.poly list)
  (z : R1_PKE_Algebra.poly) :
  size xs = 12 => pack13 (rcons xs z) = (pack12 xs, z).
proof.
move=> hx.
rewrite /pack13 /pack12 -cats1
  (list_vec6_cat12_left xs [z] hx)
  (list_vec6_cat12_middle xs [z] hx).
by rewrite nth_cat hx //=.
qed.

lemma triple13_law :
  dmap (dlist R1_Seeded_Correction.dnoise_poly 13) pack13 =
  (R1_Seeded_Correction.dnoise_vector `*`
    R1_Seeded_Correction.dnoise_vector) `*`
      R1_Seeded_Correction.dnoise_poly.
proof.
rewrite (DList.dlistSr R1_Seeded_Correction.dnoise_poly 12) //
  dmap_comp.
have hmap :
  dmap (dlist R1_Seeded_Correction.dnoise_poly 12 `*`
      R1_Seeded_Correction.dnoise_poly)
    (pack13 \o (fun (p : R1_PKE_Algebra.poly list * R1_PKE_Algebra.poly) =>
      rcons p.`1 p.`2)) =
  dmap (dlist R1_Seeded_Correction.dnoise_poly 12 `*`
      R1_Seeded_Correction.dnoise_poly)
    (fun (p : R1_PKE_Algebra.poly list * R1_PKE_Algebra.poly) =>
      (pack12 p.`1, p.`2)).
  apply eq_dmap_in => p hp.
  have hs : size p.`1 = 12
    by apply (DList.supp_dlist_size R1_Seeded_Correction.dnoise_poly 12);
      rewrite supp_dprod in hp; smt().
  by rewrite /(\o) (pack13_rcons p.`1 p.`2 hs).
by rewrite hmap -dmap_dprodL /pack12 pair6_law.
qed.

op pack25 (xs : R1_PKE_Algebra.poly list) :
  (R1_PKE_Algebra.vector * R1_PKE_Algebra.vector) *
  ((R1_PKE_Algebra.vector * R1_PKE_Algebra.vector) *
    R1_PKE_Algebra.poly) =
  (pack12 xs,
    ((R1_N25_Joint_Game.list_vec6 xs 12,
      R1_N25_Joint_Game.list_vec6 xs 18),
     nth R1_Ring.zero xs 24)).

lemma pack25_cat (xs ys : R1_PKE_Algebra.poly list) :
  size xs = 12 => pack25 (xs ++ ys) = (pack12 xs, pack13 ys).
proof.
move=> hx.
rewrite /pack25 /pack12 /pack13
  (list_vec6_cat12_left xs ys hx)
  (list_vec6_cat12_middle xs ys hx)
  (list_vec6_cat12_right xs ys hx)
  (list_vec6_cat12_far xs ys hx).
by rewrite nth_cat hx //=.
qed.

lemma five25_law :
  dmap (dlist R1_Seeded_Correction.dnoise_poly 25) pack25 =
  (R1_Seeded_Correction.dnoise_vector `*`
    R1_Seeded_Correction.dnoise_vector) `*`
  ((R1_Seeded_Correction.dnoise_vector `*`
    R1_Seeded_Correction.dnoise_vector) `*`
    R1_Seeded_Correction.dnoise_poly).
proof.
rewrite (DList.dlist_add R1_Seeded_Correction.dnoise_poly 12 13) //
  dmap_comp.
have hmap :
  dmap (dlist R1_Seeded_Correction.dnoise_poly 12 `*`
      dlist R1_Seeded_Correction.dnoise_poly 13)
    (pack25 \o
      (fun (p : R1_PKE_Algebra.poly list * R1_PKE_Algebra.poly list) =>
        p.`1 ++ p.`2)) =
  dmap (dlist R1_Seeded_Correction.dnoise_poly 12 `*`
      dlist R1_Seeded_Correction.dnoise_poly 13)
    (fun (p : R1_PKE_Algebra.poly list * R1_PKE_Algebra.poly list) =>
      (pack12 p.`1, pack13 p.`2)).
  apply eq_dmap_in => p hp.
  have hs : size p.`1 = 12
    by apply (DList.supp_dlist_size R1_Seeded_Correction.dnoise_poly 12);
      rewrite supp_dprod in hp; smt().
  by rewrite /(\o) (pack25_cat p.`1 p.`2 hs).
by rewrite hmap -triple13_law -pair6_law dmap_dprod.
qed.
