(* Exact distributional bridge from conditional polynomial lists to
   typed noise draws. Equality with the sequential Ideal25 game is separate. *)
require import AllCore Distr DList List R1_N25_Total_Ideal
  R1_N25_DList_Packing R1_N25_PRG_Game R1_Seeded_Correction.

type five =
  (R1_PKE_Algebra.vector * R1_PKE_Algebra.vector) *
  ((R1_PKE_Algebra.vector * R1_PKE_Algebra.vector) *
    R1_PKE_Algebra.poly).
type three =
  (R1_PKE_Algebra.vector * R1_PKE_Algebra.vector) *
    R1_PKE_Algebra.poly.

op five_d : five distr =
  (R1_Seeded_Correction.dnoise_vector `*`
    R1_Seeded_Correction.dnoise_vector) `*`
  ((R1_Seeded_Correction.dnoise_vector `*`
    R1_Seeded_Correction.dnoise_vector) `*`
    R1_Seeded_Correction.dnoise_poly).

op three_d : three distr =
  (R1_Seeded_Correction.dnoise_vector `*`
    R1_Seeded_Correction.dnoise_vector) `*`
    R1_Seeded_Correction.dnoise_poly.

op five_bad (x : five) : bool =
  R1_Ideal_N_Bad_Law.bad_eta x.`1.`1 x.`1.`2
    x.`2.`1.`1 x.`2.`1.`2 x.`2.`2.

op three_bad (x : three) : bool =
  R1_Ideal_N_Bad_Law.bad_eta x.`1.`1 x.`1.`2
    x.`1.`1 x.`1.`2 x.`2.

lemma list25_bad_distribution :
  dmap (dlist R1_Seeded_Correction.dnoise_poly 25)
    R1_N25_Joint_Game.list_bad25 =
  dmap five_d five_bad.
proof.
rewrite /five_d -R1_N25_DList_Packing.five25_law dmap_comp.
congr.
by apply/fun_ext => xs; rewrite /(\o) /five_bad
  /R1_N25_DList_Packing.pack25 /R1_N25_DList_Packing.pack12
  /R1_N25_Joint_Game.list_bad25.
qed.

lemma list13_bad_distribution :
  dmap (dlist R1_Seeded_Correction.dnoise_poly 13)
    R1_N25_Joint_Game.list_bad13 =
  dmap three_d three_bad.
proof.
rewrite /three_d -R1_N25_DList_Packing.triple13_law dmap_comp.
congr.
by apply/fun_ext => xs; rewrite /(\o) /three_bad
  /R1_N25_DList_Packing.pack13
  /R1_N25_Joint_Game.list_bad13.
qed.

op list_test (x : R1_N25_Total_Ideal.list_draw) : bool =
  if (R1_PKE_Codec_Semantics.kg_expand x.`1).`2 = x.`2
  then R1_N25_Joint_Game.list_bad13 x.`3
  else R1_N25_Joint_Game.list_bad25 x.`3.

op typed_bool_d : bool distr =
  dlet R1_FO_Codec_Adapter.d32 (fun d =>
    dlet R1_FO_Codec_Adapter.d32 (fun coins =>
      if (R1_PKE_Codec_Semantics.kg_expand d).`2 = coins
      then dmap three_d three_bad
      else dmap five_d five_bad)).

lemma list_to_typed_output :
  dmap R1_N25_Total_Ideal.list_draw_d list_test = typed_bool_d.
proof.
rewrite /R1_N25_Total_Ideal.list_draw_d /typed_bool_d dmap_dlet.
apply eq_dlet => // d.
rewrite dmap_dlet.
apply eq_dlet => // coins.
rewrite dmap_comp /(\o) /list_test /=.
case: ((R1_PKE_Codec_Semantics.kg_expand d).`2 = coins) => hs.
- by rewrite /= list13_bad_distribution.
- by rewrite /= list25_bad_distribution.
qed.

lemma list_one_typed_prob &m :
  Pr[R1_N25_Total_Ideal.ListOneDraw.main() @ &m : res] =
  mu1 typed_bool_d true.
proof.
rewrite (R1_N25_Total_Ideal.list_one_prob &m).
have hmu :
  mu1 (dmap R1_N25_Total_Ideal.list_draw_d list_test) true =
  mu1 typed_bool_d true
  by rewrite list_to_typed_output.
rewrite dmap1E /pred1 /(\o) /= in hmu.
have hbool :
  mu R1_N25_Total_Ideal.list_draw_d
    (fun x => list_test x = true) =
  mu R1_N25_Total_Ideal.list_draw_d list_test
  by apply mu_eq => x; smt().
rewrite /list_test in hmu.
rewrite /list_test in hbool.
rewrite /mu1 /pred1.
by smt().
qed.

lemma ideal_list_typed_prob &m :
  Pr[R1_N25_Total_Ideal.IdealListAfter.main() @ &m : res] =
  mu1 typed_bool_d true.
proof.
have h1 : Pr[R1_N25_Total_Ideal.IdealListAfter.main() @ &m : res] =
    Pr[R1_N25_Total_Ideal.IdealListDraws.main() @ &m : res]
  by byequiv R1_N25_Total_Ideal.list_after_draws.
have h2 : Pr[R1_N25_Total_Ideal.IdealListDraws.main() @ &m : res] =
    Pr[R1_N25_Total_Ideal.ListOneDraw.main() @ &m : res]
  by byequiv R1_N25_Total_Ideal.list_after_one.
by smt(list_one_typed_prob).
qed.
