(* Exact total-function N25 event law through a conditional list game.
   A separate typed-list-to-Ideal25 bridge remains to be established. *)
require import AllCore Distr DList List R1_N25_Projection
  R1_N25_Calendar_Law R1_N25_Joint_Game R1_N25_DList_Packing
  R1_N25_PRG_Game R1_Seeded_Correction.

module N25Seq = {
  proc main() : bool = {
    var f : R1_N25_Calendar_Law.ninput -> R1_PKE_Algebra.poly;
    var d, sigma, coins : R1_PKE_Codec_Semantics.bytes32;
    f <$ R1_N_Lazy_Eager.NE.MUniFinFun.dfun
      (fun (_ : R1_N25_Calendar_Law.ninput) =>
        R1_Seeded_Correction.dnoise_poly);
    d <$ R1_FO_Codec_Adapter.d32;
    sigma <- (R1_PKE_Codec_Semantics.kg_expand d).`2;
    coins <$ R1_FO_Codec_Adapter.d32;
    return R1_N25_Projection.table_bad f sigma coins;
  }
}.

equiv total_seq : R1_N25_Projection.N25Total.main ~ N25Seq.main :
  true ==> ={res}.
proof.
proc.
inline R1_N_Lazy_Eager.NE.FunRO.init.
by auto => />.
qed.

module N25After = {
  proc main() : bool = {
    var f : R1_N25_Calendar_Law.ninput -> R1_PKE_Algebra.poly;
    var d, sigma, coins : R1_PKE_Codec_Semantics.bytes32;
    d <$ R1_FO_Codec_Adapter.d32;
    sigma <- (R1_PKE_Codec_Semantics.kg_expand d).`2;
    coins <$ R1_FO_Codec_Adapter.d32;
    f <$ R1_N_Lazy_Eager.NE.MUniFinFun.dfun
      (fun (_ : R1_N25_Calendar_Law.ninput) =>
        R1_Seeded_Correction.dnoise_poly);
    return R1_N25_Projection.table_bad f sigma coins;
  }
}.

equiv seq_after : N25Seq.main ~ N25After.main :
  true ==> ={res}.
proof.
proc.
swap{1} 1 3.
by auto => />.
qed.

module IdealListAfter = {
  proc main() : bool = {
    var d, sigma, coins : R1_PKE_Codec_Semantics.bytes32;
    var xs : R1_PKE_Algebra.poly list;
    d <$ R1_FO_Codec_Adapter.d32;
    sigma <- (R1_PKE_Codec_Semantics.kg_expand d).`2;
    coins <$ R1_FO_Codec_Adapter.d32;
    xs <$ if sigma = coins
      then dlist R1_Seeded_Correction.dnoise_poly 13
      else dlist R1_Seeded_Correction.dnoise_poly 25;
    return if sigma = coins
      then R1_N25_Joint_Game.list_bad13 xs
      else R1_N25_Joint_Game.list_bad25 xs;
  }
}.

lemma table_test_marginal
  (sigma coins : R1_PKE_Codec_Semantics.bytes32) (b : bool) :
  mu (R1_N_Lazy_Eager.NE.MUniFinFun.dfun
      (fun (_ : R1_N25_Calendar_Law.ninput) =>
        R1_Seeded_Correction.dnoise_poly))
    (fun f => R1_N25_Projection.table_bad f sigma coins = b) =
  if sigma = coins then
    mu (dlist R1_Seeded_Correction.dnoise_poly 13)
      (fun xs => R1_N25_Joint_Game.list_bad13 xs = b)
  else
    mu (dlist R1_Seeded_Correction.dnoise_poly 25)
      (fun xs => R1_N25_Joint_Game.list_bad25 xs = b).
proof.
case: (sigma = coins) => hs.
- subst coins.
  have hmu := congr1 (fun db : bool distr => mu1 db b)
    (dmap (R1_N_Lazy_Eager.NE.MUniFinFun.dfun
      (fun (_ : R1_N25_Calendar_Law.ninput) =>
        R1_Seeded_Correction.dnoise_poly))
      (fun f => R1_N25_Projection.table_bad f sigma sigma))
    (dmap (dlist R1_Seeded_Correction.dnoise_poly 13)
      R1_N25_Joint_Game.list_bad13)
    (R1_N25_Joint_Game.table_bad13_distribution sigma).
  by rewrite /= !dmap1E /pred1 /(\o) /= in hmu; exact hmu.
- have hmu := congr1 (fun db : bool distr => mu1 db b)
    (dmap (R1_N_Lazy_Eager.NE.MUniFinFun.dfun
      (fun (_ : R1_N25_Calendar_Law.ninput) =>
        R1_Seeded_Correction.dnoise_poly))
      (fun f => R1_N25_Projection.table_bad f sigma coins))
    (dmap (dlist R1_Seeded_Correction.dnoise_poly 25)
      R1_N25_Joint_Game.list_bad25)
    (R1_N25_Joint_Game.table_bad25_distribution sigma coins hs).
  by rewrite /= !dmap1E /pred1 /(\o) /= in hmu; exact hmu.
qed.

type table_fun = R1_N25_Calendar_Law.ninput -> R1_PKE_Algebra.poly.
type table_draw = R1_PKE_Codec_Semantics.bytes32 *
  R1_PKE_Codec_Semantics.bytes32 * table_fun.
type list_draw = R1_PKE_Codec_Semantics.bytes32 *
  R1_PKE_Codec_Semantics.bytes32 * R1_PKE_Algebra.poly list.

op table_d : table_fun distr =
  R1_N_Lazy_Eager.NE.MUniFinFun.dfun
    (fun (_ : R1_N25_Calendar_Law.ninput) =>
      R1_Seeded_Correction.dnoise_poly).

op table_draw_d : table_draw distr =
  dlet R1_FO_Codec_Adapter.d32 (fun d =>
    dlet R1_FO_Codec_Adapter.d32 (fun coins =>
      dmap table_d (fun f => (d,coins,f)))).

op list_draw_d : list_draw distr =
  dlet R1_FO_Codec_Adapter.d32 (fun d =>
    dlet R1_FO_Codec_Adapter.d32 (fun coins =>
      dmap (if (R1_PKE_Codec_Semantics.kg_expand d).`2 = coins
        then dlist R1_Seeded_Correction.dnoise_poly 13
        else dlist R1_Seeded_Correction.dnoise_poly 25)
        (fun xs => (d,coins,xs)))).

module TableOneDraw = {
  proc main() : bool = {
    var x : table_draw;
    x <$ table_draw_d;
    return R1_N25_Projection.table_bad x.`3
      (R1_PKE_Codec_Semantics.kg_expand x.`1).`2 x.`2;
  }
}.

module ListOneDraw = {
  proc main() : bool = {
    var x : list_draw;
    x <$ list_draw_d;
    return if (R1_PKE_Codec_Semantics.kg_expand x.`1).`2 = x.`2
      then R1_N25_Joint_Game.list_bad13 x.`3
      else R1_N25_Joint_Game.list_bad25 x.`3;
  }
}.

module N25Draws = {
  proc main() : bool = {
    var f : table_fun;
    var d, coins : R1_PKE_Codec_Semantics.bytes32;
    d <$ R1_FO_Codec_Adapter.d32;
    coins <$ R1_FO_Codec_Adapter.d32;
    f <$ table_d;
    return R1_N25_Projection.table_bad f
      (R1_PKE_Codec_Semantics.kg_expand d).`2 coins;
  }
}.

module IdealListDraws = {
  proc main() : bool = {
    var d, coins : R1_PKE_Codec_Semantics.bytes32;
    var xs : R1_PKE_Algebra.poly list;
    d <$ R1_FO_Codec_Adapter.d32;
    coins <$ R1_FO_Codec_Adapter.d32;
    xs <$ if (R1_PKE_Codec_Semantics.kg_expand d).`2 = coins
      then dlist R1_Seeded_Correction.dnoise_poly 13
      else dlist R1_Seeded_Correction.dnoise_poly 25;
    return if (R1_PKE_Codec_Semantics.kg_expand d).`2 = coins
      then R1_N25_Joint_Game.list_bad13 xs
      else R1_N25_Joint_Game.list_bad25 xs;
  }
}.

equiv after_draws : N25After.main ~ N25Draws.main :
  true ==> ={res}.
proof.
proc.
swap{1} 2 2.
by auto => /> /table_d.
qed.

equiv list_after_draws : IdealListAfter.main ~ IdealListDraws.main :
  true ==> ={res}.
proof.
proc.
by auto => />.
qed.

equiv after_table_one : N25Draws.main ~ TableOneDraw.main :
  true ==> ={res}.
proof.
proc.
rndsem*{1} 0.
rnd.
by auto => /> /table_draw_d /table_d.
qed.

equiv list_after_one : IdealListDraws.main ~ ListOneDraw.main :
  true ==> ={res}.
proof.
proc.
rndsem*{1} 0.
rnd.
by auto => /> /list_draw_d.
qed.

lemma one_draw_result_distribution :
  dmap table_draw_d
    (fun (x : table_draw) => R1_N25_Projection.table_bad x.`3
      (R1_PKE_Codec_Semantics.kg_expand x.`1).`2 x.`2) =
  dmap list_draw_d
    (fun (x : list_draw) => if (R1_PKE_Codec_Semantics.kg_expand x.`1).`2 = x.`2
      then R1_N25_Joint_Game.list_bad13 x.`3
      else R1_N25_Joint_Game.list_bad25 x.`3).
proof.
rewrite /table_draw_d /list_draw_d !dmap_dlet.
apply eq_dlet => // d.
rewrite !dmap_dlet.
apply eq_dlet => // coins.
rewrite !dmap_comp /(\o) /= /table_d.
case: ((R1_PKE_Codec_Semantics.kg_expand d).`2 = coins) => hs.
- subst coins.
  by rewrite /= (R1_N25_Joint_Game.table_bad13_distribution
    (R1_PKE_Codec_Semantics.kg_expand d).`2).
- by rewrite /= (R1_N25_Joint_Game.table_bad25_distribution
    (R1_PKE_Codec_Semantics.kg_expand d).`2 coins hs).
qed.

lemma table_one_prob &m :
  Pr[TableOneDraw.main() @ &m : res] =
  mu table_draw_d
    (fun (x : table_draw) => R1_N25_Projection.table_bad x.`3
      (R1_PKE_Codec_Semantics.kg_expand x.`1).`2 x.`2).
proof.
byphoare (_ : true ==> res) => //.
by proc; rnd; auto.
qed.

lemma list_one_prob &m :
  Pr[ListOneDraw.main() @ &m : res] =
  mu list_draw_d
    (fun (x : list_draw) =>
      if (R1_PKE_Codec_Semantics.kg_expand x.`1).`2 = x.`2
      then R1_N25_Joint_Game.list_bad13 x.`3
      else R1_N25_Joint_Game.list_bad25 x.`3).
proof.
byphoare (_ : true ==> res) => //.
by proc; rnd; auto.
qed.

lemma one_draw_prob_eq &m :
  Pr[TableOneDraw.main() @ &m : res] =
  Pr[ListOneDraw.main() @ &m : res].
proof.
rewrite (table_one_prob &m) (list_one_prob &m).
have hmu := congr1 (fun db : bool distr => mu1 db true)
  (dmap table_draw_d
    (fun (x : table_draw) => R1_N25_Projection.table_bad x.`3
      (R1_PKE_Codec_Semantics.kg_expand x.`1).`2 x.`2))
  (dmap list_draw_d
    (fun (x : list_draw) =>
      if (R1_PKE_Codec_Semantics.kg_expand x.`1).`2 = x.`2
      then R1_N25_Joint_Game.list_bad13 x.`3
      else R1_N25_Joint_Game.list_bad25 x.`3))
  one_draw_result_distribution.
rewrite /= !dmap1E /pred1 /(\o) /= in hmu.
have hleft :
  mu table_draw_d (fun (x : table_draw) =>
    R1_N25_Projection.table_bad x.`3
      (R1_PKE_Codec_Semantics.kg_expand x.`1).`2 x.`2 = true) =
  mu table_draw_d (fun (x : table_draw) =>
    R1_N25_Projection.table_bad x.`3
      (R1_PKE_Codec_Semantics.kg_expand x.`1).`2 x.`2)
  by apply mu_eq => x; smt().
have hright :
  mu list_draw_d (fun (x : list_draw) =>
    (if (R1_PKE_Codec_Semantics.kg_expand x.`1).`2 = x.`2
      then R1_N25_Joint_Game.list_bad13 x.`3
      else R1_N25_Joint_Game.list_bad25 x.`3) = true) =
  mu list_draw_d (fun (x : list_draw) =>
    if (R1_PKE_Codec_Semantics.kg_expand x.`1).`2 = x.`2
    then R1_N25_Joint_Game.list_bad13 x.`3
    else R1_N25_Joint_Game.list_bad25 x.`3)
  by apply mu_eq => x; smt().
by smt().
qed.

lemma total_list_prob &m :
  Pr[R1_N25_Projection.N25Total.main() @ &m : res] =
  Pr[IdealListAfter.main() @ &m : res].
proof.
have h1 : Pr[R1_N25_Projection.N25Total.main() @ &m : res] =
    Pr[N25Seq.main() @ &m : res]
  by byequiv total_seq.
have h2 : Pr[N25Seq.main() @ &m : res] =
    Pr[N25After.main() @ &m : res]
  by byequiv seq_after.
have h3 : Pr[N25After.main() @ &m : res] =
    Pr[N25Draws.main() @ &m : res]
  by byequiv after_draws.
have h4 : Pr[N25Draws.main() @ &m : res] =
    Pr[TableOneDraw.main() @ &m : res]
  by byequiv after_table_one.
have h5 : Pr[IdealListAfter.main() @ &m : res] =
    Pr[IdealListDraws.main() @ &m : res]
  by byequiv list_after_draws.
have h6 : Pr[IdealListDraws.main() @ &m : res] =
    Pr[ListOneDraw.main() @ &m : res]
  by byequiv list_after_one.
have h7 := one_draw_prob_eq &m.
by smt().
qed.
