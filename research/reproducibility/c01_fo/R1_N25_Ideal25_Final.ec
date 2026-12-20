(* Exact bad-event probability law for the total ideal N table and the
   sequential Ideal25 game. Fixed SHAKE is outside this theorem. *)
require import AllCore Distr DList List R1_N25_Typed_Bridge
  R1_N25_PRG_Game R1_Seeded_Correction R1_Product5_Algebra.

type five = R1_N25_Typed_Bridge.five.
type three = R1_N25_Typed_Bridge.three.

op dvv : (R1_PKE_Algebra.vector * R1_PKE_Algebra.vector) distr =
  R1_Seeded_Correction.dnoise_vector `*`
    R1_Seeded_Correction.dnoise_vector.

op dpoly : R1_PKE_Algebra.poly distr =
  R1_Seeded_Correction.dnoise_poly.

op collision_proj (x : five) : three =
  (x.`1, x.`2.`2).

lemma dvv_ll : is_lossless dvv.
proof.
by rewrite /dvv dprod_ll !R1_Seeded_Correction.dnoise_vector_ll.
qed.

lemma drop_ignored_pair (se : R1_PKE_Algebra.vector *
    R1_PKE_Algebra.vector) :
  dmap (dvv `*` dpoly)
    (fun (re : (R1_PKE_Algebra.vector * R1_PKE_Algebra.vector) *
      R1_PKE_Algebra.poly) => (se,re.`2)) =
  dmap dpoly (fun z => (se,z)).
proof.
rewrite (dprod_marginalR dvv dpoly (fun z => (se,z))).
have hw : weight dvv = 1%r by exact (is_losslessP dvv dvv_ll).
by rewrite hw dscalar1.
qed.

lemma collision_projection :
  dmap R1_N25_Typed_Bridge.five_d collision_proj =
  R1_N25_Typed_Bridge.three_d.
proof.
have hmid :
  dmap R1_N25_Typed_Bridge.five_d collision_proj =
  dlet dvv (fun se => dmap dpoly (fun z => (se,z))).
  rewrite /R1_N25_Typed_Bridge.five_d /dvv /dpoly
    dmap_dprodE.
  apply eq_dlet => // se.
  by rewrite /collision_proj /= -/dvv -/dpoly drop_ignored_pair.
by rewrite hmid /R1_N25_Typed_Bridge.three_d /dvv /dpoly
  -dprod_dlet.
qed.

lemma collision_bad_distribution :
  dmap R1_N25_Typed_Bridge.five_d
    (fun x => R1_N25_Typed_Bridge.three_bad (collision_proj x)) =
  dmap R1_N25_Typed_Bridge.three_d
    R1_N25_Typed_Bridge.three_bad.
proof.
by rewrite -collision_projection dmap_comp /(\o) /=.
qed.

type left5 =
  ((R1_PKE_Algebra.vector * R1_PKE_Algebra.vector) *
   (R1_PKE_Algebra.vector * R1_PKE_Algebra.vector)) *
    R1_PKE_Algebra.poly.

op left5_d : left5 distr = (dvv `*` dvv) `*` dpoly.

op assoc5 (x : left5) : five = (x.`1.`1,(x.`1.`2,x.`2)).

lemma assoc5_distribution :
  dmap left5_d assoc5 = R1_N25_Typed_Bridge.five_d.
proof.
have ht : R1_N25_Typed_Bridge.five_d = dvv `*` (dvv `*` dpoly)
  by rewrite /R1_N25_Typed_Bridge.five_d /dvv /dpoly.
rewrite ht /left5_d dmap_dprodE
  R1_Product5_Algebra.dlet_dprodE.
rewrite dprod_dlet.
apply eq_dlet => // se.
have hright :
  dlet (dvv `*` dpoly) (fun b => dunit (se,b)) =
  dlet dvv (fun re => dlet dpoly (fun z => dunit (se,(re,z))))
  by exact (R1_Product5_Algebra.dlet_dprodE dvv dpoly
    (fun b => dunit (se,b))).
rewrite hright.
apply eq_dlet => // re.
by rewrite /dmap /assoc5 /=.
qed.

type flat5 = R1_PKE_Algebra.vector * R1_PKE_Algebra.vector *
  R1_PKE_Algebra.vector * R1_PKE_Algebra.vector *
  R1_PKE_Algebra.poly.

op flat5_d : flat5 distr =
  dlet R1_Seeded_Correction.dnoise_vector (fun s =>
  dlet R1_Seeded_Correction.dnoise_vector (fun e =>
  dlet R1_Seeded_Correction.dnoise_vector (fun r =>
  dlet R1_Seeded_Correction.dnoise_vector (fun e1 =>
  dmap R1_Seeded_Correction.dnoise_poly
    (fun e2 => (s,e,r,e1,e2)))))).

op nest5 (x : flat5) : left5 =
  (((x.`1,x.`2),(x.`3,x.`4)),x.`5).

lemma flat5_to_left5 : dmap flat5_d nest5 = left5_d.
proof.
rewrite /flat5_d /nest5.
rewrite (R1_Product5_Algebra.flat_to_nested5
  R1_Seeded_Correction.dnoise_vector
  R1_Seeded_Correction.dnoise_vector
  R1_Seeded_Correction.dnoise_vector
  R1_Seeded_Correction.dnoise_vector
  R1_Seeded_Correction.dnoise_poly).
rewrite /left5_d /dvv /dpoly.
exact (R1_Product5_Algebra.seq_product5
  R1_Seeded_Correction.dnoise_vector
  R1_Seeded_Correction.dnoise_vector
  R1_Seeded_Correction.dnoise_vector
  R1_Seeded_Correction.dnoise_vector
  R1_Seeded_Correction.dnoise_poly).
qed.

lemma flat5_to_five :
  dmap flat5_d (assoc5 \o nest5) = R1_N25_Typed_Bridge.five_d.
proof.
by rewrite -assoc5_distribution -flat5_to_left5 dmap_comp.
qed.

module Ideal25Flat = {
  proc main() : bool = {
    var d, sigma, coins : R1_PKE_Codec_Semantics.bytes32;
    var v : flat5;
    d <$ R1_FO_Codec_Adapter.d32;
    sigma <- (R1_PKE_Codec_Semantics.kg_expand d).`2;
    coins <$ R1_FO_Codec_Adapter.d32;
    v <$ flat5_d;
    return if sigma = coins
      then R1_Ideal_N_Bad_Law.bad_eta v.`1 v.`2 v.`1 v.`2 v.`5
      else R1_Ideal_N_Bad_Law.bad_eta v.`1 v.`2 v.`3 v.`4 v.`5;
  }
}.

equiv ideal_seq_flat :
  R1_N25_PRG_Game.Ideal25.main ~ Ideal25Flat.main :
  test{1} = R1_Ideal_N_Bad_Law.bad_eta ==> ={res}.
proof.
proc.
seq 3 3 : (={d,sigma,coins} /\ test{1} = R1_Ideal_N_Bad_Law.bad_eta).
- by auto => />.
rndsem*{1} 0.
rnd.
by auto => /> /flat5_d.
qed.

op flat_bad (v : flat5) (same_seed : bool) : bool =
  if same_seed
  then R1_Ideal_N_Bad_Law.bad_eta v.`1 v.`2 v.`1 v.`2 v.`5
  else R1_Ideal_N_Bad_Law.bad_eta v.`1 v.`2 v.`3 v.`4 v.`5.

lemma flat_distinct_distribution :
  dmap flat5_d (fun v => flat_bad v false) =
  dmap R1_N25_Typed_Bridge.five_d R1_N25_Typed_Bridge.five_bad.
proof.
rewrite -flat5_to_five dmap_comp.
congr.
by apply/fun_ext => v; rewrite /(\o) /flat_bad /R1_N25_Typed_Bridge.five_bad
  /assoc5 /nest5 /=.
qed.

lemma flat_collision_distribution :
  dmap flat5_d (fun v => flat_bad v true) =
  dmap R1_N25_Typed_Bridge.three_d R1_N25_Typed_Bridge.three_bad.
proof.
rewrite -collision_bad_distribution -flat5_to_five dmap_comp.
congr.
by apply/fun_ext => v; rewrite /(\o) /flat_bad
  /R1_N25_Typed_Bridge.three_bad /collision_proj /assoc5 /nest5 /=.
qed.

lemma flat_conditional_distribution (same_seed : bool) :
  dmap flat5_d (fun v => flat_bad v same_seed) =
  if same_seed
  then dmap R1_N25_Typed_Bridge.three_d R1_N25_Typed_Bridge.three_bad
  else dmap R1_N25_Typed_Bridge.five_d R1_N25_Typed_Bridge.five_bad.
proof.
case: same_seed.
- by rewrite flat_collision_distribution.
- by rewrite flat_distinct_distribution.
qed.

module IdealFlatDraws = {
  proc main() : bool = {
    var d, coins : R1_PKE_Codec_Semantics.bytes32;
    var v : flat5;
    d <$ R1_FO_Codec_Adapter.d32;
    coins <$ R1_FO_Codec_Adapter.d32;
    v <$ flat5_d;
    return flat_bad v ((R1_PKE_Codec_Semantics.kg_expand d).`2 = coins);
  }
}.

equiv ideal_flat_draws : Ideal25Flat.main ~ IdealFlatDraws.main :
  true ==> ={res}.
proof.
proc.
swap{1} 2 2.
by auto => /> /flat_bad.
qed.

type flat_draw = R1_PKE_Codec_Semantics.bytes32 *
  R1_PKE_Codec_Semantics.bytes32 * flat5.

op flat_draw_d : flat_draw distr =
  dlet R1_FO_Codec_Adapter.d32 (fun d =>
    dlet R1_FO_Codec_Adapter.d32 (fun coins =>
      dmap flat5_d (fun v => (d,coins,v)))).

op flat_test (x : flat_draw) : bool =
  flat_bad x.`3 ((R1_PKE_Codec_Semantics.kg_expand x.`1).`2 = x.`2).

module FlatOneDraw = {
  proc main() : bool = {
    var x : flat_draw;
    x <$ flat_draw_d;
    return flat_test x;
  }
}.

equiv ideal_flat_one : IdealFlatDraws.main ~ FlatOneDraw.main :
  true ==> ={res}.
proof.
proc.
rndsem*{1} 0.
rnd.
by auto => /> /flat_draw_d /flat_test.
qed.

lemma flat_output_distribution :
  dmap flat_draw_d flat_test = R1_N25_Typed_Bridge.typed_bool_d.
proof.
rewrite /flat_draw_d /R1_N25_Typed_Bridge.typed_bool_d dmap_dlet.
apply eq_dlet => // d.
rewrite dmap_dlet.
apply eq_dlet => // coins.
rewrite dmap_comp /(\o) /flat_test /=.
exact (flat_conditional_distribution
  ((R1_PKE_Codec_Semantics.kg_expand d).`2 = coins)).
qed.

lemma flat_one_prob &m :
  Pr[FlatOneDraw.main() @ &m : res] = mu flat_draw_d flat_test.
proof.
byphoare (_ : true ==> res) => //.
by proc; rnd; auto.
qed.

lemma flat_typed_prob &m :
  Pr[FlatOneDraw.main() @ &m : res] =
  mu1 R1_N25_Typed_Bridge.typed_bool_d true.
proof.
rewrite (flat_one_prob &m).
have hmu :
  mu1 (dmap flat_draw_d flat_test) true =
  mu1 R1_N25_Typed_Bridge.typed_bool_d true
  by rewrite flat_output_distribution.
rewrite dmap1E /pred1 /(\o) /= in hmu.
have hbool :
  mu flat_draw_d (fun x => flat_test x = true) =
  mu flat_draw_d flat_test
  by apply mu_eq => x; smt().
rewrite /mu1 /pred1.
by smt().
qed.

lemma ideal25_typed_prob &m :
  Pr[R1_N25_PRG_Game.Ideal25.main(R1_Ideal_N_Bad_Law.bad_eta)
    @ &m : res] =
  mu1 R1_N25_Typed_Bridge.typed_bool_d true.
proof.
have h1 : Pr[R1_N25_PRG_Game.Ideal25.main(R1_Ideal_N_Bad_Law.bad_eta)
    @ &m : res] = Pr[Ideal25Flat.main() @ &m : res]
  by byequiv ideal_seq_flat => //.
have h2 : Pr[Ideal25Flat.main() @ &m : res] =
    Pr[IdealFlatDraws.main() @ &m : res]
  by byequiv ideal_flat_draws.
have h3 : Pr[IdealFlatDraws.main() @ &m : res] =
    Pr[FlatOneDraw.main() @ &m : res]
  by byequiv ideal_flat_one.
have h4 := flat_typed_prob &m.
by smt().
qed.

lemma n25_total_ideal25_prob &m :
  Pr[R1_N25_Projection.N25Total.main() @ &m : res] =
  Pr[R1_N25_PRG_Game.Ideal25.main(R1_Ideal_N_Bad_Law.bad_eta)
    @ &m : res].
proof.
have h1 := R1_N25_Total_Ideal.total_list_prob &m.
have h2 := R1_N25_Typed_Bridge.ideal_list_typed_prob &m.
have h3 := ideal25_typed_prob &m.
by smt().
qed.
