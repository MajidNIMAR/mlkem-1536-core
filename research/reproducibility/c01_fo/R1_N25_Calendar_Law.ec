(* Exact address lists for the R1 ideal-noise schedule. *)
require import AllCore Distr List R1_N25_Projection R1_N25_Joint_List
  R1_N_Lazy_Eager R1_Seeded_Correction R1_PKE_Codec_Semantics.
from Jasmin require import JWord.

type ninput = R1_PKE_Codec_Semantics.bytes32 * W8.t.

op addresses (seed : R1_PKE_Codec_Semantics.bytes32) (n : int) :
  ninput list =
  map (fun i => (seed, W8.of_int i)) (Iota.iota_ 0 n).

op addresses25 (sigma coins : R1_PKE_Codec_Semantics.bytes32) :
  ninput list = addresses sigma 12 ++ addresses coins 13.

lemma addresses_unique
  (seed : R1_PKE_Codec_Semantics.bytes32) (n : int) :
  0 <= n <= 13 => uniq (addresses seed n).
proof.
move=> hn.
rewrite /addresses (map_inj_in_uniq
  (fun i => (seed, W8.of_int i)) (Iota.iota_ 0 n)).
- move=> i j hi hj heq.
  have hi' : 0 <= i < 13 by rewrite Iota.mema_iota in hi; smt().
  have hj' : 0 <= j < 13 by rewrite Iota.mema_iota in hj; smt().
  have hword : W8.of_int i = W8.of_int j
    by move: heq => /(congr1 (fun (p : ninput) => p.`2)) /=.
  exact (R1_N25_Projection.nonce13_injective i j hi' hj' hword).
- exact (Iota.iota_uniq 0 n).
qed.

lemma addresses25_unique
  (sigma coins : R1_PKE_Codec_Semantics.bytes32) :
  sigma <> coins => uniq (addresses25 sigma coins).
proof.
move=> hneq.
rewrite /addresses25 cat_uniq.
split; first by apply addresses_unique; smt().
split; last by apply addresses_unique; smt().
apply/negP.
move=> /hasP [a] [ha hmem].
rewrite /addresses in ha.
rewrite /addresses in hmem.
move/mapP: ha => [i] [hi eqi].
move/mapP: hmem => [j] [hj eqj].
have hc : a.`1 = coins
  by move: eqi => /(congr1 (fun (p : ninput) => p.`1)) /=.
have hs : a.`1 = sigma
  by move: eqj => /(congr1 (fun (p : ninput) => p.`1)) /=.
by smt().
qed.

lemma total_table_25_distinct
  (sigma coins : R1_PKE_Codec_Semantics.bytes32) :
  sigma <> coins =>
  dmap (R1_N_Lazy_Eager.NE.MUniFinFun.dfun
      (fun (_ : ninput) => R1_Seeded_Correction.dnoise_poly))
    (fun f => map f (addresses25 sigma coins)) =
  djoinmap
    (fun (_ : ninput) => R1_Seeded_Correction.dnoise_poly)
    (addresses25 sigma coins).
proof.
move=> hneq.
apply R1_N25_Joint_List.dfun_proj_list.
- exact (addresses25_unique sigma coins hneq).
- by move=> x; apply R1_Seeded_Correction.dnoise_poly_ll.
qed.

lemma total_table_13_collision
  (seed : R1_PKE_Codec_Semantics.bytes32) :
  dmap (R1_N_Lazy_Eager.NE.MUniFinFun.dfun
      (fun (_ : ninput) => R1_Seeded_Correction.dnoise_poly))
    (fun f => map f (addresses seed 13)) =
  djoinmap
    (fun (_ : ninput) => R1_Seeded_Correction.dnoise_poly)
    (addresses seed 13).
proof.
apply R1_N25_Joint_List.dfun_proj_list.
- by apply addresses_unique; smt().
- by move=> x; apply R1_Seeded_Correction.dnoise_poly_ll.
qed.
