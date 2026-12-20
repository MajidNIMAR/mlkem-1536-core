(* Distributional steps from the R1 ideal table to the complete 25-output game. *)
require import AllCore Distr DList List R1_N25_Calendar_Law
  R1_N25_Projection R1_N25_PRG_Game R1_Seeded_Correction.
from Jasmin require import JWord.

lemma addresses_size (seed : R1_PKE_Codec_Semantics.bytes32) (n : int) :
  0 <= n => size (R1_N25_Calendar_Law.addresses seed n) = n.
proof.
move=> hn.
by rewrite /R1_N25_Calendar_Law.addresses size_map Iota.size_iota /max; smt().
qed.

lemma addresses_nth (w : R1_N25_Calendar_Law.ninput)
  (seed : R1_PKE_Codec_Semantics.bytes32)
  (n i : int) :
  0 <= i < n =>
  nth w (R1_N25_Calendar_Law.addresses seed n) i =
    (seed, W8.of_int i).
proof.
move=> hi.
rewrite /R1_N25_Calendar_Law.addresses.
rewrite (nth_map 0 w
  (fun j => (seed, W8.of_int j)) i (Iota.iota_ 0 n)).
- by rewrite Iota.size_iota /max; smt().
- by rewrite (Iota.nth_iota 0 n i 0) //=.
qed.

lemma addresses25_nth (sigma coins : R1_PKE_Codec_Semantics.bytes32)
  (i : int) :
  0 <= i < 25 =>
  nth (sigma, W8.of_int 0)
    (R1_N25_Calendar_Law.addresses25 sigma coins) i =
    if i < 12 then (sigma, W8.of_int i)
    else (coins, W8.of_int (i-12)).
proof.
move=> hi.
rewrite /R1_N25_Calendar_Law.addresses25 nth_cat
  (addresses_size sigma 12) //.
case: (i < 12) => hcase /=.
- by rewrite (addresses_nth (sigma,W8.of_int 0) sigma 12 i) //; smt().
- by rewrite (addresses_nth (sigma,W8.of_int 0) coins 13 (i-12)) //; smt().
qed.

lemma values25_nth
  (f : R1_N25_Calendar_Law.ninput -> R1_PKE_Algebra.poly)
  (sigma coins : R1_PKE_Codec_Semantics.bytes32) (i : int) :
  0 <= i < 25 =>
  nth R1_Ring.zero
    (map f (R1_N25_Calendar_Law.addresses25 sigma coins)) i =
  if i < 12 then f (sigma, W8.of_int i)
  else f (coins, W8.of_int (i-12)).
proof.
move=> hi.
rewrite (nth_map (sigma,W8.of_int 0) R1_Ring.zero f i
  (R1_N25_Calendar_Law.addresses25 sigma coins)).
- by rewrite /R1_N25_Calendar_Law.addresses25 size_cat
    (addresses_size sigma 12) // (addresses_size coins 13) //; smt().
- by rewrite (addresses25_nth sigma coins i hi); case: (i < 12) => //=.
qed.

lemma values13_nth
  (f : R1_N25_Calendar_Law.ninput -> R1_PKE_Algebra.poly)
  (seed : R1_PKE_Codec_Semantics.bytes32) (i : int) :
  0 <= i < 13 =>
  nth R1_Ring.zero
    (map f (R1_N25_Calendar_Law.addresses seed 13)) i =
  f (seed, W8.of_int i).
proof.
move=> hi.
rewrite (nth_map (seed,W8.of_int 0) R1_Ring.zero f i
  (R1_N25_Calendar_Law.addresses seed 13)).
- by rewrite (addresses_size seed 13) //; smt().
- by rewrite (addresses_nth (seed,W8.of_int 0) seed 13 i hi).
qed.

op list_vec6 (xs : R1_PKE_Algebra.poly list) (base : int) :
  R1_PKE_Algebra.vector =
  R1_N25_Lazy_Instance.vec6
    (nth R1_Ring.zero xs (base+0))
    (nth R1_Ring.zero xs (base+1))
    (nth R1_Ring.zero xs (base+2))
    (nth R1_Ring.zero xs (base+3))
    (nth R1_Ring.zero xs (base+4))
    (nth R1_Ring.zero xs (base+5)).

op list_bad25 (xs : R1_PKE_Algebra.poly list) : bool =
  R1_Ideal_N_Bad_Law.bad_eta
    (list_vec6 xs 0) (list_vec6 xs 6)
    (list_vec6 xs 12) (list_vec6 xs 18)
    (nth R1_Ring.zero xs 24).

op list_bad13 (xs : R1_PKE_Algebra.poly list) : bool =
  R1_Ideal_N_Bad_Law.bad_eta
    (list_vec6 xs 0) (list_vec6 xs 6)
    (list_vec6 xs 0) (list_vec6 xs 6)
    (nth R1_Ring.zero xs 12).

lemma table_bad_via_25
  (f : R1_N25_Calendar_Law.ninput -> R1_PKE_Algebra.poly)
  (sigma coins : R1_PKE_Codec_Semantics.bytes32) :
  R1_N25_Projection.table_bad f sigma coins =
  list_bad25 (map f (R1_N25_Calendar_Law.addresses25 sigma coins)).
proof.
rewrite /R1_N25_Projection.table_bad /R1_N25_Projection.table_vec6
  /list_bad25 /list_vec6.
by rewrite !(values25_nth f sigma coins) //=.
qed.

lemma table_bad_via_13
  (f : R1_N25_Calendar_Law.ninput -> R1_PKE_Algebra.poly)
  (seed : R1_PKE_Codec_Semantics.bytes32) :
  R1_N25_Projection.table_bad f seed seed =
  list_bad13 (map f (R1_N25_Calendar_Law.addresses seed 13)).
proof.
rewrite /R1_N25_Projection.table_bad /R1_N25_Projection.table_vec6
  /list_bad13 /list_vec6.
by rewrite !(values13_nth f seed) //=.
qed.

lemma table_25_as_dlist
  (sigma coins : R1_PKE_Codec_Semantics.bytes32) :
  djoinmap
    (fun (_ : R1_N25_Calendar_Law.ninput) => R1_Seeded_Correction.dnoise_poly)
    (R1_N25_Calendar_Law.addresses25 sigma coins) =
  dlist R1_Seeded_Correction.dnoise_poly 25.
proof.
rewrite /djoinmap map_nseq /R1_N25_Calendar_Law.addresses25
  size_cat (addresses_size sigma 12) // (addresses_size coins 13) //.
by rewrite -DList.dlist_djoin //=.
qed.

lemma table_13_as_dlist (seed : R1_PKE_Codec_Semantics.bytes32) :
  djoinmap
    (fun (_ : R1_N25_Calendar_Law.ninput) => R1_Seeded_Correction.dnoise_poly)
    (R1_N25_Calendar_Law.addresses seed 13) =
  dlist R1_Seeded_Correction.dnoise_poly 13.
proof.
rewrite /djoinmap map_nseq (addresses_size seed 13) //.
by rewrite -DList.dlist_djoin //=.
qed.

lemma table_bad25_distribution
  (sigma coins : R1_PKE_Codec_Semantics.bytes32) :
  sigma <> coins =>
  dmap (R1_N_Lazy_Eager.NE.MUniFinFun.dfun
      (fun (_ : R1_N25_Calendar_Law.ninput) =>
        R1_Seeded_Correction.dnoise_poly))
    (fun f => R1_N25_Projection.table_bad f sigma coins) =
  dmap (dlist R1_Seeded_Correction.dnoise_poly 25) list_bad25.
proof.
move=> hneq.
have hfun :
  (fun f => R1_N25_Projection.table_bad f sigma coins) =
  (list_bad25 \o
    (fun f => map f (R1_N25_Calendar_Law.addresses25 sigma coins)))
  by apply/fun_ext=> f; rewrite /(\o); exact (table_bad_via_25 f sigma coins).
by rewrite hfun -dmap_comp
  (R1_N25_Calendar_Law.total_table_25_distinct sigma coins hneq)
  (table_25_as_dlist sigma coins).
qed.

lemma table_bad13_distribution
  (seed : R1_PKE_Codec_Semantics.bytes32) :
  dmap (R1_N_Lazy_Eager.NE.MUniFinFun.dfun
      (fun (_ : R1_N25_Calendar_Law.ninput) =>
        R1_Seeded_Correction.dnoise_poly))
    (fun f => R1_N25_Projection.table_bad f seed seed) =
  dmap (dlist R1_Seeded_Correction.dnoise_poly 13) list_bad13.
proof.
have hfun :
  (fun f => R1_N25_Projection.table_bad f seed seed) =
  (list_bad13 \o
    (fun f => map f (R1_N25_Calendar_Law.addresses seed 13)))
  by apply/fun_ext=> f; rewrite /(\o); exact (table_bad_via_13 f seed).
by rewrite hfun -dmap_comp
  (R1_N25_Calendar_Law.total_table_13_collision seed)
  (table_13_as_dlist seed).
qed.

