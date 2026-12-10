(* Bit-level R1 codec lemmas adapted from Formosa EncDecCorrectness.ec,
   pinned Formosa commit 519f154. This changes the admissible width to 13. *)
require import AllCore IntDiv List Ring.
from Jasmin require import JWord.
from JazzEC require import Array32 Array160 Array256 Array416.
from Spec require import Serialization.
require import EclibExtra JWordList BitEncoding.
import BitChunking BS2Int Serialization.

lemma size_take_le ['a] (n : int) (s : 'a list) :
  0 <= n => size (take n s) = if n <= size s then n else size s
  by smt(size_take).

lemma BitsToBytesK x : 8 %| size x => BytesToBits (BitsToBytes x) = x.
move => Hx.
rewrite /BitsToBytes /BytesToBits.
rewrite -map_comp /(\o) /=.
have [H _]:= (eq_in_map (fun (x0 : bool list) => w2bits (W8.bits2w x0)) idfun (chunk 8 x)).
rewrite H;1: by move => x0 memX0 /=; rewrite W8.bits2wK; smt(in_chunk_size).
rewrite map_id chunkK //.
qed.

lemma BytesToBitsK x : (BitsToBytes (BytesToBits x)) = x.
rewrite /BitsToBytes /BytesToBits.
rewrite flattenK;1,2: smt(mapP W8.size_w2bits').
rewrite -map_comp /(\o).
have [H _]:= (eq_in_map (fun (x0 : W8.t) => W8.bits2w (W8.w2bits x0)) idfun x).
rewrite H;1: by move => x0 memX0 /=.
by smt(map_id).
qed.

lemma encodeK13 n l :
    1 <= n <= 13 => 8 %| n*size l => all (fun i => 0 <= i < 2^n) l => l  = (ByteDecode n) (ByteEncode n l).
move => Hn Hsize Hrng.
rewrite /ByteEncode /ByteDecode.
have Hsize' : size l = size (map bs2int (chunk n (BytesToBits (BitsToBytes (flatten (map (int2bs n) l)))))).
+ rewrite size_map BitsToBytesK.
  + rewrite (EclibExtra.size_flatten' n);1:by smt(mapP size_int2bs).
    rewrite size_map /#.
  rewrite size_chunk 1:/#.
  rewrite (EclibExtra.size_flatten' n);1:by smt(mapP size_int2bs).
  by rewrite size_map /#.
apply (eq_from_nth witness);1: by exact Hsize'.
move => i ib.
rewrite  (nth_map []); 1:smt(size_map).
rewrite BitsToBytesK.
+ rewrite (EclibExtra.size_flatten' n);1:by smt(mapP size_int2bs).
  by rewrite size_map /#.
rewrite JWordList.nth_chunk 1,2:/#.
+ rewrite (EclibExtra.size_flatten' n);1:by smt(mapP size_int2bs).
  rewrite size_map (: n*i + n = n * (i+1)) 1:/#.
  by apply StdOrder.IntOrder.ler_pmul2l; smt().
have -> : (take n (drop (n * i) (flatten (map (int2bs n) l)))) = (nth [] (map (int2bs n) l) i); last first.
- rewrite (nth_map witness) // int2bsK 1:/# //.
  by move/List.allP: Hrng; apply; rewrite mem_nth.
apply (eq_from_nth witness).
+ rewrite size_take_le 1:/# ifT.
  + rewrite size_drop 1:/# (EclibExtra.size_flatten' n);1:smt(mapP size_int2bs).
    rewrite size_map /max (: n * size l - n * i = n * (size l - i)) 1:/#.
    rewrite (: 0 < n * (size l - i)) /=;1:smt(StdOrder.IntOrder.divr_gt0).
    have := StdOrder.IntOrder.ler_pmul2l n _ 1 (size l -i);smt().
    by rewrite (nth_map witness _ _ _ _ ib) size_int2bs /#.
move => ii iib.
have ? : size (take n (drop (n * i) (flatten (map (int2bs n) l)))) = n.
rewrite size_take_le 1:/# ifT //.
  + rewrite size_drop 1:/# (EclibExtra.size_flatten' n);1:smt(mapP size_int2bs).
    rewrite size_map /max (: n * size l - n * i = n * (size l - i)) 1:/#.
    rewrite (: 0 < n * (size l - i)) /=.
    have := StdOrder.IntOrder.divr_gt0 n (size l - i) _ _;1..3:smt().
    by have := StdOrder.IntOrder.ler_pmul2l n _ 1 (size l -i);smt().
have {2}-> : ii = (i*n + ii) %% n  by rewrite modzMDl modz_small; smt().
have {2}-> : i = (i*n + ii) %/ n by smt().
rewrite -nth_flatten;1: by rewrite allP => x; rewrite mapP => He /=;elim He;smt(size_int2bs).
rewrite nth_take 1,2:/# nth_drop 1,2:/#.
by smt().
qed.


lemma size_decode13 k n l :
 1 <= k <= 6  =>
 1 <= n <= 13 => size l = k*32*n =>  size (ByteDecode n l) = k*256.
move => Hn Hsize.
rewrite /ByteDecode size_map size_chunk 1:/# /BytesToBits (EclibExtra.size_flatten' 8);1:smt(mapP W8.size_w2bits').
by rewrite size_map /#.
qed.

lemma size_encode13 k n l :
 1 <= k <= 6  =>
 1 <= n <= 13 => size l = k*256 =>  size (ByteEncode n l) = k*32*n.
move => Hn Hsize.
rewrite /ByteEncode size_map size_chunk 1:/# (EclibExtra.size_flatten' n); 1:smt(mapP size_int2bs).
by rewrite size_map /#.
qed.


lemma size_BytesToBits_list l :
  size (BytesToBits l) = 8*size l.
rewrite /BytesToBits (EclibExtra.size_flatten' 8).
+ move => x; rewrite mapP => He; elim He;smt(W8.size_w2bits').
by rewrite size_map.
qed.

lemma decodeK13 n l :
  1 <= n <= 13 => n %| 8*size l => l = (ByteEncode n) (ByteDecode n l).
move => Hn Hsize.
rewrite /ByteEncode /ByteDecode.
have Hsize' : size l = size (BitsToBytes (flatten (map (int2bs n) (map bs2int (chunk n (BytesToBits l)))))).
+ rewrite /BitsToBytes size_map size_chunk 1:/# (EclibExtra.size_flatten' n).
  + move => x; rewrite mapP => He;elim He.
    smt(size_int2bs).
  rewrite !size_map size_iota /BytesToBits (EclibExtra.size_flatten' 8).
  + move => x; rewrite mapP => He;elim He.
    smt(W8.size_w2bits').
  rewrite size_map.
  rewrite /max;case (0 < 8 * size l %/ n);1:smt().
  smt(divz_ge0 size_ge0).
rewrite -map_comp /(\o).
have [ H _] := eq_in_map (fun (x : bool list) => int2bs n (bs2int x)) idfun (chunk n (BytesToBits l)).
rewrite H /=; 1:smt(in_chunk_size bs2intK).
rewrite map_id chunkK 1:/#.
rewrite size_BytesToBits_list /#.
by rewrite BytesToBitsK.
qed.

(* One R1 polynomial occupies 256 * 13 / 8 = 416 bytes. *)
op encode13 (a : int Array256.t) : W8.t Array416.t =
  Array416.of_list W8.zero (ByteEncode 13 (to_list a)).
op decode13 (a : W8.t Array416.t) : int Array256.t =
  Array256.of_list 0 (ByteDecode 13 (to_list a)).

lemma decode13_encode13_bytes : cancel decode13 encode13.
proof.
rewrite /cancel /encode13 /decode13 => x.
rewrite of_listK; 1: by rewrite (size_decode13 1 13); [by smt() | by smt() | by rewrite Array416.size_to_list /= | ].
rewrite -decodeK13 1:/#; 1: smt(Array416.size_to_list).
by apply Array416.to_listK.
qed.

lemma encode13_decode13_coefficients (x : int Array256.t) :
  (forall i, 0 <= i < 256 => 0 <= x.[i] < 7681) =>
  x = decode13 (encode13 x).
proof.
move=> hi; rewrite /encode13 /decode13.
apply Array256.tP => k kb.
rewrite get_of_list // of_listK; 1: by rewrite (size_encode13 1 13) /=; [by smt() | by smt() | by rewrite Array256.size_to_list /= | ].
rewrite -encodeK13 1:/#; [smt(Array256.size_to_list) | rewrite /= allP /= /to_list; smt(mkseqP) | ].
rewrite -(get_to_list).
by rewrite (nth_change_dfl witness 0); 1: smt(Array256.size_to_list).
qed.

op encode5 (a : int Array256.t) : W8.t Array160.t =
  Array160.of_list W8.zero (ByteEncode 5 (to_list a)).
op decode5 (a : W8.t Array160.t) : int Array256.t =
  Array256.of_list 0 (ByteDecode 5 (to_list a)).

lemma decode5_encode5_bytes : cancel decode5 encode5.
proof.
rewrite /cancel /encode5 /decode5 => x.
rewrite of_listK; 1: by rewrite (size_decode13 1 5); [by smt() | by smt() | by rewrite Array160.size_to_list /= | ].
rewrite -decodeK13 1:/#; 1: smt(Array160.size_to_list).
by apply Array160.to_listK.
qed.

lemma encode5_decode5_coefficients (x : int Array256.t) :
  (forall i, 0 <= i < 256 => 0 <= x.[i] < 32) =>
  x = decode5 (encode5 x).
proof.
move=> hi; rewrite /encode5 /decode5.
apply Array256.tP => k kb.
rewrite get_of_list // of_listK; 1: by rewrite (size_encode13 1 5) /=; [by smt() | by smt() | by rewrite Array256.size_to_list /= | ].
rewrite -encodeK13 1:/#; [smt(Array256.size_to_list) | rewrite /= allP /= /to_list; smt(mkseqP) | ].
rewrite -(get_to_list).
by rewrite (nth_change_dfl witness 0); 1: smt(Array256.size_to_list).
qed.

op encode1 (a : int Array256.t) : W8.t Array32.t =
  Array32.of_list W8.zero (ByteEncode 1 (to_list a)).
op decode1 (a : W8.t Array32.t) : int Array256.t =
  Array256.of_list 0 (ByteDecode 1 (to_list a)).

lemma decode1_encode1_bytes : cancel decode1 encode1.
proof.
rewrite /cancel /encode1 /decode1 => x.
rewrite of_listK; 1: by rewrite (size_decode13 1 1); [by smt() | by smt() | by rewrite Array32.size_to_list /= | ].
rewrite -decodeK13 1:/#; 1: smt(Array32.size_to_list).
by apply Array32.to_listK.
qed.

lemma encode1_decode1_bits (x : int Array256.t) :
  (forall i, 0 <= i < 256 => 0 <= x.[i] < 2) =>
  x = decode1 (encode1 x).
proof.
move=> hi; rewrite /encode1 /decode1.
apply Array256.tP => k kb.
rewrite get_of_list // of_listK; 1: by rewrite (size_encode13 1 1) /=; [by smt() | by smt() | by rewrite Array256.size_to_list /= | ].
rewrite -encodeK13 1:/#; [smt(Array256.size_to_list) | rewrite /= allP /= /to_list; smt(mkseqP) | ].
rewrite -(get_to_list).
by rewrite (nth_change_dfl witness 0); 1: smt(Array256.size_to_list).
qed.

lemma decode1_bit_range (a : W8.t Array32.t) k :
  0 <= k < 256 => 0 <= (decode1 a).[k] < 2.
proof.
move=> hk; rewrite /decode1 get_of_list // /ByteDecode (nth_map witness).
+ by rewrite size_chunk 1:/# size_BytesToBits_list size_to_list //=.
have h := bs2int_le2Xs (nth witness (chunk 1 (BytesToBits (to_list a))) k).
rewrite size_nth_chunk //= in h.
+ by rewrite size_BytesToBits_list size_to_list //=.
by smt(bs2int_ge0).
qed.

