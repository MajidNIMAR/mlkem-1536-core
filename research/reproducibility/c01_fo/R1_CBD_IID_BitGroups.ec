require import AllCore Distr DList List DistrExtra IntDiv BitEncoding.
from Jasmin require import JWord.
from Spec require import MLKEMLib.
import BS2Int.

op cbd3_six_bits (bs : bool list) : int =
  hamming_weight (take 3 bs) - hamming_weight (drop 3 bs).

lemma cbd3_six_bits_law :
  dmap (dlist {0,1} 6) cbd3_six_bits = dcbd 3.
proof.
rewrite (dcbd_eq_sample 3) 1:/# /dcbd_sample.
rewrite (_: 6 = 3 + 3) 1:/# dlist_add 1,2:/# dmap_comp.
apply eq_dmap_in => [[xs ys]] /supp_dprod [hx hy] /=.
have hxs : size xs = 3.
+ by apply (supp_dlist_size {0,1} 3 xs); [smt() | exact hx].
rewrite /cbd3_six_bits /(\o) /=.
by rewrite take_cat drop_cat hxs /= take0 drop0 cats0.
qed.

lemma cbd3_iid_256 :
  dmap (dlist (dlist {0,1} 6) 256) (map cbd3_six_bits) =
  dlist (dcbd 3) 256.
proof.
by rewrite -dlist_dmap cbd3_six_bits_law.
qed.

lemma byte_bits8_law :
  dmap W8.dword W8.w2bits = dlist {0,1} 8.
proof.
rewrite dword_bits dmap_comp.
apply dmap_id_eq_in => bits hbits /=.
have hsize : size bits = 8.
+ by apply (supp_dlist_size {0,1} 8 bits); smt().
by rewrite W8.bits2wK.
qed.

lemma bytes3_bits24_law :
  dmap (dlist W8.dword 3) (flatten \o map W8.w2bits) =
  dlist {0,1} 24.
proof.
rewrite -dmap_comp -dlist_dmap byte_bits8_law.
rewrite (_: 24 = 8 * 3) 1:/# dlist_mul //.
qed.

lemma bytes_n_bits8n_law n :
  0 <= n =>
  dmap (dlist W8.dword n) (flatten \o map W8.w2bits) =
  dlist {0,1} (8 * n).
proof.
move=> hn.
rewrite -dmap_comp -dlist_dmap byte_bits8_law.
by rewrite dlist_mul //.
qed.

lemma bytes192_bits1536_law :
  dmap (dlist W8.dword 192) (flatten \o map W8.w2bits) =
  dlist {0,1} 1536.
proof.
by rewrite (bytes_n_bits8n_law 192) 1:/#.
qed.

op group6 (bs : bool list) : bool list list =
  mkseq (fun i => take 6 (drop (6 * i) bs)) 256.

lemma group6_flatten (gs : bool list list) :
  size gs = 256 =>
  (forall g, g \in gs => size g = 6) =>
  group6 (flatten gs) = gs.
proof.
move=> hsize hgroup.
apply (eq_from_nth []).
+ by rewrite /group6 size_mkseq hsize.
move=> i.
rewrite /group6 size_mkseq => hi.
rewrite nth_mkseq 1:/# /=.
rewrite (drop_flatten_ctt 6 i gs hgroup).
rewrite (drop_nth [] i gs) 1:/# flatten_cons.
have hrow : size (nth [] gs i) = 6.
+ by apply hgroup; apply mem_nth; smt().
by rewrite take_catl 1:/# -hrow take_size.
qed.

lemma bits1536_groups256_law :
  dmap (dlist {0,1} 1536) group6 =
  dlist (dlist {0,1} 6) 256.
proof.
rewrite (_: 1536 = 6 * 256) 1:/# dlist_mul // dmap_comp.
apply dmap_id_eq_in => gs hgs /=.
have hsize : size gs = 256.
+ by apply (supp_dlist_size (dlist {0,1} 6) 256 gs); smt().
have hgroup : forall g, g \in gs => size g = 6.
+ move=> g hg.
  have hg' : g \in dlist {0,1} 6.
  + have hall : all (support (dlist {0,1} 6)) gs.
    + by move: hgs; rewrite (supp_dlist (dlist {0,1} 6) 256 gs) 1:/#; smt().
    by move: hall; rewrite allP => /(_ g hg).
  by apply (supp_dlist_size {0,1} 6 g); smt().
by rewrite (group6_flatten gs hsize hgroup).
qed.

op byte_list_to_cbd_list (bs : W8.t list) : int list =
  map cbd3_six_bits (group6 (flatten (map W8.w2bits bs))).

lemma byte_list_to_cbd_iid :
  dmap (dlist W8.dword 192) byte_list_to_cbd_list =
  dlist (dcbd 3) 256.
proof.
have h1 :
    dmap (dlist W8.dword 192) byte_list_to_cbd_list =
    dmap (dmap (dlist W8.dword 192) (flatten \o map W8.w2bits))
      (map cbd3_six_bits \o group6).
+ by rewrite dmap_comp /byte_list_to_cbd_list /(\o).
rewrite h1 bytes192_bits1536_law.
rewrite -dmap_comp bits1536_groups256_law.
exact cbd3_iid_256.
qed.

lemma byte_bit_at (w : W8.t) i :
  0 <= i < 8 =>
  (W8.to_uint w %/ 2^i) %% 2 = b2i (nth false (W8.w2bits w) i).
proof.
move=> hi.
rewrite W8.to_uintE.
rewrite bs2int_div 1:/#.
rewrite (_: 2 = 2^1) 1:/# bs2int_mod 1:/#.
rewrite (drop_nth false i (W8.w2bits w)) 1:W8.size_w2bits' 1:/#.
by rewrite take_cons /= take0 bs2int_cons bs2int_nil /=.
qed.
