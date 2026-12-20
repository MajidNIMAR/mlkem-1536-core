require import AllCore IntDiv List Distr DList DistrExtra
  R1_CBD_IID_BitGroups R1_Sampler_Core R1_Seeded_Correction.
from Jasmin require import JWord.
from JazzEC require import Array192.

lemma bits_prefix_size (xs : W8.t list) i :
  0 <= i <= size xs =>
  sumz (map size (take i (map W8.w2bits xs))) = 8 * i.
proof.
move=> hi.
have hall : forall g, g \in take i (map W8.w2bits xs) => size g = 8.
+ move=> g hg.
  have hg' : g \in map W8.w2bits xs.
  + by apply (mem_take i (map W8.w2bits xs) g).
  move: hg'; rewrite mapP => [[w [_ ->]]].
  by rewrite W8.size_w2bits'.
have hle : 0 <= i <= size (map W8.w2bits xs).
+ by rewrite size_map.
have hsz : size (take i (map W8.w2bits xs)) = i.
+ by rewrite (size_takel i (map W8.w2bits xs) hle).
by rewrite -size_flatten (size_flatten_ctt 8 _ hall) hsz.
qed.

lemma flat_byte_bit (xs : W8.t list) k :
  size xs = 192 => 0 <= k < 1536 =>
  nth false (flatten (map W8.w2bits xs)) k =
  nth false (W8.w2bits (nth witness xs (k %/ 8))) (k %% 8).
proof.
move=> hsize hk.
have hi : 0 <= k %/ 8 < 192.
+ by smt(divz_eqP).
have hj : 0 <= k %% 8 < 8.
+ by smt(pmod_small).
have hprefix :
  sumz (map size (take (k %/ 8) (map W8.w2bits xs))) + k %% 8 = k.
+ rewrite bits_prefix_size 1:/#.
  by smt(divz_eq).
have hmap :
  nth [] (map W8.w2bits xs) (k %/ 8) =
  W8.w2bits (nth witness xs (k %/ 8)).
+ by apply (nth_map witness [] W8.w2bits (k %/ 8) xs); smt().
have hflat := nth_flatten [] false (map W8.w2bits xs)
  (k %/ 8) (k %% 8) _ _.
+ by rewrite size_map hsize.
+ by rewrite hmap W8.size_w2bits'.
by rewrite hprefix hmap in hflat.
qed.

lemma sampler_bit_at_list (xs : W8.t list) k :
  size xs = 192 => 0 <= k < 1536 =>
  R1_Sampler_Core.bit_at (Array192.of_list witness xs) k =
  b2i (nth false (flatten (map W8.w2bits xs)) k).
proof.
move=> hsize hk.
have hi : 0 <= k %/ 8 < 192.
+ by smt(divz_eqP).
have hj : 0 <= k %% 8 < 8.
+ by smt(pmod_small).
rewrite /R1_Sampler_Core.bit_at Array192.get_of_list 1:/#.
rewrite (R1_CBD_IID_BitGroups.byte_bit_at
  (nth witness xs (k %/ 8)) (k %% 8) hj).
by rewrite (flat_byte_bit xs k hsize hk).
qed.

op six_nth (bs : bool list) j : bool list =
  [nth false bs (6*j); nth false bs (6*j+1);
   nth false bs (6*j+2); nth false bs (6*j+3);
   nth false bs (6*j+4); nth false bs (6*j+5)].

lemma group6_nth_six (bs : bool list) j :
  size bs = 1536 => 0 <= j < 256 =>
  nth [] (R1_CBD_IID_BitGroups.group6 bs) j = six_nth bs j.
proof.
move=> hsize hj.
rewrite /R1_CBD_IID_BitGroups.group6 nth_mkseq 1:/# /=.
rewrite (drop_nth false (6*j) bs) 1:/#.
rewrite (drop_nth false (6*j+1) bs) 1:/#.
rewrite (drop_nth false (6*j+2) bs) 1:/#.
rewrite (drop_nth false (6*j+3) bs) 1:/#.
rewrite (drop_nth false (6*j+4) bs) 1:/#.
rewrite (drop_nth false (6*j+5) bs) 1:/#.
by rewrite /six_nth !take_cons /= take0.
qed.

lemma cbd3_six_nth (bs : bool list) j :
  R1_CBD_IID_BitGroups.cbd3_six_bits (six_nth bs j) =
    b2i (nth false bs (6*j)) + b2i (nth false bs (6*j+1))
    + b2i (nth false bs (6*j+2)) - b2i (nth false bs (6*j+3))
    - b2i (nth false bs (6*j+4)) - b2i (nth false bs (6*j+5)).
proof.
rewrite /R1_CBD_IID_BitGroups.cbd3_six_bits /six_nth
  /hamming_weight /=.
by smt().
qed.

lemma flat_byte_size (xs : W8.t list) :
  size (flatten (map W8.w2bits xs)) = 8 * size xs.
proof.
have hall : forall g, g \in map W8.w2bits xs => size g = 8.
+ move=> g hg.
  move: hg; rewrite mapP => [[w [_ ->]]].
  by rewrite W8.size_w2bits'.
by rewrite (size_flatten_ctt 8 _ hall) size_map.
qed.

lemma sampler_coeff_group6 (xs : W8.t list) j :
  size xs = 192 => 0 <= j < 256 =>
  R1_Sampler_Core.cbd3_coeff (Array192.of_list witness xs) j =
  R1_CBD_IID_BitGroups.cbd3_six_bits
    (nth [] (R1_CBD_IID_BitGroups.group6
      (flatten (map W8.w2bits xs))) j).
proof.
move=> hsize hj.
have hflat : size (flatten (map W8.w2bits xs)) = 1536.
+ by rewrite flat_byte_size hsize.
rewrite (group6_nth_six _ j hflat hj) cbd3_six_nth.
rewrite /R1_Sampler_Core.cbd3_coeff.
rewrite (sampler_bit_at_list xs (6*j) hsize) 1:/#.
rewrite (sampler_bit_at_list xs (6*j+1) hsize) 1:/#.
rewrite (sampler_bit_at_list xs (6*j+2) hsize) 1:/#.
rewrite (sampler_bit_at_list xs (6*j+3) hsize) 1:/#.
rewrite (sampler_bit_at_list xs (6*j+4) hsize) 1:/#.
by rewrite (sampler_bit_at_list xs (6*j+5) hsize) 1:/#.
qed.

op sampler_coeff_list (xs : W8.t list) : int list =
  mkseq (fun j => R1_Sampler_Core.cbd3_coeff
    (Array192.of_list witness xs) j) 256.

lemma byte_list_sampler_coeffs (xs : W8.t list) :
  size xs = 192 =>
  R1_CBD_IID_BitGroups.byte_list_to_cbd_list xs = sampler_coeff_list xs.
proof.
move=> hsize.
rewrite /R1_CBD_IID_BitGroups.byte_list_to_cbd_list
  /R1_CBD_IID_BitGroups.group6 /sampler_coeff_list map_mkseq.
apply eq_in_mkseq => j hj /=.
have hcoeff := sampler_coeff_group6 xs j hsize hj.
rewrite /R1_CBD_IID_BitGroups.group6 nth_mkseq 1:/# in hcoeff.
by rewrite /(\o) /= -hcoeff.
qed.

lemma sampler_coeff_list_iid :
  dmap (dlist W8.dword 192) sampler_coeff_list =
  dlist (dcbd 3) 256.
proof.
rewrite -(R1_CBD_IID_BitGroups.byte_list_to_cbd_iid).
apply eq_dmap_in => xs hxs /=.
have hsize : size xs = 192.
+ by apply (supp_dlist_size W8.dword 192 xs); smt().
by rewrite (byte_list_sampler_coeffs xs hsize).
qed.

lemma dbytes192_signed_iid :
  dmap R1_Seeded_Correction.dbytes192
    (fun b => mkseq (fun j => R1_Sampler_Core.cbd3_coeff b j) 256) =
  dlist (dcbd 3) 256.
proof.
rewrite /R1_Seeded_Correction.dbytes192 dmap_comp.
exact sampler_coeff_list_iid.
qed.
