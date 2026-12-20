require import AllCore Distr DList List DistrExtra
  R1_Seeded_Correction R1_MGF_Byte25 R1_MGF_Outer12
  R1_Byte_Bad_Union R1_CBD_Bad_Transfer R1_Product5_Algebra.
from Jasmin require import JWord.
from JazzEC require import Array192 Array256.

type byte_block = W8.t Array192.t.
type byte_vector = byte_block list.
type byte_pair = byte_vector * byte_vector.
type byte_quad = byte_pair * byte_pair.
type byte_five_flat =
  byte_vector * byte_vector * byte_vector * byte_vector * byte_block.
type coeff_vector = int list list.
type coeff_pair = coeff_vector * coeff_vector.
type coeff_quad = coeff_pair * coeff_pair.

op dbyte_vector : byte_vector distr =
  dlist R1_Seeded_Correction.dbytes192 6.
op dbyte_pair : byte_pair distr = dbyte_vector `*` dbyte_vector.
op dbyte_quad : byte_quad distr = dbyte_pair `*` dbyte_pair.
op dbyte_five : (byte_quad * byte_block) distr =
  dbyte_quad `*` R1_Seeded_Correction.dbytes192.
op dbyte_five_seq : (byte_quad * byte_block) distr =
  dlet dbyte_vector (fun bs =>
  dlet dbyte_vector (fun be =>
  dlet dbyte_vector (fun br =>
  dlet dbyte_vector (fun be1 =>
  dmap R1_Seeded_Correction.dbytes192
    (fun be2 => (((bs, be), (br, be1)), be2)))))).
op dbyte_five_flat_seq : byte_five_flat distr =
  dlet dbyte_vector (fun bs =>
  dlet dbyte_vector (fun be =>
  dlet dbyte_vector (fun br =>
  dlet dbyte_vector (fun be1 =>
  dmap R1_Seeded_Correction.dbytes192
    (fun be2 => (bs, be, br, be1, be2)))))).
op nest_five (v : byte_five_flat) : byte_quad * byte_block =
  (((v.`1, v.`2), (v.`3, v.`4)), v.`5).

op dcoeff_pair : coeff_pair distr =
  R1_MGF_Outer12.dcoeff_vector `*` R1_MGF_Outer12.dcoeff_vector.
op dcoeff_quad : coeff_quad distr = dcoeff_pair `*` dcoeff_pair.
op dcoeff_five : (coeff_quad * int list) distr =
  dcoeff_quad `*` R1_MGF_Outer12.dcoeff_poly.

lemma byte_seq_product : dbyte_five_seq = dbyte_five.
proof.
rewrite /dbyte_five /dbyte_quad /dbyte_pair
  /dbyte_five_seq.
exact (R1_Product5_Algebra.seq_product5
  dbyte_vector dbyte_vector dbyte_vector dbyte_vector
  R1_Seeded_Correction.dbytes192).
qed.

lemma byte_flat_to_product :
  dmap dbyte_five_flat_seq nest_five = dbyte_five.
proof.
rewrite /dbyte_five_flat_seq /nest_five.
rewrite (R1_Product5_Algebra.flat_to_nested5
  dbyte_vector dbyte_vector dbyte_vector dbyte_vector
  R1_Seeded_Correction.dbytes192).
exact byte_seq_product.
qed.

op map_pair (p : byte_pair) : coeff_pair =
  (map R1_MGF_Byte25.byte_coeffs p.`1,
   map R1_MGF_Byte25.byte_coeffs p.`2).
op map_quad (q : byte_quad) : coeff_quad =
  (map_pair q.`1, map_pair q.`2).
op map_five (v : byte_quad * byte_block) : coeff_quad * int list =
  (map_quad v.`1, R1_MGF_Byte25.byte_coeffs v.`2).

lemma byte_pair_iid :
  dmap dbyte_pair map_pair = dcoeff_pair.
proof.
rewrite /dbyte_pair /dcoeff_pair /map_pair.
by rewrite -!R1_MGF_Byte25.byte_vector_iid dmap_dprod.
qed.

lemma byte_quad_iid :
  dmap dbyte_quad map_quad = dcoeff_quad.
proof.
rewrite /dbyte_quad /dcoeff_quad /map_quad.
by rewrite -!byte_pair_iid dmap_dprod.
qed.

lemma byte_five_iid :
  dmap dbyte_five map_five = dcoeff_five.
proof.
rewrite /dbyte_five /dcoeff_five /map_five.
by rewrite -byte_quad_iid -R1_MGF_Byte25.byte_coeffs_iid
  dmap_dprod.
qed.

op byte_noise_five (v : byte_quad * byte_block) (j : int) : int =
  R1_MGF_Byte25.byte_noise_j
    v.`1.`1.`1 v.`1.`1.`2 v.`1.`2.`1 v.`1.`2.`2 v.`2 j.
op coeff_noise_five (v : coeff_quad * int list) (j : int) : int =
  R1_MGF_Byte25.coeff_noise_j
    v.`1.`1.`1 v.`1.`1.`2 v.`1.`2.`1 v.`1.`2.`2 v.`2 j.

lemma byte_noise_five_map (v : byte_quad * byte_block) (j : int) :
  v \in dbyte_five =>
  byte_noise_five v j = coeff_noise_five (map_five v) j.
proof.
move=> hv.
rewrite /dbyte_five supp_dprod in hv.
move: hv => [hq _].
rewrite /dbyte_quad supp_dprod in hq.
move: hq => [hp hp1].
rewrite /dbyte_pair supp_dprod in hp.
rewrite /dbyte_pair supp_dprod in hp1.
move: hp => [hbs hbe].
move: hp1 => [hbr hbe1].
have hsbs : size v.`1.`1.`1 = 6
  by apply (DList.supp_dlist_size R1_Seeded_Correction.dbytes192 6);
    [smt() | exact hbs].
have hsbe : size v.`1.`1.`2 = 6
  by apply (DList.supp_dlist_size R1_Seeded_Correction.dbytes192 6);
    [smt() | exact hbe].
have hsbr : size v.`1.`2.`1 = 6
  by apply (DList.supp_dlist_size R1_Seeded_Correction.dbytes192 6);
    [smt() | exact hbr].
have hsbe1 : size v.`1.`2.`2 = 6
  by apply (DList.supp_dlist_size R1_Seeded_Correction.dbytes192 6);
    [smt() | exact hbe1].
rewrite /byte_noise_five /coeff_noise_five /map_five
  /map_quad /map_pair /=.
exact (R1_MGF_Byte25.byte_noise_coeff_map
  v.`1.`1.`1 v.`1.`1.`2 v.`1.`2.`1 v.`1.`2.`2 v.`2 j
  hsbs hsbe hsbr hsbe1).
qed.

lemma byte_noise_five_distribution (j : int) :
  dmap dbyte_five (fun v => byte_noise_five v j) =
  dmap dcoeff_five (fun v => coeff_noise_five v j).
proof.
rewrite -byte_five_iid dmap_comp /(\o).
apply/eq_dmap_in => v hv.
exact (byte_noise_five_map v j hv).
qed.

op byte_array_five (v : byte_quad * byte_block) : int Array256.t =
  Array256.init (fun j => byte_noise_five v j).

lemma byte_array_five_eq (v : byte_quad * byte_block) :
  byte_array_five v =
  R1_CBD_Bad_Transfer.signed_noise_coeff_array
    (fun row => nth witness v.`1.`1.`1 row)
    (fun row => nth witness v.`1.`1.`2 row)
    (fun row => nth witness v.`1.`2.`1 row)
    (fun row => nth witness v.`1.`2.`2 row) v.`2.
proof.
apply Array256.tP => j hj.
by rewrite /byte_array_five /byte_noise_five
  /R1_CBD_Bad_Transfer.signed_noise_coeff_array
  /R1_MGF_Byte25.byte_noise_j /R1_MGF_Byte25.byte_vector_at
  !Array256.initiE //.
qed.

module ByteOne = {
  proc main() : int Array256.t = {
    var v : byte_five_flat;
    v <$ dbyte_five_flat_seq;
    return byte_array_five (nest_five v);
  }
}.

equiv signed_seq_one :
  R1_Byte_Bad_Union.ByteSignedArray.main ~ ByteOne.main :
  true ==> ={res}.
proof.
proc.
rndsem*{1} 0.
rnd.
auto => />.
qed.

lemma byte_one_prob &m (P : int Array256.t -> bool) :
  Pr[ByteOne.main() @ &m : P res] =
  mu dbyte_five_flat_seq (fun v => P (byte_array_five (nest_five v))).
proof.
byphoare (_ : true ==> P res) => //=.
by proc; rnd; auto.
qed.

lemma byte_index_distribution (j : int) :
  0 <= j < 256 =>
  dmap dbyte_five_flat_seq
    (fun v => (byte_array_five (nest_five v)).[j]) =
  dmap dcoeff_five (fun v => coeff_noise_five v j).
proof.
move=> hj.
have hcomp :
  dmap dbyte_five_flat_seq
    (fun v => (byte_array_five (nest_five v)).[j]) =
  dmap (dmap dbyte_five_flat_seq nest_five)
    (fun v => (byte_array_five v).[j])
  by rewrite dmap_comp /(\o) /=.
rewrite hcomp byte_flat_to_product.
have hindex :
  dmap dbyte_five (fun v => (byte_array_five v).[j]) =
  dmap dbyte_five (fun v => byte_noise_five v j).
+ apply/eq_dmap_in => v _.
  by rewrite /byte_array_five /= Array256.initiE //.
by rewrite hindex byte_noise_five_distribution.
qed.

lemma signed_coefficient_prob &m (j x : int) :
  0 <= j < 256 =>
  Pr[R1_Byte_Bad_Union.ByteSignedArray.main() @ &m : res.[j] = x] =
  mu1 (dmap dcoeff_five (fun v => coeff_noise_five v j)) x.
proof.
move=> hj.
have hpr :
  Pr[R1_Byte_Bad_Union.ByteSignedArray.main() @ &m : res.[j] = x] =
  Pr[ByteOne.main() @ &m : res.[j] = x]
  by byequiv signed_seq_one.
rewrite hpr (byte_one_prob &m (fun (a : int Array256.t) => a.[j] = x)).
have hmu := dmap1E dbyte_five_flat_seq
  (fun v => (byte_array_five (nest_five v)).[j]) x.
rewrite /pred1 /(\o) /= in hmu.
rewrite -hmu.
by rewrite (byte_index_distribution j hj).
qed.
