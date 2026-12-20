require import AllCore Distr DList List DistrExtra
  R1_MGF_Eval12 R1_MGF_Outer12.

lemma dquad_interleave ['a] (d : 'a distr) :
  dmap ((d `*` d) `*` (d `*` d))
    (fun (v : ('a * 'a) * ('a * 'a)) =>
      ((v.`1.`1, v.`2.`1), (v.`1.`2, v.`2.`2))) =
  (d `*` d) `*` (d `*` d).
proof.
rewrite dmap_dprodE.
rewrite (dprod_cross d d d d
  (fun a b c e => ((a,c),(b,e)))).
have hr :
  (d `*` d) `*` (d `*` d) =
  dlet (d `*` d)
    (fun ac => dmap (d `*` d) (fun bd => (ac, bd)))
  by rewrite -{1}(@dmap_id ((d `*` d) `*` (d `*` d)))
    dmap_dprodE.
rewrite hr.
apply eq_dlet => // ac.
apply eq_dmap => bd.
case: ac => a c.
case: bd => b e.
by [].
qed.

lemma dquad_swap_first ['a] (d : 'a distr) :
  dmap ((d `*` d) `*` (d `*` d))
    (fun (v : ('a * 'a) * ('a * 'a)) =>
      ((v.`1.`2, v.`1.`1), v.`2)) =
  (d `*` d) `*` (d `*` d).
proof.
rewrite -(dmap_dprodL (d `*` d) (d `*` d)
  (fun (p : 'a * 'a) => (p.`2, p.`1))).
by rewrite -(dprodC d d).
qed.

lemma dquad_cross ['a] (d : 'a distr) :
  dmap ((d `*` d) `*` (d `*` d))
    (fun (v : ('a * 'a) * ('a * 'a)) =>
      ((v.`1.`2, v.`2.`1), (v.`1.`1, v.`2.`2))) =
  (d `*` d) `*` (d `*` d).
proof.
have hc :
  dmap ((d `*` d) `*` (d `*` d))
    (fun (v : ('a * 'a) * ('a * 'a)) =>
      ((v.`1.`2, v.`2.`1), (v.`1.`1, v.`2.`2))) =
  dmap ((d `*` d) `*` (d `*` d))
    (fun (v : ('a * 'a) * ('a * 'a)) =>
      ((v.`1.`1, v.`2.`1), (v.`1.`2, v.`2.`2))).
+ rewrite -{1}(dquad_swap_first d) dmap_comp /(\o) /=.
  apply eq_dmap => v.
  case: v => [[a b] [c e]].
  by [].
by rewrite hc dquad_interleave.
qed.

op dcoeff_quad : ((int list list * int list list) *
  (int list list * int list list)) distr =
  (R1_MGF_Outer12.dcoeff_vector `*`
   R1_MGF_Outer12.dcoeff_vector) `*`
  (R1_MGF_Outer12.dcoeff_vector `*`
   R1_MGF_Outer12.dcoeff_vector).

op signed_from_cross (j : int)
  (v : (int list list * int list list) *
       (int list list * int list list)) : int list list =
  R1_MGF_Eval12.paired_blocks j v.`1.`1 v.`1.`2 ++
  map (map (fun x => -x))
    (R1_MGF_Eval12.paired_blocks j v.`2.`1 v.`2.`2).

lemma dsigned12_raw (j : int) :
  R1_MGF_Outer12.dsigned12 j =
  dmap dcoeff_quad (signed_from_cross j).
proof.
rewrite /R1_MGF_Outer12.dsigned12
  /R1_MGF_Outer12.dsigned6 /dcoeff_quad.
rewrite dmap_dprod dmap_comp /(\o) /=.
by rewrite /signed_from_cross /R1_MGF_Eval12.paired_blocks.
qed.

lemma signed_blocks12_law (j : int) :
  dmap dcoeff_quad
    (fun (v : (int list list * int list list) *
              (int list list * int list list)) =>
      R1_MGF_Eval12.signed_blocks12 j
      v.`1.`1 v.`1.`2 v.`2.`1 v.`2.`2) =
  R1_MGF_Outer12.dsigned12 j.
proof.
rewrite dsigned12_raw.
rewrite /dcoeff_quad.
rewrite -{2}(dquad_cross R1_MGF_Outer12.dcoeff_vector)
  dmap_comp /(\o) /=.
apply eq_dmap => v.
case: v => [[s e] [r e1]].
by rewrite /R1_MGF_Eval12.signed_blocks12 /signed_from_cross.
qed.

lemma cbd_projection (j : int) :
  0 <= j < 256 =>
  dmap R1_MGF_Outer12.dcoeff_poly (fun xs => nth 0 xs j) = dcbd 3.
proof.
move=> hj.
apply eq_distr => x.
rewrite /R1_MGF_Outer12.dcoeff_poly dmap1E.
have hll : is_lossless (dcbd 3)
  by apply DistrExtra.ll_dcbd; smt().
exact (DistrExtra.mu_dlist_nth (dcbd 3) 256 j 0
  (pred1 x) hll hj).
qed.

lemma coeff_vector_shape (xs : int list list) :
  xs \in R1_MGF_Outer12.dcoeff_vector =>
  size xs = 6 /\
  (forall row, 0 <= row < 6 =>
    size (nth witness xs row) = 256).
proof.
rewrite /R1_MGF_Outer12.dcoeff_vector
  (DList.supp_dlist R1_MGF_Outer12.dcoeff_poly 6 xs) 1:/#.
move=> [hsize hall].
split=> // row hr.
have hin : nth witness xs row \in R1_MGF_Outer12.dcoeff_poly.
+ move: hall; rewrite allP => h.
  apply h.
  by apply mem_nth; smt().
rewrite /R1_MGF_Outer12.dcoeff_poly in hin.
by apply (DList.supp_dlist_size (dcbd 3) 256);
  [smt() | exact hin].
qed.

op dcoeff_five :
  (((int list list * int list list) *
    (int list list * int list list)) * int list) distr =
  dcoeff_quad `*` R1_MGF_Outer12.dcoeff_poly.

op blocks_from_quad (j : int)
  (q : (int list list * int list list) *
       (int list list * int list list)) : int list list =
  R1_MGF_Eval12.signed_blocks12 j
    q.`1.`1 q.`1.`2 q.`2.`1 q.`2.`2.

lemma blocks_from_quad_law (j : int) :
  dmap dcoeff_quad (blocks_from_quad j) =
  R1_MGF_Outer12.dsigned12 j.
proof.
exact (signed_blocks12_law j).
qed.

op eval_five (j : int)
  (v : ((int list list * int list list) *
        (int list list * int list list)) * int list) : int =
  sumz (flatten (blocks_from_quad j v.`1)) + nth 0 v.`2 j.

lemma eval_five_law (j : int) :
  0 <= j < 256 =>
  dmap dcoeff_five (eval_five j) =
  R1_MGF_Outer12.dcorrect12 j.
proof.
move=> hj.
rewrite /dcoeff_five /eval_five
  /R1_MGF_Outer12.dcorrect12.
rewrite (dmap_dprod_comp dcoeff_quad R1_MGF_Outer12.dcoeff_poly
  (fun q => flatten (blocks_from_quad j q))
  (fun x2 => nth 0 x2 j)
  (fun ps e2 => sumz ps + e2)).
rewrite -dmap_comp blocks_from_quad_law cbd_projection 1:hj.
by [].
qed.

op noise_five (j : int)
  (v : ((int list list * int list list) *
        (int list list * int list list)) * int list) : int =
  R1_MGF_Byte25.coeff_noise_j
    v.`1.`1.`1 v.`1.`1.`2 v.`1.`2.`1 v.`1.`2.`2 v.`2 j.

lemma noise_eval_in (j : int)
  (v : ((int list list * int list list) *
        (int list list * int list list)) * int list) :
  0 <= j < 256 => v \in dcoeff_five =>
  noise_five j v = eval_five j v.
proof.
move=> hj hv.
rewrite /dcoeff_five supp_dprod in hv.
move: hv => [hq _].
rewrite /dcoeff_quad supp_dprod in hq.
move: hq => [hp hp1].
rewrite supp_dprod in hp.
rewrite supp_dprod in hp1.
move: hp => [hs he].
move: hp1 => [hr he1].
have [hss hsi] := coeff_vector_shape v.`1.`1.`1 hs.
have [hes hei] := coeff_vector_shape v.`1.`1.`2 he.
have [hrs _] := coeff_vector_shape v.`1.`2.`1 hr.
have [he1s _] := coeff_vector_shape v.`1.`2.`2 he1.
rewrite /noise_five /eval_five /blocks_from_quad.
have hinner : forall row, 0 <= row < 6 =>
  size (nth witness v.`1.`1.`1 row) = 256 /\
  size (nth witness v.`1.`1.`2 row) = 256
  by move=> row hrow; split; [apply hsi | apply hei].
have heq := R1_MGF_Eval12.coeff_noise_as_eval12 j
  v.`1.`1.`1 v.`1.`1.`2 v.`1.`2.`1 v.`1.`2.`2 v.`2
  hj hss hes hrs he1s hinner.
rewrite /R1_MGF_Eval12.coeff_eval12_j in heq.
exact heq.
qed.

lemma noise_five_law (j : int) :
  0 <= j < 256 =>
  dmap dcoeff_five (noise_five j) =
  R1_MGF_Outer12.dcorrect12 j.
proof.
move=> hj.
rewrite -(eval_five_law j hj).
apply/eq_dmap_in => v hv.
exact (noise_eval_in j v hj hv).
qed.

lemma noise_five_abstract (j : int) :
  0 <= j < 256 =>
  dmap dcoeff_five (noise_five j) =
  R1_MGF_Abstract_3072.dcorrect_abstract.
proof.
move=> hj.
by rewrite (noise_five_law j hj)
  (R1_MGF_Outer12.correct12_abstract_law j hj).
qed.

