require import AllCore Distr.

lemma dlet_dprodE ['a 'b 'c]
  (da : 'a distr) (db : 'b distr) (F : 'a * 'b -> 'c distr) :
  dlet (da `*` db) F =
  dlet da (fun a => dlet db (fun b => F (a, b))).
proof.
rewrite dprod_dlet dlet_dlet.
apply eq_dlet => // a.
rewrite dlet_dlet.
apply eq_dlet => // b.
by rewrite dlet_unit.
qed.

lemma seq_product5 ['a 'b 'c 'd 'e]
  (da : 'a distr) (db : 'b distr) (dc : 'c distr)
  (dd : 'd distr) (de : 'e distr) :
  dlet da (fun a =>
  dlet db (fun b =>
  dlet dc (fun c =>
  dlet dd (fun d =>
  dmap de (fun e => (((a,b),(c,d)),e)))))) =
  ((da `*` db) `*` (dc `*` dd)) `*` de.
proof.
rewrite /dmap (dprod_dlet ((da `*` db) `*` (dc `*` dd)) de).
rewrite !dlet_dprodE /=.
apply eq_dlet => // a.
apply eq_dlet => // b.
rewrite dlet_dprodE.
apply eq_dlet => // c.
apply eq_dlet => // d.
apply eq_dlet => // e.
qed.

lemma flat_to_nested5 ['a 'b 'c 'd 'e]
  (da : 'a distr) (db : 'b distr) (dc : 'c distr)
  (dd : 'd distr) (de : 'e distr) :
  dmap
    (dlet da (fun a =>
    dlet db (fun b =>
    dlet dc (fun c =>
    dlet dd (fun d =>
    dmap de (fun e => (a,b,c,d,e)))))))
    (fun v : 'a * 'b * 'c * 'd * 'e =>
      (((v.`1,v.`2),(v.`3,v.`4)),v.`5)) =
  dlet da (fun a =>
  dlet db (fun b =>
  dlet dc (fun c =>
  dlet dd (fun d =>
  dmap de (fun e => (((a,b),(c,d)),e)))))).
proof.
rewrite dmap_dlet.
apply eq_dlet => // a.
rewrite dmap_dlet.
apply eq_dlet => // b.
rewrite dmap_dlet.
apply eq_dlet => // c.
rewrite dmap_dlet.
apply eq_dlet => // d.
by rewrite dmap_comp /(\o) /=.
qed.
