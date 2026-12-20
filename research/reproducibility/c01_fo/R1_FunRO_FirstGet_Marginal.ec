(* Distributional marginal of the first evaluation of the ideal R1 G table.
   This is independent of the actual chosen input x. *)
require import AllCore Distr R1_PKE_Codec_Semantics
  R1_FO_Codec_Adapter R1_Eager_CCA_Direct.

abbrev d32 = R1_FO_Codec_Adapter.d32.
abbrev pair_d = d32 `*` d32.
abbrev table_d = R1E.MUniFinFun.dfun
  (fun (_ : R1_FO_Explicit.plaintext * R1_FO_Explicit.bytes32) => pair_d).

lemma pair_d_ll : is_lossless pair_d.
proof.
by apply dprod_ll_auto; apply R1_FO_Codec_Adapter.d32_ll.
qed.

lemma table_d_ll : is_lossless table_d.
proof.
apply R1E.MUniFinFun.dfun_ll => x.
by apply pair_d_ll.
qed.

lemma first_get_coins_marginal
  (x : R1_FO_Explicit.plaintext * R1_FO_Explicit.bytes32) :
  dmap table_d
    (fun (f : (R1_FO_Explicit.plaintext * R1_FO_Explicit.bytes32) ->
              (R1_PKE_Codec_Semantics.bytes32 * R1_PKE_Codec_Semantics.bytes32)) =>
       (f x).`2) = d32.
proof.
rewrite -(dmap_comp (fun f => f x)
  (fun (p : R1_PKE_Codec_Semantics.bytes32 * R1_PKE_Codec_Semantics.bytes32) => p.`2)
  table_d) /=.
rewrite (R1E.MUniFinFun.dfun_projE
  (fun (_ : R1_FO_Explicit.plaintext * R1_FO_Explicit.bytes32) => pair_d) x).
rewrite (is_losslessP _ table_d_ll) (is_losslessP _ pair_d_ll) /=.
rewrite dscalar1 (dprod_marginalR d32 d32 (fun x => x))
  (is_losslessP _ R1_FO_Codec_Adapter.d32_ll) /=.
by rewrite dscalar1 dmap_id.
qed.

(* The query may be sampled from any distribution independently of the
   freshly initialized table; its value need not be fixed in advance. *)
lemma independent_query_coins_marginal
  (dx : (R1_FO_Explicit.plaintext * R1_FO_Explicit.bytes32) distr) :
  dmap (dx `*` table_d)
    (fun (xf : (R1_FO_Explicit.plaintext * R1_FO_Explicit.bytes32) *
      ((R1_FO_Explicit.plaintext * R1_FO_Explicit.bytes32) ->
        (R1_PKE_Codec_Semantics.bytes32 * R1_PKE_Codec_Semantics.bytes32))) =>
      (xf.`1, (xf.`2 xf.`1).`2)) = dx `*` d32.
proof.
rewrite -(dmap_id (dx `*` d32)).
rewrite !dmap_dprodE /=.
apply: eq_dlet => // x.
rewrite -(dmap_comp
  (fun (f : (R1_FO_Explicit.plaintext * R1_FO_Explicit.bytes32) ->
    (R1_PKE_Codec_Semantics.bytes32 * R1_PKE_Codec_Semantics.bytes32)) =>
    (f x).`2)
  (fun y => (x,y)) table_d) /=.
by rewrite first_get_coins_marginal /(\o) /=.
qed.

(* Preserve the whole independent context, not only the query input. *)
lemma independent_context_coins_marginal ['c]
  (dc : 'c distr)
  (query : 'c -> (R1_FO_Explicit.plaintext * R1_FO_Explicit.bytes32)) :
  dmap (dc `*` table_d)
    (fun (cf : 'c *
      ((R1_FO_Explicit.plaintext * R1_FO_Explicit.bytes32) ->
        (R1_PKE_Codec_Semantics.bytes32 * R1_PKE_Codec_Semantics.bytes32))) =>
      (cf.`1, (cf.`2 (query cf.`1)).`2)) = dc `*` d32.
proof.
rewrite -(dmap_id (dc `*` d32)).
rewrite !dmap_dprodE /=.
apply: eq_dlet => // c.
rewrite -(dmap_comp
  (fun (f : (R1_FO_Explicit.plaintext * R1_FO_Explicit.bytes32) ->
    (R1_PKE_Codec_Semantics.bytes32 * R1_PKE_Codec_Semantics.bytes32)) =>
    (f (query c)).`2)
  (fun y => (c,y)) table_d) /=.
by rewrite first_get_coins_marginal /(\o) /=.
qed.
