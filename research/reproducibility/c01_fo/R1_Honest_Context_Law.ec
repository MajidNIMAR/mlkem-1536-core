require import AllCore Distr R1_Correction_Bad_Marginal
  R1_FunRO_FirstGet_Marginal R1_FO_Codec_Adapter
  R1_KEM_Control.

type context =
  (R1_PKE_Codec_Semantics.publickey * R1_PKE_Codec_Semantics.secretpke) *
  (R1_PKE_Codec_Semantics.bytes32 * R1_PKE_Codec_Semantics.bytes32).
type table_fun =
  (R1_FO_Explicit.plaintext * R1_FO_Explicit.bytes32) ->
  (R1_PKE_Codec_Semantics.bytes32 * R1_PKE_Codec_Semantics.bytes32).
type key_pair = R1_PKE_Codec_Semantics.publickey *
  R1_PKE_Codec_Semantics.secretpke.

abbrev context_d = R1_FO_Codec_Adapter.kg_distribution `*`
  (R1_FO_Codec_Adapter.d32 `*` R1_FO_Codec_Adapter.d32).

op query (c : context) : R1_FO_Explicit.plaintext * R1_FO_Explicit.bytes32 =
  (c.`2.`2,R1_KEM_Control.hash_publickey c.`1.`1).

op bad_context (cr : context * R1_PKE_Codec_Semantics.bytes32) : bool =
  R1_Correction_Bad_Marginal.bad_noise cr.`1.`1.`1 cr.`1.`1.`2 cr.`2.

lemma context_bad_law :
  mu (context_d `*` table_d)
    (fun (cf : context * table_fun) =>
      bad_context (cf.`1,(cf.`2 (query cf.`1)).`2)) =
  mu (R1_FO_Codec_Adapter.kg_distribution `*` R1_FO_Codec_Adapter.d32)
    (fun (kr : key_pair * R1_PKE_Codec_Semantics.bytes32) =>
      R1_Correction_Bad_Marginal.bad_noise
      kr.`1.`1 kr.`1.`2 kr.`2).
proof.
rewrite -(dmapE (context_d `*` table_d)
  (fun (cf : context * table_fun) =>
    (cf.`1,(cf.`2 (query cf.`1)).`2)) bad_context)
  /(\o) /=.
rewrite (independent_context_coins_marginal context_d query).
rewrite -(dmapE (context_d `*` R1_FO_Codec_Adapter.d32)
  (fun (cr : context * R1_PKE_Codec_Semantics.bytes32) =>
    (idfun cr.`1.`1,cr.`2))
  (fun (kr : key_pair * R1_PKE_Codec_Semantics.bytes32) =>
    R1_Correction_Bad_Marginal.bad_noise
    kr.`1.`1 kr.`1.`2 kr.`2)) /(\o) /=.
rewrite -(dmap_dprodL context_d R1_FO_Codec_Adapter.d32
  (fun (c : context) => idfun c.`1)).
rewrite (dprod_marginalL R1_FO_Codec_Adapter.kg_distribution
  (R1_FO_Codec_Adapter.d32 `*` R1_FO_Codec_Adapter.d32) idfun)
  (is_losslessP _ pair_d_ll) /=.
by rewrite dscalar1 dmap_id.
qed.
