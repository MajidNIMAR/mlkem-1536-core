require import AllCore Distr R1_Honest_Bad_Conditional
  R1_Correction_Bad_Marginal R1_FunRO_FirstGet_Marginal
  R1_FO_Codec_Adapter R1_FO_KEM_Operations
  R1_Eager_CCA_Direct R1_KEM_Control
  R1_Honest_Context_Law R1_FO_Actual_Law.

module HonestSeq = {
  proc main() : bool = {
    var f : (R1_FO_Explicit.plaintext * R1_FO_Explicit.bytes32) ->
      (R1_PKE_Codec_Semantics.bytes32 * R1_PKE_Codec_Semantics.bytes32);
    var k : R1_PKE_Codec_Semantics.publickey *
      R1_PKE_Codec_Semantics.secretpke;
    var z, m : R1_PKE_Codec_Semantics.bytes32;
    f <$ R1_FunRO_FirstGet_Marginal.table_d;
    k <$ R1_FO_Codec_Adapter.kg_distribution;
    z <$ R1_FO_Codec_Adapter.d32;
    m <$ R1_FO_Codec_Adapter.d32;
    return bad_noise k.`1 k.`2
      (f (m,R1_KEM_Control.hash_publickey k.`1)).`2;
  }
}.

lemma honest_seq_prob &mem :
  Pr[HonestBad.main() @ &mem : res.`2] =
  Pr[HonestSeq.main() @ &mem : res].
proof.
byequiv => //.
proc.
inline{1} R1OracleKEM(R1E.FunRO).kg R1E.FunRO.get R1E.FunRO.init.
by auto => />; smt().
qed.

type table_fun =
  (R1_FO_Explicit.plaintext * R1_FO_Explicit.bytes32) ->
  (R1_PKE_Codec_Semantics.bytes32 * R1_PKE_Codec_Semantics.bytes32).
type key_pair = R1_PKE_Codec_Semantics.publickey *
  R1_PKE_Codec_Semantics.secretpke.

op honest_one_d : (table_fun * key_pair * R1_PKE_Codec_Semantics.bytes32) distr =
  dlet R1_FunRO_FirstGet_Marginal.table_d (fun (f : table_fun) =>
    dlet R1_FO_Codec_Adapter.kg_distribution (fun (k : key_pair) =>
      dlet R1_FO_Codec_Adapter.d32
        (fun (_ : R1_PKE_Codec_Semantics.bytes32) =>
          dmap R1_FO_Codec_Adapter.d32
            (fun (m : R1_PKE_Codec_Semantics.bytes32) => (f,k,m))))).

module HonestOneDraw = {
  proc main() : bool = {
    var x : table_fun * key_pair * R1_PKE_Codec_Semantics.bytes32;
    x <$ honest_one_d;
    return bad_noise x.`2.`1 x.`2.`2
      (x.`1 (x.`3,R1_KEM_Control.hash_publickey x.`2.`1)).`2;
  }
}.

equiv honest_seq_one : HonestSeq.main ~ HonestOneDraw.main :
  true ==> ={res}.
proof.
proc.
rndsem*{1} 0.
rnd.
auto => />.
qed.

lemma honest_one_distribution :
  honest_one_d =
  dmap (R1_FunRO_FirstGet_Marginal.table_d `*`
    R1_Honest_Context_Law.context_d)
    (fun (fc : table_fun * R1_Honest_Context_Law.context) =>
      (fc.`1,fc.`2.`1,fc.`2.`2.`2)).
proof.
rewrite /honest_one_d.
rewrite dmap_dprodE.
apply: eq_dlet => // f.
rewrite dmap_dprodE.
apply: eq_dlet => // k.
rewrite dmap_dprodE.
by [].
qed.

lemma honest_one_prob &mem :
  Pr[HonestOneDraw.main() @ &mem : res] =
  mu honest_one_d
    (fun (x : table_fun * key_pair * R1_PKE_Codec_Semantics.bytes32) =>
      bad_noise x.`2.`1 x.`2.`2
        (x.`1 (x.`3,R1_KEM_Control.hash_publickey x.`2.`1)).`2).
proof.
byphoare (_ : true ==> res) => //.
by proc; rnd; auto.
qed.

lemma honest_one_to_bad &mem :
  Pr[HonestOneDraw.main() @ &mem : res] =
  mu (R1_FO_Codec_Adapter.kg_distribution `*` R1_FO_Codec_Adapter.d32)
    (fun (kr : key_pair * R1_PKE_Codec_Semantics.bytes32) =>
      bad_noise kr.`1.`1 kr.`1.`2 kr.`2).
proof.
rewrite (honest_one_prob &mem) honest_one_distribution dmapE /(\o) /=.
rewrite dprodC dmapE /(\o) /=.
exact R1_Honest_Context_Law.context_bad_law.
qed.

lemma honest_bad_marginal &mem :
  Pr[HonestBad.main() @ &mem : res.`2] =
  Pr[R1_Correction_Bad_Marginal.BadAlone.main() @ &mem : res].
proof.
have hseq := honest_seq_prob &mem.
have hseqone :
  Pr[HonestSeq.main() @ &mem : res] =
  Pr[HonestOneDraw.main() @ &mem : res]
  by byequiv honest_seq_one => //.
have hfoorig :
  Pr[R1_Correction_Bad_Marginal.BadAlone.main() @ &mem : res] =
  Pr[R1_FO_Actual_Law.FOSeq.main() @ &mem : res]
  by byequiv R1_FO_Actual_Law.fo_orig_seq => //.
have hfoseq :
  Pr[R1_FO_Actual_Law.FOSeq.main() @ &mem : res] =
  Pr[R1_FO_Actual_Law.FOOneDraw.main() @ &mem : res]
  by byequiv R1_FO_Actual_Law.fo_seq_one => //.
have hfoone := R1_FO_Actual_Law.fo_one_prob &mem.
have honeto := honest_one_to_bad &mem.
by smt().
qed.
