(* Candidate program-law bridge: FO correctness bad event under kg_total(d)
   versus the same fixed operators under the explicit d,coins draw. *)
require import AllCore Distr R1_Correction_Bad_Marginal
  R1_FO_Bad_Ideal_Gap R1_Ideal_N_Bad_Law.

module ActualDirect = {
  proc main() : bool = {
    var d, coins : R1_PKE_Codec_Semantics.bytes32;
    d <$ R1_FO_Codec_Adapter.d32;
    coins <$ R1_FO_Codec_Adapter.d32;
    return R1_Ideal_N_Bad_Law.bad_eta
      (R1_PKE_Codec_Semantics.noise_vector
        (R1_PKE_Codec_Semantics.kg_expand d).`2 0)
      (R1_PKE_Codec_Semantics.noise_vector
        (R1_PKE_Codec_Semantics.kg_expand d).`2 6)
      (R1_PKE_Codec_Semantics.noise_vector coins 0)
      (R1_PKE_Codec_Semantics.noise_vector coins 6)
      (R1_PKE_Codec_Semantics.noise_poly coins 12);
  }
}.

module FOOneDraw = {
  proc main() : bool = {
    var xc : (R1_PKE_Codec_Semantics.publickey *
      R1_PKE_Codec_Semantics.secretpke) *
      R1_PKE_Codec_Semantics.bytes32;
    xc <$ R1_FO_Codec_Adapter.kg_distribution `*` R1_FO_Codec_Adapter.d32;
    return R1_Correction_Bad_Marginal.bad_noise xc.`1.`1 xc.`1.`2 xc.`2;
  }
}.

module FOSeq = {
  proc main() : bool = {
    var k : R1_PKE_Codec_Semantics.publickey *
      R1_PKE_Codec_Semantics.secretpke;
    var coins : R1_PKE_Codec_Semantics.bytes32;
    k <$ R1_FO_Codec_Adapter.kg_distribution;
    coins <$ R1_FO_Codec_Adapter.d32;
    return R1_Correction_Bad_Marginal.bad_noise k.`1 k.`2 coins;
  }
}.

module ActualOneDraw = {
  proc main() : bool = {
    var dc : R1_PKE_Codec_Semantics.bytes32 *
      R1_PKE_Codec_Semantics.bytes32;
    dc <$ R1_FO_Codec_Adapter.d32 `*` R1_FO_Codec_Adapter.d32;
    return R1_Ideal_N_Bad_Law.bad_eta
      (R1_PKE_Codec_Semantics.noise_vector
        (R1_PKE_Codec_Semantics.kg_expand dc.`1).`2 0)
      (R1_PKE_Codec_Semantics.noise_vector
        (R1_PKE_Codec_Semantics.kg_expand dc.`1).`2 6)
      (R1_PKE_Codec_Semantics.noise_vector dc.`2 0)
      (R1_PKE_Codec_Semantics.noise_vector dc.`2 6)
      (R1_PKE_Codec_Semantics.noise_poly dc.`2 12);
  }
}.

equiv fo_orig_seq :
  R1_Correction_Bad_Marginal.BadAlone.main ~ FOSeq.main :
  true ==> ={res}.
proof.
proc.
by auto => />.
qed.

equiv fo_seq_one : FOSeq.main ~ FOOneDraw.main :
  true ==> ={res}.
proof.
proc.
rndsem*{1} 0.
rnd.
auto => />; rewrite dprod_dlet /dmap /(\o) /=; case => a b; auto => />.
qed.

equiv actual_seq_one : ActualDirect.main ~ ActualOneDraw.main :
  true ==> ={res}.
proof.
proc.
rndsem*{1} 0.
rnd.
auto => />; rewrite dprod_dlet /dmap /(\o) /=; auto => />.
qed.

lemma fo_one_prob &m :
  Pr[FOOneDraw.main() @ &m : res] =
  mu (R1_FO_Codec_Adapter.kg_distribution `*` R1_FO_Codec_Adapter.d32)
    (fun (xc : (R1_PKE_Codec_Semantics.publickey *
      R1_PKE_Codec_Semantics.secretpke) * R1_PKE_Codec_Semantics.bytes32) =>
      R1_Correction_Bad_Marginal.bad_noise xc.`1.`1 xc.`1.`2 xc.`2).
proof.
byphoare (_ : true ==> res) => //.
by proc; rnd; auto.
qed.

lemma actual_one_prob &m :
  Pr[ActualOneDraw.main() @ &m : res] =
  mu (R1_FO_Codec_Adapter.d32 `*` R1_FO_Codec_Adapter.d32)
    (fun (dc : R1_PKE_Codec_Semantics.bytes32 * R1_PKE_Codec_Semantics.bytes32) =>
      R1_Ideal_N_Bad_Law.bad_eta
      (R1_PKE_Codec_Semantics.noise_vector
        (R1_PKE_Codec_Semantics.kg_expand dc.`1).`2 0)
      (R1_PKE_Codec_Semantics.noise_vector
        (R1_PKE_Codec_Semantics.kg_expand dc.`1).`2 6)
      (R1_PKE_Codec_Semantics.noise_vector dc.`2 0)
      (R1_PKE_Codec_Semantics.noise_vector dc.`2 6)
      (R1_PKE_Codec_Semantics.noise_poly dc.`2 12)).
proof.
byphoare (_ : true ==> res) => //.
by proc; rnd; auto.
qed.

lemma one_draw_distribution_eq :
  mu (R1_FO_Codec_Adapter.kg_distribution `*` R1_FO_Codec_Adapter.d32)
    (fun (xc : (R1_PKE_Codec_Semantics.publickey *
      R1_PKE_Codec_Semantics.secretpke) * R1_PKE_Codec_Semantics.bytes32) =>
      R1_Correction_Bad_Marginal.bad_noise xc.`1.`1 xc.`1.`2 xc.`2) =
  mu (R1_FO_Codec_Adapter.d32 `*` R1_FO_Codec_Adapter.d32)
    (fun (dc : R1_PKE_Codec_Semantics.bytes32 * R1_PKE_Codec_Semantics.bytes32) =>
      R1_Ideal_N_Bad_Law.bad_eta
      (R1_PKE_Codec_Semantics.noise_vector
        (R1_PKE_Codec_Semantics.kg_expand dc.`1).`2 0)
      (R1_PKE_Codec_Semantics.noise_vector
        (R1_PKE_Codec_Semantics.kg_expand dc.`1).`2 6)
      (R1_PKE_Codec_Semantics.noise_vector dc.`2 0)
      (R1_PKE_Codec_Semantics.noise_vector dc.`2 6)
      (R1_PKE_Codec_Semantics.noise_poly dc.`2 12)).
proof.
rewrite /R1_FO_Codec_Adapter.kg_distribution dmap_dprodL dmapE /(\o) /=.
apply: mu_eq => -[d coins] /=.
by rewrite R1_FO_Bad_Ideal_Gap.fo_bad_honest_noise.
qed.

lemma fo_actual_direct_prob &m :
  Pr[R1_Correction_Bad_Marginal.BadAlone.main() @ &m : res] =
  Pr[ActualDirect.main() @ &m : res].
proof.
have hfo_orig : Pr[R1_Correction_Bad_Marginal.BadAlone.main() @ &m : res] =
  Pr[FOSeq.main() @ &m : res]
  by byequiv fo_orig_seq => //.
have hfo_one : Pr[FOSeq.main() @ &m : res] =
  Pr[FOOneDraw.main() @ &m : res]
  by byequiv fo_seq_one => //.
have hactual : Pr[ActualDirect.main() @ &m : res] =
  Pr[ActualOneDraw.main() @ &m : res]
  by byequiv actual_seq_one => //.
have hdraw := one_draw_distribution_eq.
have hfop := fo_one_prob &m.
have hactualp := actual_one_prob &m.
by smt().
qed.
