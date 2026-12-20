(* Exact finite-message expectation for the R1 PKE correctness game.
   This is a semantic equality plus conditional primitive-game bound. *)
require import AllCore Distr RealSeries R1_Duman_Finite_Selector
  R1_Correction_Bad_Marginal R1_FO_Codec_Adapter
  R1_PKE_Codec_Semantics R1_N25_Hybrid_Games.

type keypair = R1_PKE_Codec_Semantics.publickey *
  R1_PKE_Codec_Semantics.secretpke.
type coins = R1_PKE_Codec_Semantics.bytes32.

op failure (kr : keypair * coins) : bool =
  R1_PKE_Codec_Semantics.dec_total kr.`1.`2
    (R1_PKE_Codec_Semantics.enc_total kr.`2 kr.`1.`1
      (R1_Duman_Finite_Selector.worst_pke_message kr.`1.`1 kr.`1.`2)) <>
  Some (R1_Duman_Finite_Selector.worst_pke_message kr.`1.`1 kr.`1.`2).

op delta1_max : real =
  E R1_FO_Codec_Adapter.kg_distribution
    (fun (k : keypair) =>
      R1_Duman_Finite_Selector.fail_prob k.`1 k.`2
        (R1_Duman_Finite_Selector.worst_pke_message k.`1 k.`2)).

module WorstSeq = {
  proc main() : bool = {
    var k : keypair;
    var r : coins;
    k <$ R1_FO_Codec_Adapter.kg_distribution;
    r <$ R1_FO_Codec_Adapter.d32;
    return failure (k,r);
  }
}.

module WorstOne = {
  proc main() : bool = {
    var kr : keypair * coins;
    kr <$ R1_FO_Codec_Adapter.kg_distribution `*` R1_FO_Codec_Adapter.d32;
    return failure kr;
  }
}.

equiv badwith_worst_seq :
  R1_Correction_Bad_Marginal.BadWithA(
    R1_Duman_Finite_Selector.WorstMessageA).main ~ WorstSeq.main :
  true ==> res{1}.`1 = res{2}.
proof.
proc.
inline{1} R1_Duman_Finite_Selector.WorstMessageA.find.
by auto => />.
qed.

equiv worst_seq_one : WorstSeq.main ~ WorstOne.main :
  true ==> ={res}.
proof.
proc.
rndsem*{1} 0.
rnd.
auto => />; rewrite dprod_dlet /dmap /(\o) /=; case => a b; auto => />.
qed.

lemma worst_one_prob &m :
  Pr[WorstOne.main() @ &m : res] =
  mu (R1_FO_Codec_Adapter.kg_distribution `*` R1_FO_Codec_Adapter.d32)
    failure.
proof.
byphoare (_ : true ==> res) => //.
by proc; rnd; auto.
qed.

lemma product_expected_failure :
  mu (R1_FO_Codec_Adapter.kg_distribution `*` R1_FO_Codec_Adapter.d32)
    failure = delta1_max.
proof.
rewrite /delta1_max /R1_Duman_Finite_Selector.fail_prob.
rewrite dprod_dlet dletE /E.
apply: eq_sum => k /=.
have -> : dlet R1_FO_Codec_Adapter.d32
    (fun r => dunit (k,r)) =
  dmap R1_FO_Codec_Adapter.d32 (fun r => (k,r)).
+ by rewrite /dmap /(\o).
rewrite (dmapE R1_FO_Codec_Adapter.d32 (fun r => (k,r)) failure).
rewrite /failure /(\o) /=.
by rewrite RField.mulrC.
qed.

lemma correctness_expected_max &m :
  Pr[R1_FO_Codec_Adapter.R1_FO.UU.TT.PKE.Correctness_Adv(
    R1_FO_Codec_Adapter.R1_FO.UU.TT.BasePKE,
    R1_Duman_Finite_Selector.WorstMessageA).main() @ &m : res] =
    delta1_max.
proof.
have hfo := R1_Correction_Bad_Marginal.fo_corr_same
  R1_Duman_Finite_Selector.WorstMessageA &m.
have hseq :
  Pr[R1_Correction_Bad_Marginal.BadWithA(
    R1_Duman_Finite_Selector.WorstMessageA).main() @ &m : res.`1] =
  Pr[WorstSeq.main() @ &m : res]
  by byequiv badwith_worst_seq => //.
have hone : Pr[WorstSeq.main() @ &m : res] =
  Pr[WorstOne.main() @ &m : res]
  by byequiv worst_seq_one => //.
have hprob := worst_one_prob &m.
have hexp := product_expected_failure.
by smt().
qed.

lemma delta1_expected_three_gap &m (aKG aN12 aN13 : real) :
  Pr[R1_N25_Hybrid_Games.KGExperimentReal.main() @ &m : res] -
    Pr[R1_N25_Hybrid_Games.KGExperimentIdeal.main() @ &m : res] <= aKG =>
  Pr[R1_N25_Hybrid_Games.N12ExperimentReal.main() @ &m : res] -
    Pr[R1_N25_Hybrid_Games.N12ExperimentIdeal.main() @ &m : res] <= aN12 =>
  Pr[R1_N25_Hybrid_Games.N13ExperimentReal.main() @ &m : res] -
    Pr[R1_N25_Hybrid_Games.N13ExperimentIdeal.main() @ &m : res] <= aN13 =>
  delta1_max <= (1%r / 2%r) ^ 300 + aKG + aN12 + aN13.
proof.
move=> hKG hN12 hN13.
have h := R1_Duman_Finite_Selector.duman_finite_worst_game_bound
  &m aKG aN12 aN13 hKG hN12 hN13.
rewrite (correctness_expected_max &m) in h.
exact h.
qed.
