(* Finite maximizer for the exact 32-byte PKE message domain. The list is
   symbolic, not a practical enumeration or a resource-bounded adversary. *)
require import AllCore List Distr R1_Enum_Explicit
  R1_PKE_Codec_Semantics R1_FO_Codec_Adapter
  R1_Duman_Delta_Conditional R1_N25_Hybrid_Games.

type message = R1_PKE_Codec_Semantics.bytes32.

lemma finite_max_exists (f : message -> real) :
  exists x, forall y, f y <= f x.
proof.
have [x [_ hmax]] := List.maxr_seq f R1_Enum_Card.explicit32
  witness (R1_Enum_Card.explicit32_mem_all witness).
exists x => y.
apply hmax.
exact (R1_Enum_Card.explicit32_mem_all y).
qed.

op worst_message (f : message -> real) : message =
  choiceb (fun x => forall y, f y <= f x) witness.

lemma worst_message_spec (f : message -> real) :
  forall y, f y <= f (worst_message f).
proof.
rewrite /worst_message.
have h := finite_max_exists f.
exact (choicebP (fun x : message => forall y, f y <= f x) witness h).
qed.

op fail_prob (pk : R1_PKE_Codec_Semantics.publickey)
  (sk : R1_PKE_Codec_Semantics.secretpke) (m : message) : real =
  mu R1_FO_Codec_Adapter.d32
    (fun r => R1_PKE_Codec_Semantics.dec_total sk
      (R1_PKE_Codec_Semantics.enc_total r pk m) <> Some m).

op worst_pke_message (pk : R1_PKE_Codec_Semantics.publickey)
  (sk : R1_PKE_Codec_Semantics.secretpke) : message =
  worst_message (fail_prob pk sk).

lemma worst_pke_message_spec pk sk m :
  fail_prob pk sk m <= fail_prob pk sk (worst_pke_message pk sk).
proof.
exact (worst_message_spec (fail_prob pk sk) m).
qed.

module WorstMessageA = {
  proc find(pk : R1_PKE_Codec_Semantics.publickey,
            sk : R1_PKE_Codec_Semantics.secretpke) : message = {
    return worst_pke_message pk sk;
  }
}.

lemma worst_message_a_ll : islossless WorstMessageA.find.
proof. by proc; auto. qed.

lemma duman_finite_worst_game_bound &m (aKG aN12 aN13 : real) :
  Pr[R1_N25_Hybrid_Games.KGExperimentReal.main() @ &m : res] -
    Pr[R1_N25_Hybrid_Games.KGExperimentIdeal.main() @ &m : res] <= aKG =>
  Pr[R1_N25_Hybrid_Games.N12ExperimentReal.main() @ &m : res] -
    Pr[R1_N25_Hybrid_Games.N12ExperimentIdeal.main() @ &m : res] <= aN12 =>
  Pr[R1_N25_Hybrid_Games.N13ExperimentReal.main() @ &m : res] -
    Pr[R1_N25_Hybrid_Games.N13ExperimentIdeal.main() @ &m : res] <= aN13 =>
  Pr[R1_FO_Codec_Adapter.R1_FO.UU.TT.PKE.Correctness_Adv(
    R1_FO_Codec_Adapter.R1_FO.UU.TT.BasePKE,WorstMessageA).main()
    @ &m : res] <= (1%r / 2%r) ^ 300 + aKG + aN12 + aN13.
proof.
move=> hKG hN12 hN13.
exact (R1_Duman_Delta_Conditional.duman_delta1_three_gap
  WorstMessageA &m aKG aN12 aN13 worst_message_a_ll
  hKG hN12 hN13).
qed.
