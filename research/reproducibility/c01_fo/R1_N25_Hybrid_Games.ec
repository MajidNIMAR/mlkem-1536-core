(* Exact primitive-distinguishing games for the N25 bad-noise test.
   Advantage and machine-cost bounds remain external. *)
require import AllCore Distr R1_N25_PRG_Game R1_Ideal_N_Bad_Law
  R1_PKE_Codec_Semantics R1_Seeded_Correction.

type seed = R1_PKE_Codec_Semantics.bytes32.
type vec = R1_PKE_Algebra.vector.
type poly = R1_PKE_Algebra.poly.

module KGSeedReal = {
  proc main() : seed = {
    var d : seed;
    d <$ R1_FO_Codec_Adapter.d32;
    return (R1_PKE_Codec_Semantics.kg_expand d).`2;
  }
}.

module KGSeedIdeal = {
  proc main() : seed = {
    var u : seed;
    u <$ R1_FO_Codec_Adapter.d32;
    return u;
  }
}.

module DKG = {
  proc distinguish(sigma : seed) : bool = {
    var coins : seed;
    coins <$ R1_FO_Codec_Adapter.d32;
    return R1_Ideal_N_Bad_Law.bad_eta
      (R1_PKE_Codec_Semantics.noise_vector sigma 0)
      (R1_PKE_Codec_Semantics.noise_vector sigma 6)
      (R1_PKE_Codec_Semantics.noise_vector coins 0)
      (R1_PKE_Codec_Semantics.noise_vector coins 6)
      (R1_PKE_Codec_Semantics.noise_poly coins 12);
  }
}.

module KGExperimentReal = {
  proc main() : bool = {
    var sigma : seed;
    var b : bool;
    sigma <@ KGSeedReal.main();
    b <@ DKG.distinguish(sigma);
    return b;
  }
}.

module KGExperimentIdeal = {
  proc main() : bool = {
    var sigma : seed;
    var b : bool;
    sigma <@ KGSeedIdeal.main();
    b <@ DKG.distinguish(sigma);
    return b;
  }
}.

equiv fixed_kg_real :
  R1_N25_PRG_Game.Fixed25.main ~ KGExperimentReal.main :
  test{1} = R1_Ideal_N_Bad_Law.bad_eta ==> ={res}.
proof.
proc; inline *.
by auto => />.
qed.

module H1 = {
  proc main() : bool = {
    var sigma, coins : seed;
    sigma <$ R1_FO_Codec_Adapter.d32;
    coins <$ R1_FO_Codec_Adapter.d32;
    return R1_Ideal_N_Bad_Law.bad_eta
      (R1_PKE_Codec_Semantics.noise_vector sigma 0)
      (R1_PKE_Codec_Semantics.noise_vector sigma 6)
      (R1_PKE_Codec_Semantics.noise_vector coins 0)
      (R1_PKE_Codec_Semantics.noise_vector coins 6)
      (R1_PKE_Codec_Semantics.noise_poly coins 12);
  }
}.

equiv kg_ideal_h1 : KGExperimentIdeal.main ~ H1.main :
  true ==> ={res}.
proof.
proc; inline *.
by auto => />.
qed.

module N12Real = {
  proc main() : vec * vec = {
    var u : seed;
    u <$ R1_FO_Codec_Adapter.d32;
    return (R1_PKE_Codec_Semantics.noise_vector u 0,
      R1_PKE_Codec_Semantics.noise_vector u 6);
  }
}.

module N12Ideal = {
  proc main() : vec * vec = {
    var s, e : vec;
    s <$ R1_Seeded_Correction.dnoise_vector;
    e <$ R1_Seeded_Correction.dnoise_vector;
    return (s,e);
  }
}.

module DN12 = {
  proc distinguish(se : vec * vec) : bool = {
    var coins : seed;
    coins <$ R1_FO_Codec_Adapter.d32;
    return R1_Ideal_N_Bad_Law.bad_eta se.`1 se.`2
      (R1_PKE_Codec_Semantics.noise_vector coins 0)
      (R1_PKE_Codec_Semantics.noise_vector coins 6)
      (R1_PKE_Codec_Semantics.noise_poly coins 12);
  }
}.

module N12ExperimentReal = {
  proc main() : bool = {
    var se : vec * vec;
    var b : bool;
    se <@ N12Real.main();
    b <@ DN12.distinguish(se);
    return b;
  }
}.

module N12ExperimentIdeal = {
  proc main() : bool = {
    var se : vec * vec;
    var b : bool;
    se <@ N12Ideal.main();
    b <@ DN12.distinguish(se);
    return b;
  }
}.

equiv h1_n12_real : H1.main ~ N12ExperimentReal.main :
  true ==> ={res}.
proof.
proc; inline *.
by auto => />.
qed.

module H2 = {
  proc main() : bool = {
    var s, e : vec;
    var coins : seed;
    s <$ R1_Seeded_Correction.dnoise_vector;
    e <$ R1_Seeded_Correction.dnoise_vector;
    coins <$ R1_FO_Codec_Adapter.d32;
    return R1_Ideal_N_Bad_Law.bad_eta s e
      (R1_PKE_Codec_Semantics.noise_vector coins 0)
      (R1_PKE_Codec_Semantics.noise_vector coins 6)
      (R1_PKE_Codec_Semantics.noise_poly coins 12);
  }
}.

equiv n12_ideal_h2 : N12ExperimentIdeal.main ~ H2.main :
  true ==> ={res}.
proof.
proc; inline *.
by auto => />.
qed.

type triple13 = (vec * vec) * poly.

module N13Real = {
  proc main() : triple13 = {
    var coins : seed;
    coins <$ R1_FO_Codec_Adapter.d32;
    return ((R1_PKE_Codec_Semantics.noise_vector coins 0,
      R1_PKE_Codec_Semantics.noise_vector coins 6),
      R1_PKE_Codec_Semantics.noise_poly coins 12);
  }
}.

module N13Ideal = {
  proc main() : triple13 = {
    var r, e1 : vec;
    var e2 : poly;
    r <$ R1_Seeded_Correction.dnoise_vector;
    e1 <$ R1_Seeded_Correction.dnoise_vector;
    e2 <$ R1_Seeded_Correction.dnoise_poly;
    return ((r,e1),e2);
  }
}.

module DN13 = {
  proc prepare() : vec * vec = {
    var s, e : vec;
    s <$ R1_Seeded_Correction.dnoise_vector;
    e <$ R1_Seeded_Correction.dnoise_vector;
    return (s,e);
  }
  proc finish(se : vec * vec, re : triple13) : bool = {
    return R1_Ideal_N_Bad_Law.bad_eta se.`1 se.`2
      re.`1.`1 re.`1.`2 re.`2;
  }
}.

module N13ExperimentReal = {
  proc main() : bool = {
    var se : vec * vec;
    var re : triple13;
    var b : bool;
    se <@ DN13.prepare();
    re <@ N13Real.main();
    b <@ DN13.finish(se,re);
    return b;
  }
}.

module N13ExperimentIdeal = {
  proc main() : bool = {
    var se : vec * vec;
    var re : triple13;
    var b : bool;
    se <@ DN13.prepare();
    re <@ N13Ideal.main();
    b <@ DN13.finish(se,re);
    return b;
  }
}.

equiv h2_n13_real : H2.main ~ N13ExperimentReal.main :
  true ==> ={res}.
proof.
proc; inline *.
by auto => />.
qed.

equiv n13_ideal_bad_alone : N13ExperimentIdeal.main ~
    R1_Ideal_N_Bad_Law.BadAlone.main :
  true ==> ={res}.
proof.
proc; inline *.
by auto => />.
qed.

lemma hybrid_three_primitive_bound &m (aKG aN12 aN13 : real) :
  Pr[KGExperimentReal.main() @ &m : res] -
    Pr[KGExperimentIdeal.main() @ &m : res] <= aKG =>
  Pr[N12ExperimentReal.main() @ &m : res] -
    Pr[N12ExperimentIdeal.main() @ &m : res] <= aN12 =>
  Pr[N13ExperimentReal.main() @ &m : res] -
    Pr[N13ExperimentIdeal.main() @ &m : res] <= aN13 =>
  Pr[R1_N25_PRG_Game.Fixed25.main(R1_Ideal_N_Bad_Law.bad_eta)
    @ &m : res] -
  Pr[R1_Ideal_N_Bad_Law.BadAlone.main() @ &m : res] <=
    aKG + aN12 + aN13.
proof.
move=> hKG hN12 hN13.
have h0 : Pr[R1_N25_PRG_Game.Fixed25.main(R1_Ideal_N_Bad_Law.bad_eta)
      @ &m : res] = Pr[KGExperimentReal.main() @ &m : res]
  by byequiv fixed_kg_real => //.
have h1 : Pr[KGExperimentIdeal.main() @ &m : res] =
    Pr[H1.main() @ &m : res]
  by byequiv kg_ideal_h1.
have h2 : Pr[H1.main() @ &m : res] =
    Pr[N12ExperimentReal.main() @ &m : res]
  by byequiv h1_n12_real.
have h3 : Pr[N12ExperimentIdeal.main() @ &m : res] =
    Pr[H2.main() @ &m : res]
  by byequiv n12_ideal_h2.
have h4 : Pr[H2.main() @ &m : res] =
    Pr[N13ExperimentReal.main() @ &m : res]
  by byequiv h2_n13_real.
have h5 : Pr[N13ExperimentIdeal.main() @ &m : res] =
    Pr[R1_Ideal_N_Bad_Law.BadAlone.main() @ &m : res]
  by byequiv n13_ideal_bad_alone.
by smt().
qed.

lemma fo_three_primitive_bad_bound &m (aKG aN12 aN13 : real) :
  Pr[KGExperimentReal.main() @ &m : res] -
    Pr[KGExperimentIdeal.main() @ &m : res] <= aKG =>
  Pr[N12ExperimentReal.main() @ &m : res] -
    Pr[N12ExperimentIdeal.main() @ &m : res] <= aN12 =>
  Pr[N13ExperimentReal.main() @ &m : res] -
    Pr[N13ExperimentIdeal.main() @ &m : res] <= aN13 =>
  Pr[R1_Correction_Bad_Marginal.BadAlone.main() @ &m : res] <=
    Pr[R1_Ideal_N_Bad_Law.BadAlone.main() @ &m : res] +
    aKG + aN12 + aN13.
proof.
move=> hKG hN12 hN13.
have h := hybrid_three_primitive_bound &m aKG aN12 aN13
  hKG hN12 hN13.
have hfo := R1_FO_Actual_Law.fo_actual_direct_prob &m.
have hfixed := R1_N25_PRG_Game.fixed25_bad_prob &m.
by smt().
qed.
