(* Honest KEM correction term.  The fresh-table marginal is kept explicit
   until proved for the exact first R1E.FunRO.get after init. *)
require import AllCore List R1_PKE_Codec_Semantics R1_KEM_Control
  R1_FO_Explicit R1_FO_Codec_Adapter R1_FO_KEM_Operations
  R1_FO_Prephase_Envelope R1_Eager_CCA_Direct R1_Source_PreHit_Game
  R1_Correction_Marginal R1_Correction_Bad_Marginal.

module HonestBad = {
  proc main() : bool * bool = {
    var pk : R1_PKE_Codec_Semantics.publickey;
    var m : R1_PKE_Codec_Semantics.bytes32;
    var k, coins : R1_PKE_Codec_Semantics.bytes32;
    var c : R1_PKE_Codec_Semantics.ciphertext;
    R1E.FunRO.init();
    PreQueryLog.qs <- [];
    (pk,PreQueryLog.sk) <@ R1OracleKEM(R1E.FunRO).kg();
    m <$ R1_FO_Explicit.d32;
    (k,coins) <@ R1E.FunRO.get(m,R1_KEM_Control.hash_publickey pk);
    c <- enc_total coins pk m;
    return (decrypt_total PreQueryLog.sk.`1.`2 c <> m,
      bad_noise pk PreQueryLog.sk.`1.`2 coins);
  }
}.

lemma honest_bad_same_failure &m :
  Pr[R1HonestCorr.main() @ &m : res] =
  Pr[HonestBad.main() @ &m : res.`1].
proof.
byequiv => //.
proc.
inline *.
by auto => />; smt().
qed.

lemma honest_bad_pointwise :
  (forall (pk : R1_PKE_Codec_Semantics.publickey)
          (sk : R1_PKE_Codec_Semantics.secretpke)
          (m r : R1_PKE_Codec_Semantics.bytes32),
    dec_total sk (enc_total r pk m) <> Some m =>
      bad_noise pk sk r) =>
  hoare[HonestBad.main : true ==> res.`1 => res.`2].
proof.
move=> hbad.
have hbad' : forall (pk : R1_PKE_Codec_Semantics.publickey)
                    (sk : R1_PKE_Codec_Semantics.secretpke)
                    (m r : R1_PKE_Codec_Semantics.bytes32),
  decrypt_total sk (enc_total r pk m) <> m => bad_noise pk sk r.
+ move=> pk sk m r hfail.
  apply (hbad pk sk m r).
  by rewrite /dec_total.
proc.
inline R1OracleKEM(R1E.FunRO).kg R1E.FunRO.get R1E.FunRO.init.
wp.
rnd.
wp.
rnd.
rnd.
wp.
rnd.
skip => />.
move=> f _ pk0sk _ z0 _ m0 _.
exact (hbad' pk0sk.`1 pk0sk.`2 m0
  (f (m0,R1_KEM_Control.hash_publickey pk0sk.`1)).`2).
qed.

lemma honest_bad_failure_le_bad &m :
  (forall (pk : R1_PKE_Codec_Semantics.publickey)
          (sk : R1_PKE_Codec_Semantics.secretpke)
          (m r : R1_PKE_Codec_Semantics.bytes32),
    dec_total sk (enc_total r pk m) <> Some m =>
      bad_noise pk sk r) =>
  Pr[R1HonestCorr.main() @ &m : res] <=
  Pr[HonestBad.main() @ &m : res.`2].
proof.
move=> hbad.
rewrite (honest_bad_same_failure &m).
have hpoint := honest_bad_pointwise hbad.
have hzero : Pr[HonestBad.main() @ &m : res.`1 /\ !res.`2] = 0%r.
+ byphoare (_ : true ==> res.`1 /\ !res.`2) => //.
  hoare.
  conseq hpoint => /#.
have hsplit :
  Pr[HonestBad.main() @ &m : res.`1] =
  Pr[HonestBad.main() @ &m : res.`1 /\ res.`2] +
  Pr[HonestBad.main() @ &m : res.`1 /\ !res.`2].
+ by rewrite Pr[mu_split res.`2] => /#.
have hsub :
  Pr[HonestBad.main() @ &m : res.`1 /\ res.`2] <=
  Pr[HonestBad.main() @ &m : res.`2].
+ by rewrite Pr[mu_sub] => /#.
by smt().
qed.

lemma honest_bad_conditional_le_base &m :
  (forall (pk : R1_PKE_Codec_Semantics.publickey)
          (sk : R1_PKE_Codec_Semantics.secretpke)
          (m r : R1_PKE_Codec_Semantics.bytes32),
    dec_total sk (enc_total r pk m) <> Some m =>
      bad_noise pk sk r) =>
  Pr[HonestBad.main() @ &m : res.`2] =
    Pr[BadAlone.main() @ &m : res] =>
  Pr[R1HonestCorr.main() @ &m : res] <=
    Pr[BadAlone.main() @ &m : res].
proof.
move=> hbad htable.
have h1 := honest_bad_failure_le_bad &m hbad.
by smt().
qed.

lemma honest_bad_exact_failure_le_bad &m :
  Pr[R1HonestCorr.main() @ &m : res] <=
  Pr[HonestBad.main() @ &m : res.`2].
proof.
apply (honest_bad_failure_le_bad &m).
by move=> pk sk m r; apply R1_Correction_Bad_Marginal.exact_bad_pointwise.
qed.

lemma honest_bad_exact_conditional_le_base &m :
  Pr[HonestBad.main() @ &m : res.`2] =
    Pr[BadAlone.main() @ &m : res] =>
  Pr[R1HonestCorr.main() @ &m : res] <=
    Pr[BadAlone.main() @ &m : res].
proof.
move=> htable.
have h := honest_bad_exact_failure_le_bad &m.
by smt().
qed.
