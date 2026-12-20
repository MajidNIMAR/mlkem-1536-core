(* Candidate: message-independent bad-noise envelope for FO correctness. *)
require import AllCore Distr.
require import R1_PKE_Codec_Semantics R1_FO_Codec_Adapter
  R1_Arbitrary_Noise_Bound.

op bad_noise (pk : publickey) (sk : secretpke) (r : bytes32) : bool =
  R1_Arbitrary_Noise_Bound.bad_noise pk sk r.

lemma exact_bad_pointwise
  (pk : publickey) (sk : secretpke) (m r : bytes32) :
  dec_total sk (enc_total r pk m) <> Some m =>
  bad_noise pk sk r.
proof.
move=> hfail.
exact (R1_Arbitrary_Noise_Bound.arbitrary_failure_implies_bad
  pk sk r m hfail).
qed.

module BadAlone = {
  proc main() : bool = {
    var pk : publickey;
    var sk : secretpke;
    var r : bytes32;
    (pk,sk) <$ R1_FO_Codec_Adapter.kg_distribution;
    r <$ R1_FO_Codec_Adapter.d32;
    return bad_noise pk sk r;
  }
}.

module BadWithA(A : R1_FO_Codec_Adapter.R1_FO.UU.TT.PKE.CORR_ADV) = {
  proc main() : bool * bool = {
    var pk : publickey;
    var sk : secretpke;
    var m : bytes32;
    var r : bytes32;
    var c : ciphertext;
    (pk,sk) <$ R1_FO_Codec_Adapter.kg_distribution;
    m <@ A.find(pk,sk);
    r <$ R1_FO_Codec_Adapter.d32;
    c <- enc_total r pk m;
    return (dec_total sk c <> Some m,bad_noise pk sk r);
  }
}.

section.
declare module A <: R1_FO_Codec_Adapter.R1_FO.UU.TT.PKE.CORR_ADV
  {-BadAlone}.

lemma bad_with_a_pointwise :
  (forall (pk : publickey) (sk : secretpke) (m r : bytes32),
    dec_total sk (enc_total r pk m) <> Some m =>
      bad_noise pk sk r) =>
  hoare[BadWithA(A).main : true ==> res.`1 => res.`2].
proof.
move=> hbad.
proc.
wp.
rnd.
call (_ : true ==> true).
+ by auto.
+ rnd.
  skip => />.
  move=> pksk _ result r0 _.
  exact (hbad pksk.`1 pksk.`2 result r0).
qed.

lemma bad_with_a_marginal &m :
  islossless A.find =>
  Pr[BadWithA(A).main() @ &m : res.`2] =
  Pr[BadAlone.main() @ &m : res].
proof.
move=> A_ll.
byequiv => //.
proc.
swap{1} 2 1.
seq 2 2 : (={pk,sk,r}).
- by sim.
wp.
call{1} (_ : true ==> true).
+ by auto => />.
qed.

lemma fail_le_bad_with_a &m :
  (forall (pk : publickey) (sk : secretpke) (m r : bytes32),
    dec_total sk (enc_total r pk m) <> Some m =>
      bad_noise pk sk r) =>
  Pr[BadWithA(A).main() @ &m : res.`1] <=
  Pr[BadWithA(A).main() @ &m : res.`2].
proof.
move=> hbad.
have hpoint := bad_with_a_pointwise hbad.
have hzero : Pr[BadWithA(A).main() @ &m : res.`1 /\ !res.`2] = 0%r.
+ byphoare (_ : true ==> res.`1 /\ !res.`2) => //.
  hoare.
  conseq hpoint => /#.
have hsplit :
  Pr[BadWithA(A).main() @ &m : res.`1] =
  Pr[BadWithA(A).main() @ &m : res.`1 /\ res.`2] +
  Pr[BadWithA(A).main() @ &m : res.`1 /\ !res.`2].
+ by rewrite Pr[mu_split res.`2] => /#.
have hsub :
  Pr[BadWithA(A).main() @ &m : res.`1 /\ res.`2] <=
  Pr[BadWithA(A).main() @ &m : res.`2].
+ by rewrite Pr[mu_sub] => /#.
by smt().
qed.

lemma fo_corr_same &m :
  Pr[R1_FO_Codec_Adapter.R1_FO.UU.TT.PKE.Correctness_Adv(
    R1_FO_Codec_Adapter.R1_FO.UU.TT.BasePKE,A).main() @ &m : res] =
  Pr[BadWithA(A).main() @ &m : res.`1].
proof.
byequiv => //.
proc.
inline{1} R1_FO_Codec_Adapter.R1_FO.UU.TT.BasePKE.kg
  R1_FO_Codec_Adapter.R1_FO.UU.TT.BasePKE.enc
  R1_FO_Codec_Adapter.R1_FO.UU.TT.BasePKE.dec.
wp.
rnd.
wp.
call (_ : true).
+ by auto.
qed.

lemma fo_correctness_le_bad &m :
  islossless A.find =>
  (forall (pk : publickey) (sk : secretpke) (m r : bytes32),
    dec_total sk (enc_total r pk m) <> Some m =>
      bad_noise pk sk r) =>
  Pr[R1_FO_Codec_Adapter.R1_FO.UU.TT.PKE.Correctness_Adv(
    R1_FO_Codec_Adapter.R1_FO.UU.TT.BasePKE,A).main() @ &m : res] <=
  Pr[BadAlone.main() @ &m : res].
proof.
move=> A_ll hbad.
rewrite (fo_corr_same &m).
have hfail := fail_le_bad_with_a &m hbad.
have hmarg := bad_with_a_marginal &m A_ll.
by smt().
qed.

lemma fo_correctness_exact_le_bad &m :
  islossless A.find =>
  Pr[R1_FO_Codec_Adapter.R1_FO.UU.TT.PKE.Correctness_Adv(
    R1_FO_Codec_Adapter.R1_FO.UU.TT.BasePKE,A).main() @ &m : res] <=
  Pr[BadAlone.main() @ &m : res].
proof.
move=> A_ll.
apply (fo_correctness_le_bad &m A_ll).
by move=> pk sk m r; apply exact_bad_pointwise.
qed.

end section.
