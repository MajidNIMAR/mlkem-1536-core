(* Full prechallenge-hit bound in an instrumented R1 source game.
   This file is verified only if replay.sh fullbound passes. *)
require import AllCore List Distr.
require import R1_PKE_Codec_Semantics R1_FO_Prephase_Envelope R1_Eager_CCA_Direct
  R1_FO_KEM_Operations R1_Source_PreHit_Game.
require import R1_Source_PreHit_Pointwise.
require R1_PreChallenge_Hit.

section.
declare module A <: TwoStageAdv
  {-PreQueryLog,-R1E.FunRO,-R1OracleKEM}.

lemma r1_good_hit_source_bound &m (cap : int) :
  0 <= cap =>
  Pr[R1PreHitGame(A).main() @ &m :
    (res.`1 /\ !res.`2) /\ size PreQueryLog.qs <= cap]
  <= cap%r * R1_PreChallenge_Hit.eps_msg.
proof.
move=> cap_nonneg.
byphoare => //.
proc.
inline *.
wp.
conseq (: _ ==> size PreQueryLog.qs <= cap /\
  m \in map (decrypt_total PreQueryLog.sk.`1.`2) PreQueryLog.qs);
  1: by smt(r1_good_hit_message_in_decodings).
seq 6 : true (1%r) (cap%r * R1_PreChallenge_Hit.eps_msg) (0%r) (0%r).
+ by trivial.
+ by trivial.
+ by rnd; [auto => /> *; apply r1_guarded_decoded_bound => // |
            move=> _; smt(R1_Enum_Explicit.FExplicit.card_gt0)].
+ by hoare; trivial.
by trivial.
qed.

lemma r1_hit_with_overflow_bound &m (cap : int) :
  0 <= cap =>
  Pr[R1PreHitGame(A).main() @ &m : res.`1] <=
    Pr[R1PreHitGame(A).main() @ &m : res.`2] +
    cap%r * R1_PreChallenge_Hit.eps_msg +
    Pr[R1PreHitGame(A).main() @ &m : !(size PreQueryLog.qs <= cap)].
proof.
move=> cap_nonneg.
have hgood := r1_good_hit_source_bound &m cap cap_nonneg.
have hsplit1 :
  Pr[R1PreHitGame(A).main() @ &m : res.`1] =
  Pr[R1PreHitGame(A).main() @ &m : res.`1 /\ res.`2] +
  Pr[R1PreHitGame(A).main() @ &m : res.`1 /\ !res.`2].
+ by rewrite Pr[mu_split res.`2] => /#.
have hsplit2 :
  Pr[R1PreHitGame(A).main() @ &m : res.`1 /\ !res.`2] =
  Pr[R1PreHitGame(A).main() @ &m :
    (res.`1 /\ !res.`2) /\ size PreQueryLog.qs <= cap] +
  Pr[R1PreHitGame(A).main() @ &m :
    (res.`1 /\ !res.`2) /\ !(size PreQueryLog.qs <= cap)].
+ by rewrite Pr[mu_split (size PreQueryLog.qs <= cap)].
have hcorr :
  Pr[R1PreHitGame(A).main() @ &m : res.`1 /\ res.`2] <=
  Pr[R1PreHitGame(A).main() @ &m : res.`2].
+ by rewrite Pr[mu_sub] => /#.
have hover :
  Pr[R1PreHitGame(A).main() @ &m :
    (res.`1 /\ !res.`2) /\ !(size PreQueryLog.qs <= cap)] <=
  Pr[R1PreHitGame(A).main() @ &m : !(size PreQueryLog.qs <= cap)].
+ by rewrite Pr[mu_sub] => /#.
by smt().
qed.

end section.
