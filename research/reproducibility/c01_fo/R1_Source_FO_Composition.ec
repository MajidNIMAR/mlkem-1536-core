(* Candidate triangle from the source game to the FO_K challenger. *)
require import AllCore List.
require import R1_PKE_Codec_Semantics R1_KEM_Control
  R1_FO_Explicit R1_FO_Codec_Adapter R1_FO_KEM_Operations
  R1_FO_Prephase_Envelope R1_Eager_CCA_Direct
  R1_Source_Bad R1_Source_Prephase_AFree R1_Source_PreHit_Game
  R1_Correction_Marginal R1_Source_To_FO_K.
require R1_PreChallenge_Hit.

section.
declare module A <: TwoStageAdv
  {-PreQueryLog,-UBState,-BBState,-BadState,-PreState,
   -R1E.FunRO,-R1OracleKEM,
   -R1_FO_Explicit.R1_FO.KEMROM.CCA,
   -R1_FO_Explicit.R1_FO.KEMROM.RO.RO,
   -R1_FO_Explicit.R1_FO.KEMROM.RO.FRO,
   -R1_FO_Codec_Adapter.R1_FO.KEMROM.CCA,
   -R1_FO_Codec_Adapter.R1_FO.KEMROM.RO.RO,
   -R1_FO_Codec_Adapter.R1_FO.FO_K}.

lemma source_to_fo_triangle &m (cap : int) :
  0 <= cap =>
  (forall (H <: R1_FO_Explicit.R1_FO.KEMROM.POracle{-A})
          (O <: R1_FO_Explicit.R1_FO.KEMROM.CCA_ORC{-A}),
    islossless O.dec => islossless H.get =>
    islossless A(H,O).pre /\ islossless A(H,O).post) =>
  islossless UnblockedBad(A).W.post =>
  (forall (pk : publickey),
    R1_FO_Codec_Adapter.hash_publickey pk =
      R1_KEM_Control.hash_publickey pk) =>
  (forall (z : bytes32) (c : ciphertext),
    R1_FO_Codec_Adapter.reject_key z c =
      R1_KEM_Control.reject_j z c) =>
  `|Pr[FullPre(A).main() @ &m : res] - 1%r/2%r| <=
    `|Pr[R1_FO_Codec_Adapter.R1_FO.KEMROM.CCA(
      R1_FO_Codec_Adapter.R1_FO.KEMROM.RO.RO,
      R1_FO_Codec_Adapter.R1_FO.FO_K,
      PrephaseEnvelope(A)).main() @ &m : res] - 1%r/2%r| +
    Pr[R1HonestCorr.main() @ &m : res] +
    cap%r * R1_PreChallenge_Hit.eps_msg +
    Pr[R1PreHitGame(A).main() @ &m : !(size PreQueryLog.qs <= cap)].
proof.
move=> cap_nonneg A_ll post_ll hpk hj.
have h := source_gap_to_fo_k A &m cap cap_nonneg A_ll post_ll hpk hj.
by smt().
qed.

end section.
