(*
  Scoped mathematical ROM whole-game equivalence.  The shared oracle,
  adversary state and CCA challenger state are coupled.  This does not
  establish fixed SHA3/SHAKE or implementation security.
*)
require import AllCore R1_PKE_Codec_Semantics R1_FO_Codec_Adapter
  R1_KEM_Control R1_FO_KEM_Operations.

section.

declare module A <: R1_FO.KEMROM.CCA_ADV
  {-R1_FO.KEMROM.CCA, -R1_FO.KEMROM.RO.RO,
   -R1_FO.FO_K, -R1OracleKEM}.

lemma fo_r1_cca &m :
  (forall (pk : publickey),
    R1_FO_Codec_Adapter.hash_publickey pk =
      R1_KEM_Control.hash_publickey pk) =>
  (forall (z : bytes32) (c : ciphertext),
    R1_FO_Codec_Adapter.reject_key z c =
      R1_KEM_Control.reject_j z c) =>
  Pr[R1_FO.KEMROM.CCA(R1_FO.KEMROM.RO.RO,R1_FO.FO_K,A).main()
      @ &m : res] =
  Pr[R1_FO.KEMROM.CCA(R1_FO.KEMROM.RO.RO,R1OracleKEM,A).main()
      @ &m : res].
proof.
move=> hpk hj.
byequiv => //.
proc.
call (: ={glob R1_FO.KEMROM.CCA, glob R1_FO.KEMROM.RO.RO}).
+ proc; sp; if; 1,3: by auto.
  by inline *; auto => />; smt().
+ by sim.
+ by inline *; auto => />; smt().
qed.

end section.
