(* Generic lazy/eager ideal N bridge. It does not identify fixed SHAKE
   with the oracle, nor yet identify the 25-query schedule with Ideal25. *)
require import AllCore List Finite FinType PROM R1_Finite_Bytes32
  R1_Seeded_Correction R1_PKE_Codec_Semantics.
from Jasmin require import JWord.

op enum8 : W8.t list = Finite.to_seq predT.

lemma enum8_spec (x : W8.t) : count (pred1 x) enum8 = 1.
proof.
rewrite /enum8 count_uniq_mem 1: Finite.uniq_to_seq.
by rewrite Finite.mem_to_seq //; apply R1_Finite_Bytes32.w8_finite.
qed.

clone import FinType.FinType as F8 with
  type t <- W8.t,
  op enum <- enum8
  proof enum_spec by apply enum8_spec.

clone import FinType.FinProdType as NInput with
  type t1 <- R1_PKE_Codec_Semantics.bytes32,
  type t2 <- W8.t,
  op FT1.enum <- R1_Finite_Bytes32.enum32,
  op FT2.enum <- enum8
  proof FT1.enum_spec by apply R1_Finite_Bytes32.enum32_spec
  proof FT2.enum_spec by apply enum8_spec.

clone import FullRO as NRO with
  type in_t <- R1_PKE_Codec_Semantics.bytes32 * W8.t,
  type out_t <- R1_PKE_Algebra.poly,
  op dout <- fun (_ : R1_PKE_Codec_Semantics.bytes32 * W8.t) =>
    R1_Seeded_Correction.dnoise_poly,
  type d_in_t <- unit,
  type d_out_t <- bool.

clone import NRO.FinEager as NE with
  op FinFrom.enum = NInput.enum
  proof FinFrom.enum_spec by apply NInput.enum_spec
  proof *.

section.
declare module D <: NE.FinRO_Distinguisher{-NRO.RO, -NRO.FRO, -NE.FunRO}.

lemma lazy_n_to_eager &m (p : bool -> bool) :
  Pr[NRO.MainD(D,NRO.RO).distinguish() @ &m : p res] =
  Pr[NRO.MainD(D,NE.FunRO).distinguish() @ &m : p res].
proof.
have heager := NE.pr_FinRO_FunRO_D _ D &m () p.
- by move=> i; apply R1_Seeded_Correction.dnoise_poly_ll.
have hlazy := NE.pr_RO_FinRO_D _ D &m () p.
- by move=> i; apply R1_Seeded_Correction.dnoise_poly_ll.
by smt().
qed.
end section.
