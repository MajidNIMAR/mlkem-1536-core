(* Constructive symbolic enumeration for the finite plaintext domain.
   `explicit32` is a mathematical alltuples list of 2^256 elements.
   This proof does not implement a feasible materialization of that list. *)
require import AllCore List FinType.
from Jasmin require import JWord.
from JazzEC require import Array32.
require import R1_Finite_Bytes32 R1_Enum_Card R1_Enum_Bound.

lemma explicit32_enum_spec (x : bytes32) :
  count (pred1 x) explicit32 = 1.
proof.
rewrite count_uniq_mem.
+ by have [huniq _] := explicit32_finite_for.
+ by rewrite explicit32_mem_all.
qed.

clone import FinType.FinType as FExplicit with
  type t <- bytes32,
  op enum <- explicit32
  proof enum_spec by apply explicit32_enum_spec.

lemma explicit32_clone_audit (x : bytes32) :
  count (pred1 x) explicit32 = 1.
proof. by rewrite FExplicit.enum_spec. qed.

lemma explicit32_card : size explicit32 = W8.modulus ^ 32.
proof.
by rewrite /explicit32 /tuples32 size_map size_alltuples
  /W8.all_words size_map size_iota /=.
qed.

lemma explicit32_headroom : 131074 < size explicit32 - 1.
proof.
rewrite explicit32_card.
by smt(w8_modulus_three_headroom w8_power_mono_3_32).
qed.
