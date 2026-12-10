(* Private, isolated finiteness proof for the R1 32-byte plaintext type.
   This theorem is a logical statement. `to_seq` is a choice-backed witness;
   it does not offer an executable enumeration procedure for the reduction. *)
require import AllCore List Finite FinType.
from Jasmin require import JWord.
from JazzEC require import Array32.

type bytes32 = W8.t Array32.t.

lemma w8_finite : finite_type<:W8.t>.
proof.
apply/finite_typeP; exists W8.all_words.
by move=> w; apply W8.all_wordsP.
qed.

lemma bytes32_finite : finite_type<:bytes32>.
proof.
have fin_lists :
    is_finite (fun l : W8.t list => size l = max 0 32 /\ all predT l).
+ exact: (finite_list 32 predT w8_finite).
apply: (is_finite_surj (Array32.of_list W8.zero)
  (fun l : W8.t list => size l = max 0 32 /\ all predT l)
  (predT<:bytes32>)).
+ move=> a _; exists (Array32.to_list a); split.
  - by rewrite /= Array32.size_to_list /= all_predT.
  - by rewrite Array32.to_listK.
by apply fin_lists.
qed.

op enum32 : bytes32 list = Finite.to_seq predT.

lemma enum32_spec (x : bytes32) : count (pred1 x) enum32 = 1.
proof.
rewrite /enum32 count_uniq_mem 1: Finite.uniq_to_seq.
by rewrite Finite.mem_to_seq //; apply bytes32_finite.
qed.

clone import FinType.FinType as F32 with
  type t <- bytes32,
  op enum <- enum32
  proof enum_spec by apply enum32_spec.

lemma enum32_import_audit (x : bytes32) : count (pred1 x) enum32 = 1.
proof. by rewrite F32.enum_spec. qed.
