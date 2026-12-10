(* Cardinality check for the same abstract 32-byte enumeration.  The list
   used in the proof is symbolic; this script never evaluates its elements. *)
require import AllCore List Finite Ring StdOrder.
import IntOrder.
from Jasmin require import JWord.
from JazzEC require import Array32.
from Spec require import MLKEMLib.
require import R1_Finite_Bytes32.

op tuples32 : W8.t list list = alltuples 32 W8.all_words.
op explicit32 : bytes32 list = map (Array32.of_list W8.zero) tuples32.

lemma w8_finite_for : is_finite_for predT W8.all_words.
proof.
split; first by apply MLKEMLib.W8all_words_uniq.
by move=> w; rewrite W8.all_wordsP.
qed.

lemma tuples32_finite_for :
  is_finite_for
    (fun l : W8.t list => size l = max 0 32 /\ all predT l)
    tuples32.
proof.
by apply (finite_for_list 32 predT W8.all_words w8_finite_for).
qed.

lemma explicit32_finite_for : is_finite_for predT explicit32.
proof.
apply: (is_finite_for_bij (Array32.of_list W8.zero)
  (fun l : W8.t list => size l = max 0 32 /\ all predT l)
  tuples32).
+ exact tuples32_finite_for.
+ move=> x y [sx _] [sy _] hxy.
  have hx := Array32.of_listK W8.zero x sx.
  have hy := Array32.of_listK W8.zero y sy.
  by rewrite -hx -hy hxy.
+ move=> a; exists (Array32.to_list a); split.
  - by rewrite /= Array32.size_to_list /= all_predT.
  - by rewrite Array32.to_listK.
qed.

lemma explicit32_mem_all (a : bytes32) : a \in explicit32.
proof.
have [_ hmem] := explicit32_finite_for.
by rewrite hmem.
qed.

lemma enum32_card : size enum32 = W8.modulus ^ 32.
proof.
have hperm : perm_eq enum32 explicit32.
+ apply uniq_perm_eq.
  - by apply Finite.uniq_to_seq.
  - by have := explicit32_finite_for; rewrite /is_finite_for; case.
  - move=> a.
    rewrite /enum32 Finite.mem_to_seq.
    + by apply bytes32_finite.
    + by rewrite explicit32_mem_all.
rewrite (perm_eq_size _ _ hperm) /explicit32 /tuples32.
by rewrite size_map size_alltuples /W8.all_words size_map size_iota /=.
qed.

