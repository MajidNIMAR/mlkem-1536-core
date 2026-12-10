require import AllCore List.
from Jasmin require import JWord.
from JazzEC require import Array32.
require import R1_Enum_Card R1_Enum_Explicit R1_Enum_Index R1_FO_Explicit.

print nth_allpairs_block.
print nth_alltuples_digit_step.
print index_run_correct.
print nth_explicit32_index_run.
print nth_explicit32_prefix.
print index_run_size.

lemma independent_index_audit (i : int) :
  0 <= i < W8.modulus ^ 32 =>
  nth (Array32.of_list W8.zero []) explicit32 i =
  Array32.of_list W8.zero (index_run 32 i []).
proof. by apply nth_explicit32_index_run. qed.

lemma independent_size_audit (i : int) :
  size (index_run 32 i []) = 32.
proof. by rewrite index_run_size 1:/# /=. qed.

lemma independent_prefix_audit (i : int) :
  0 <= i < 131075 =>
  nth (Array32.of_list W8.zero []) explicit32 i =
  Array32.of_list W8.zero (index_run 32 i []).
proof. by apply nth_explicit32_prefix. qed.
