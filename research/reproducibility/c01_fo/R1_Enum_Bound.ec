(* Small quantitative consequence of the exact 32-byte cardinality. *)
require import AllCore List Ring StdOrder.
import IntOrder.
from Jasmin require import JWord.
require import R1_Finite_Bytes32.
require import R1_Enum_Card.

lemma w8_modulus_three_headroom :
  131074 < W8.modulus ^ 3 - 1.
proof. by smt(). qed.

lemma w8_power_mono_3_32 :
  W8.modulus ^ 3 <= W8.modulus ^ 32.
proof. by smt(). qed.

lemma enum32_headroom : 131074 < size enum32 - 1.
proof.
rewrite enum32_card.
by smt(w8_modulus_three_headroom w8_power_mono_3_32).
qed.
