(*
   A narrow, machine-checked component of the two-stage FO game bridge.
   The challenge message is drawn after the prechallenge transcript.
   This file does not prove a coupling of the complete CCA games.
*)
require import AllCore List Distr FinType StdOrder.
from Jasmin require import JWord.
from JazzEC require import Array32.
from Spec require import MLKEMLib.
require import R1_Finite_Bytes32 R1_Enum_Card R1_Enum_Explicit R1_FO_Explicit.

type skey.
type ciphertext.
op dec : skey -> ciphertext -> bytes32.

op eps_msg : real = 1%r / FExplicit.card%r.

lemma eps_msg_exact : eps_msg = 1%r / (W8.modulus ^ 32)%r.
proof.
by rewrite /eps_msg /FExplicit.card explicit32_card.
qed.

lemma point_mass (m : bytes32) : mu1 d32 m = eps_msg.
proof.
have : support d32 = predT; last
  by smt(d32_fu FExplicit.perm_eq_enum_to_seq perm_eq_size
         mu1_uni_ll d32_uni d32_ll @FExplicit).
by apply fun_ext => y; rewrite /predT /= d32_fu.
qed.

lemma list_message_bound (l : bytes32 list) (cap : int) :
  0 <= cap => size l <= cap =>
  mu d32 (mem l) <= cap%r * eps_msg.
proof.
move=> cap_nonneg len_cap.
have h := Mu_mem.mu_mem_le_size l d32 eps_msg _.
+ by move=> m; rewrite point_mass.
apply (StdOrder.RealOrder.ler_trans _ _ _ h).
by rewrite StdOrder.RealOrder.ler_pmul2r; smt(FExplicit.card_gt0).
qed.

lemma good_hit_implies_message_in_decryptions
  (sk : skey) (l : ciphertext list) (challenge : bytes32 -> ciphertext)
  (m : bytes32) :
  challenge m \in l => dec sk (challenge m) = m =>
  m \in map (dec sk) l.
proof.
move=> hit correct.
rewrite mapP.
exists (challenge m).
by rewrite hit correct.
qed.

lemma good_prechallenge_hit_bound
  (sk : skey) (l : ciphertext list)
  (challenge : bytes32 -> ciphertext) (cap : int) :
  0 <= cap => size l <= cap =>
  mu d32 (fun m => challenge m \in l /\ dec sk (challenge m) = m)
    <= cap%r * eps_msg.
proof.
move=> cap_nonneg len_cap.
have hsub :
    mu d32 (fun m => challenge m \in l /\ dec sk (challenge m) = m)
      <= mu d32 (mem (map (dec sk) l)).
+ apply mu_le => m _ /= [hit correct].
  by apply (good_hit_implies_message_in_decryptions sk l challenge m).
apply (StdOrder.RealOrder.ler_trans _ _ _ hsub).
by apply list_message_bound; rewrite ?size_map.
qed.

lemma prechallenge_hit_bound_with_correction
  (sk : skey) (l : ciphertext list)
  (challenge : bytes32 -> ciphertext) (cap : int) :
  0 <= cap => size l <= cap =>
  mu d32 (fun m => challenge m \in l)
    <= mu d32 (fun m => dec sk (challenge m) <> m)
       + cap%r * eps_msg.
proof.
move=> cap_nonneg len_cap.
have hpart :
  mu d32 (fun m => challenge m \in l)
    <= mu d32 (fun m => dec sk (challenge m) <> m \/
      (challenge m \in l /\ dec sk (challenge m) = m)).
+ by apply mu_le => m _ /=; smt().
have hgood := good_prechallenge_hit_bound sk l challenge cap cap_nonneg len_cap.
rewrite mu_or in hpart.
by smt(mu_bounded).
qed.

lemma cap_65536_lt_card : 65536 < size explicit32.
proof.
have h := explicit32_headroom.
by smt().
qed.
