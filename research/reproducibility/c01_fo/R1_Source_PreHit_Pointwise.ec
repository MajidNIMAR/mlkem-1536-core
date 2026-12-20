(* Exact R1 PKE prechallenge-hit inequality for a fixed transcript.
   This is a pointwise fact; connection to an arbitrary A.pre program remains
   a separate source-game obligation. G is a total ideal function argument. *)
require import AllCore List Distr FinType StdOrder.
require R1_PreChallenge_Hit.
require import R1_PKE_Codec_Semantics R1_KEM_Control R1_FO_Explicit.

op r1_challenge_ciphertext
  (pk : publickey)
  (g : (bytes32 * bytes32) -> (bytes32 * bytes32))
  (m : bytes32) : ciphertext =
  enc_total (g (m, R1_KEM_Control.hash_publickey pk)).`2 pk m.

lemma r1_point_mass (m : bytes32) :
  mu1 R1_FO_Explicit.d32 m = R1_PreChallenge_Hit.eps_msg.
proof.
by apply R1_PreChallenge_Hit.point_mass.
qed.

lemma r1_list_message_bound (l : bytes32 list) (cap : int) :
  0 <= cap => size l <= cap =>
  mu R1_FO_Explicit.d32 (mem l)
    <= cap%r * R1_PreChallenge_Hit.eps_msg.
proof.
by apply R1_PreChallenge_Hit.list_message_bound.
qed.

lemma r1_good_hit_message_in_decodings
  (sk : secretpke) (l : ciphertext list)
  (pk : publickey)
  (g : (bytes32 * bytes32) -> (bytes32 * bytes32))
  (m : bytes32) :
  r1_challenge_ciphertext pk g m \in l =>
  decrypt_total sk (r1_challenge_ciphertext pk g m) = m =>
  m \in map (decrypt_total sk) l.
proof.
move=> hit correct.
rewrite mapP.
exists (r1_challenge_ciphertext pk g m).
by rewrite hit correct.
qed.

lemma r1_prechallenge_hit_bound
  (sk : secretpke) (l : ciphertext list) (cap : int)
  (pk : publickey)
  (g : (bytes32 * bytes32) -> (bytes32 * bytes32)) :
  0 <= cap => size l <= cap =>
  mu R1_FO_Explicit.d32
    (fun m => r1_challenge_ciphertext pk g m \in l)
  <=
  mu R1_FO_Explicit.d32
    (fun m => decrypt_total sk (r1_challenge_ciphertext pk g m) <> m)
  + cap%r * R1_PreChallenge_Hit.eps_msg.
proof.
move=> cap_nonneg len_cap.
have hpart :
  mu R1_FO_Explicit.d32
    (fun m => r1_challenge_ciphertext pk g m \in l)
  <= mu R1_FO_Explicit.d32
    (fun m =>
      decrypt_total sk (r1_challenge_ciphertext pk g m) <> m \/
      (r1_challenge_ciphertext pk g m \in l /\
       decrypt_total sk (r1_challenge_ciphertext pk g m) = m)).
+ by apply mu_le => m _ /=; smt().
have hgood :
  mu R1_FO_Explicit.d32
    (fun m => r1_challenge_ciphertext pk g m \in l /\
      decrypt_total sk (r1_challenge_ciphertext pk g m) = m)
  <= cap%r * R1_PreChallenge_Hit.eps_msg.
+ have hsub :
    mu R1_FO_Explicit.d32
      (fun m => r1_challenge_ciphertext pk g m \in l /\
        decrypt_total sk (r1_challenge_ciphertext pk g m) = m)
    <= mu R1_FO_Explicit.d32 (mem (map (decrypt_total sk) l)).
  - apply mu_le => m _ /= [hit correct].
    by apply (r1_good_hit_message_in_decodings sk l pk g m).
  apply (StdOrder.RealOrder.ler_trans _ _ _ hsub).
  by apply r1_list_message_bound; rewrite ?size_map.
rewrite mu_or in hpart.
by smt(mu_bounded).
qed.

lemma r1_guarded_decoded_bound
  (sk : secretpke) (l : ciphertext list) (cap : int) :
  0 <= cap =>
  mu R1_FO_Explicit.d32
    (fun m => size l <= cap /\ m \in map (decrypt_total sk) l)
    <= cap%r * R1_PreChallenge_Hit.eps_msg.
proof.
move=> cap_nonneg.
have hor : size l <= cap \/ !(size l <= cap) by smt().
elim hor => len_cap.
+ have heq :
    (fun m => size l <= cap /\ m \in map (decrypt_total sk) l) =
    (mem (map (decrypt_total sk) l))
    by apply fun_ext => m; smt().
  rewrite heq.
  by apply r1_list_message_bound; rewrite ?size_map.
have heq :
  (fun m => size l <= cap /\ m \in map (decrypt_total sk) l) = pred0
  by apply fun_ext => m; smt().
rewrite heq mu0.
have heps : 0%r <= R1_PreChallenge_Hit.eps_msg.
+ by rewrite -(@r1_point_mass witness); apply ge0_mu1.
by smt().
qed.
