(*
  Explicit bounded adaptive trace model for the R1 FO game bridge.
  The full G table and adversary random tape are fixed before challenge M.
  This is a semantic trace model, not an equation to the executed Rust code.
*)
require import AllCore List Distr RealSeries.
require import R1_FO_Explicit R1_PreChallenge_Hit.

type publickey.
type advstate.
type action = [ Stop | QueryG of (bytes32 * bytes32) | QueryD of ciphertext ].

op pkh : publickey -> bytes32.
op pke_enc : publickey -> bytes32 -> bytes32 -> ciphertext.
op reject_key : bytes32 -> ciphertext -> bytes32.

op fo_decap (pk : publickey) (sk : skey) (z : bytes32)
  (g : (bytes32 * bytes32) -> (bytes32 * bytes32))
  (c : ciphertext) : bytes32 option =
  let m = dec sk c in
  let kr = g (m, pkh pk) in
  Some (if pke_enc pk m kr.`2 = c then kr.`1 else reject_key z c).

op fo_decap_blocked (pk : publickey) (sk : skey) (z : bytes32)
  (g : (bytes32 * bytes32) -> (bytes32 * bytes32))
  (cstar c : ciphertext) : bytes32 option =
  if c = cstar then None else fo_decap pk sk z g c.

op choose : advstate -> action.
op after_g : advstate -> (bytes32 * bytes32) -> advstate.
op after_d : advstate -> bytes32 option -> advstate.
op after_challenge : advstate -> ciphertext -> bytes32 -> advstate.
op answer : advstate -> bool.

op trace_step
  (d : ciphertext -> bytes32 option)
  (g : (bytes32 * bytes32) -> (bytes32 * bytes32))
  (a : advstate * ciphertext list) (_ : int)
  : advstate * ciphertext list =
  match choose a.`1 with
  | Stop => a
  | QueryG x => (after_g a.`1 (g x), a.`2)
  | QueryD c => (after_d a.`1 (d c), c :: a.`2)
  end.

op run_trace
  (d : ciphertext -> bytes32 option)
  (g : (bytes32 * bytes32) -> (bytes32 * bytes32))
  (s : advstate) (fuel : int) : advstate * ciphertext list =
  foldl (trace_step d g) (s, []) (range 0 fuel).

op challenge_ciphertext (pk : publickey)
  (g : (bytes32 * bytes32) -> (bytes32 * bytes32))
  (m : bytes32) : ciphertext =
  pke_enc pk m (g (m, pkh pk)).`2.

op challenge_key (pk : publickey)
  (g : (bytes32 * bytes32) -> (bytes32 * bytes32))
  (m : bytes32) : bytes32 =
  (g (m, pkh pk)).`1.

lemma trace_step_preserves_old_queries
  (d : ciphertext -> bytes32 option)
  (g : (bytes32 * bytes32) -> (bytes32 * bytes32))
  (a : advstate * ciphertext list) (i : int) (c : ciphertext) :
  c \in a.`2 => c \in (trace_step d g a i).`2.
proof.
rewrite /trace_step.
by case: (choose a.`1) => [|x|x] /=; smt().
qed.

lemma trace_step_equal_off_star
  (pk : publickey) (sk : skey) (z : bytes32)
  (g : (bytes32 * bytes32) -> (bytes32 * bytes32))
  (cstar : ciphertext) (a : advstate * ciphertext list) (i : int) :
  ! (cstar \in (trace_step (fo_decap pk sk z g) g a i).`2) =>
  trace_step (fo_decap pk sk z g) g a i =
  trace_step (fo_decap_blocked pk sk z g cstar) g a i.
proof.
rewrite /trace_step /fo_decap_blocked.
by case: (choose a.`1) => [|x|x] /=; smt().
qed.

lemma fold_trace_preserves_old_queries
  (d : ciphertext -> bytes32 option)
  (g : (bytes32 * bytes32) -> (bytes32 * bytes32))
  (a : advstate * ciphertext list) (xs : int list) (c : ciphertext) :
  c \in a.`2 => c \in (foldl (trace_step d g) a xs).`2.
proof.
elim: xs a => [|j xs ih] a /=; first by [].
move=> hmem.
apply ih.
by apply trace_step_preserves_old_queries.
qed.

lemma fold_trace_equal_off_star
  (pk : publickey) (sk : skey) (z : bytes32)
  (g : (bytes32 * bytes32) -> (bytes32 * bytes32))
  (cstar : ciphertext) (a : advstate * ciphertext list) (xs : int list) :
  ! (cstar \in (foldl (trace_step (fo_decap pk sk z g) g) a xs).`2) =>
  foldl (trace_step (fo_decap pk sk z g) g) a xs =
  foldl (trace_step (fo_decap_blocked pk sk z g cstar) g) a xs.
proof.
elim: xs a => [|j xs ih] a /=; first by [].
move=> hno.
have hstep_no :
  ! (cstar \in (trace_step (fo_decap pk sk z g) g a j).`2).
+ have hmono := fold_trace_preserves_old_queries
    (fo_decap pk sk z g) g
    (trace_step (fo_decap pk sk z g) g a j) xs cstar.
  by smt().
have hstep := trace_step_equal_off_star pk sk z g cstar a j hstep_no.
rewrite hstep.
by apply ih; rewrite -hstep.
qed.

op local_pre (pk : publickey) (sk : skey) (z : bytes32)
  (g : (bytes32 * bytes32) -> (bytes32 * bytes32))
  (s : advstate) (fuel : int) : advstate * ciphertext list =
  run_trace (fo_decap pk sk z g) g s fuel.

op source_pre (pk : publickey) (sk : skey) (z : bytes32)
  (g : (bytes32 * bytes32) -> (bytes32 * bytes32))
  (cstar : ciphertext) (s : advstate) (fuel : int)
  : advstate * ciphertext list =
  run_trace (fo_decap_blocked pk sk z g cstar) g s fuel.

lemma pre_trace_equal_until_hit
  (pk : publickey) (sk : skey) (z : bytes32)
  (g : (bytes32 * bytes32) -> (bytes32 * bytes32))
  (cstar : ciphertext) (s : advstate) (fuel : int) :
  ! (cstar \in (local_pre pk sk z g s fuel).`2) =>
  local_pre pk sk z g s fuel = source_pre pk sk z g cstar s fuel.
proof.
by rewrite /local_pre /source_pre /run_trace;
  apply fold_trace_equal_off_star.
qed.

op full_game_output
  (pk : publickey) (sk : skey) (z : bytes32)
  (g : (bytes32 * bytes32) -> (bytes32 * bytes32))
  (initial : advstate) (m key_random : bytes32) (world : bool)
  (pre_fuel post_fuel : int) : bool =
  let cstar = challenge_ciphertext pk g m in
  let pre = local_pre pk sk z g initial pre_fuel in
  let key_test = if world then challenge_key pk g m else key_random in
  let post = run_trace (fo_decap_blocked pk sk z g cstar) g
    (after_challenge pre.`1 cstar key_test) post_fuel in
  answer post.`1.

op post_game_output
  (pk : publickey) (sk : skey) (z : bytes32)
  (g : (bytes32 * bytes32) -> (bytes32 * bytes32))
  (initial : advstate) (m key_random : bytes32) (world : bool)
  (pre_fuel post_fuel : int) : bool =
  let cstar = challenge_ciphertext pk g m in
  let pre = source_pre pk sk z g cstar initial pre_fuel in
  let key_test = if world then challenge_key pk g m else key_random in
  let post = run_trace (fo_decap_blocked pk sk z g cstar) g
    (after_challenge pre.`1 cstar key_test) post_fuel in
  answer post.`1.

lemma full_post_outputs_equal_off_hit
  (pk : publickey) (sk : skey) (z : bytes32)
  (g : (bytes32 * bytes32) -> (bytes32 * bytes32))
  (initial : advstate) (m key_random : bytes32) (world : bool)
  (pre_fuel post_fuel : int) :
  ! (challenge_ciphertext pk g m \in
       (local_pre pk sk z g initial pre_fuel).`2) =>
  full_game_output pk sk z g initial m key_random world
    pre_fuel post_fuel =
  post_game_output pk sk z g initial m key_random world
    pre_fuel post_fuel.
proof.
move=> hno.
have heq := pre_trace_equal_until_hit pk sk z g
  (challenge_ciphertext pk g m) initial pre_fuel hno.
by rewrite /full_game_output /post_game_output heq.
qed.

lemma trace_step_log_size_le
  (d : ciphertext -> bytes32 option)
  (g : (bytes32 * bytes32) -> (bytes32 * bytes32))
  (a : advstate * ciphertext list) (i : int) :
  size (trace_step d g a i).`2 <= size a.`2 + 1.
proof.
rewrite /trace_step.
by case: (choose a.`1) => [|x|x] /=; smt().
qed.

lemma fold_trace_log_size_le
  (d : ciphertext -> bytes32 option)
  (g : (bytes32 * bytes32) -> (bytes32 * bytes32))
  (a : advstate * ciphertext list) (xs : int list) :
  size (foldl (trace_step d g) a xs).`2 <= size a.`2 + size xs.
proof.
elim: xs a => [|i xs ih] a /=; first by smt().
have hs := trace_step_log_size_le d g a i.
have ht := ih (trace_step d g a i).
by smt().
qed.

lemma local_pre_query_cap
  (pk : publickey) (sk : skey) (z : bytes32)
  (g : (bytes32 * bytes32) -> (bytes32 * bytes32))
  (initial : advstate) (fuel : int) :
  0 <= fuel => size (local_pre pk sk z g initial fuel).`2 <= fuel.
proof.
move=> fuel_nonneg.
rewrite /local_pre /run_trace.
have h := fold_trace_log_size_le (fo_decap pk sk z g) g
  (initial, []) (range 0 fuel).
rewrite size_range in h.
by smt().
qed.

lemma local_pre_hit_bound
  (pk : publickey) (sk : skey) (z : bytes32)
  (g : (bytes32 * bytes32) -> (bytes32 * bytes32))
  (initial : advstate) (fuel : int) :
  0 <= fuel =>
  mu d32 (fun m => challenge_ciphertext pk g m \in
    (local_pre pk sk z g initial fuel).`2) <=
  mu d32 (fun m => dec sk (challenge_ciphertext pk g m) <> m)
    + fuel%r * eps_msg.
proof.
move=> fuel_nonneg.
have hcap := local_pre_query_cap pk sk z g initial fuel fuel_nonneg.
by apply (prechallenge_hit_bound_with_correction sk
  (local_pre pk sk z g initial fuel).`2
  (challenge_ciphertext pk g) fuel).
qed.

(* The setup distribution includes the public/secret key, the ideal G table,
   the adversary's random tape, and the independent test key.  Sampling M
   from the product distribution states freshness at the game boundary. *)
type setup.
op dsetup : setup distr.
op setup_pk : setup -> publickey.
op setup_sk : setup -> skey.
op setup_z : setup -> bytes32.
op setup_g : setup -> (bytes32 * bytes32) -> (bytes32 * bytes32).
op setup_initial : setup -> advstate.
op setup_random_key : setup -> bytes32.

op joint : (setup * bytes32) distr = dsetup `*` d32.

op full_pred (world : bool) (pre_fuel post_fuel : int)
  (x : setup * bytes32) : bool =
  full_game_output (setup_pk x.`1) (setup_sk x.`1) (setup_z x.`1)
    (setup_g x.`1) (setup_initial x.`1) x.`2 (setup_random_key x.`1)
    world pre_fuel post_fuel.

op post_pred (world : bool) (pre_fuel post_fuel : int)
  (x : setup * bytes32) : bool =
  post_game_output (setup_pk x.`1) (setup_sk x.`1) (setup_z x.`1)
    (setup_g x.`1) (setup_initial x.`1) x.`2 (setup_random_key x.`1)
    world pre_fuel post_fuel.

op hit_pred (pre_fuel : int) (x : setup * bytes32) : bool =
  challenge_ciphertext (setup_pk x.`1) (setup_g x.`1) x.`2 \in
  (local_pre (setup_pk x.`1) (setup_sk x.`1) (setup_z x.`1)
    (setup_g x.`1) (setup_initial x.`1) pre_fuel).`2.

op correction_pred (x : setup * bytes32) : bool =
  dec (setup_sk x.`1)
    (challenge_ciphertext (setup_pk x.`1) (setup_g x.`1) x.`2) <> x.`2.

lemma generic_mu_gap_off_bad ['a]
  (d : 'a distr) (p q bad : 'a -> bool) :
  (forall x, x \in d => !bad x => p x = q x) =>
  mu d p <= mu d q + mu d bad.
proof.
move=> heq.
have hsub : mu d p <= mu d (fun x => q x \/ bad x).
+ apply mu_le => x hx hp.
  by have h := heq x hx; smt().
rewrite mu_or in hsub.
by smt(mu_bounded).
qed.

lemma full_post_mu_gap (world : bool) (pre_fuel post_fuel : int) :
  mu joint (full_pred world pre_fuel post_fuel) <=
  mu joint (post_pred world pre_fuel post_fuel) +
  mu joint (hit_pred pre_fuel).
proof.
apply generic_mu_gap_off_bad => x _ hno.
rewrite /hit_pred in hno.
rewrite /full_pred /post_pred.
by apply full_post_outputs_equal_off_hit.
qed.

lemma post_full_mu_gap (world : bool) (pre_fuel post_fuel : int) :
  mu joint (post_pred world pre_fuel post_fuel) <=
  mu joint (full_pred world pre_fuel post_fuel) +
  mu joint (hit_pred pre_fuel).
proof.
apply generic_mu_gap_off_bad => x _ hno.
rewrite /hit_pred in hno.
rewrite /full_pred /post_pred.
have heq := full_post_outputs_equal_off_hit
  (setup_pk x.`1) (setup_sk x.`1) (setup_z x.`1)
  (setup_g x.`1) (setup_initial x.`1) x.`2
  (setup_random_key x.`1) world pre_fuel post_fuel hno.
by rewrite heq.
qed.

lemma two_world_advantage_gap (pre_fuel post_fuel : int) :
  mu joint (full_pred true pre_fuel post_fuel) -
    mu joint (full_pred false pre_fuel post_fuel) <=
  mu joint (post_pred true pre_fuel post_fuel) -
    mu joint (post_pred false pre_fuel post_fuel) +
    2%r * mu joint (hit_pred pre_fuel).
proof.
have ht := full_post_mu_gap true pre_fuel post_fuel.
have hf := post_full_mu_gap false pre_fuel post_fuel.
by smt().
qed.

lemma two_world_advantage_gap_reverse (pre_fuel post_fuel : int) :
  mu joint (post_pred true pre_fuel post_fuel) -
    mu joint (post_pred false pre_fuel post_fuel) <=
  mu joint (full_pred true pre_fuel post_fuel) -
    mu joint (full_pred false pre_fuel post_fuel) +
    2%r * mu joint (hit_pred pre_fuel).
proof.
have ht := post_full_mu_gap true pre_fuel post_fuel.
have hf := full_post_mu_gap false pre_fuel post_fuel.
by smt().
qed.

lemma joint_conditional_mu (p : setup * bytes32 -> bool) :
  mu joint p =
    sum (fun a => mu1 dsetup a * mu d32 (fun m => p (a,m))).
proof.
rewrite /joint dprod_dlet dletE.
apply eq_sum => a /=.
have -> : dlet d32 (fun m => dunit (a,m)) =
  dmap d32 (fun m => (a,m)) by rewrite /dmap.
by rewrite dmapE.
qed.

lemma eps_msg_nonnegative : 0%r <= eps_msg.
proof.
by rewrite -(@point_mass witness); apply ge0_mu1.
qed.

lemma joint_pre_hit_bound (pre_fuel : int) :
  0 <= pre_fuel => is_lossless dsetup =>
  mu joint (hit_pred pre_fuel) <=
    mu joint correction_pred + pre_fuel%r * eps_msg.
proof.
move=> fuel_nonneg setup_ll.
rewrite !joint_conditional_mu.
pose H a := mu d32 (fun m => hit_pred pre_fuel (a,m)).
pose C a := mu d32 (fun m => correction_pred (a,m)).
pose e := pre_fuel%r * eps_msg.
have he0 : 0%r <= e by rewrite /e; smt(eps_msg_nonnegative).
have hpoint : forall a, H a <= C a + e.
+ move=> a.
  have h := local_pre_hit_bound (setup_pk a) (setup_sk a)
    (setup_z a) (setup_g a) (setup_initial a) pre_fuel fuel_nonneg.
  by rewrite /H /C /e /hit_pred /correction_pred /=; exact h.
have hC : summable (fun a => mu1 dsetup a * C a).
+ apply summable_mu1_wght => a.
  by rewrite /C; apply mu_bounded.
have hE : summable (fun a => e * mu1 dsetup a).
+ by apply summableZ; apply summable_mu1.
have hU : summable (fun a => mu1 dsetup a * (C a + e)).
+ have -> : (fun a => mu1 dsetup a * (C a + e)) =
      (fun a => mu1 dsetup a * C a + e * mu1 dsetup a)
    by apply fun_ext => a; ring.
  by apply summableD.
have hsum :
    sum (fun a => mu1 dsetup a * H a) <=
    sum (fun a => mu1 dsetup a * (C a + e)).
+ apply ler_sum_pos.
  - move=> a; have ha := ge0_mu1 dsetup a.
    have hb : 0%r <= H a <= 1%r by rewrite /H; apply mu_bounded.
    have hc := hpoint a.
    by smt().
  - exact hU.
have hweight : sum (mu1 dsetup) = 1%r.
+ by move: setup_ll; rewrite /is_lossless /weight muE.
have hsplit :
    sum (fun a => mu1 dsetup a * (C a + e)) =
    sum (fun a => mu1 dsetup a * C a) + e.
+ have -> : (fun a => mu1 dsetup a * (C a + e)) =
      (fun a => mu1 dsetup a * C a + e * mu1 dsetup a)
    by apply fun_ext => a; ring.
  by rewrite sumD // sumZ hweight.
have hfinal :
    sum (fun a => mu1 dsetup a * H a) <=
    sum (fun a => mu1 dsetup a * C a) + e by smt().
rewrite /H /C /e in hfinal.
exact hfinal.
qed.

lemma two_world_advantage_with_correction (pre_fuel post_fuel : int) :
  0 <= pre_fuel => is_lossless dsetup =>
  mu joint (full_pred true pre_fuel post_fuel) -
    mu joint (full_pred false pre_fuel post_fuel) <=
  mu joint (post_pred true pre_fuel post_fuel) -
    mu joint (post_pred false pre_fuel post_fuel) +
    2%r * (mu joint correction_pred + pre_fuel%r * eps_msg).
proof.
move=> fuel_nonneg setup_ll.
have hgap := two_world_advantage_gap pre_fuel post_fuel.
have hhit := joint_pre_hit_bound pre_fuel fuel_nonneg setup_ll.
by smt().
qed.

lemma two_world_advantage_with_correction_reverse
  (pre_fuel post_fuel : int) :
  0 <= pre_fuel => is_lossless dsetup =>
  mu joint (post_pred true pre_fuel post_fuel) -
    mu joint (post_pred false pre_fuel post_fuel) <=
  mu joint (full_pred true pre_fuel post_fuel) -
    mu joint (full_pred false pre_fuel post_fuel) +
    2%r * (mu joint correction_pred + pre_fuel%r * eps_msg).
proof.
move=> fuel_nonneg setup_ll.
have hgap := two_world_advantage_gap_reverse pre_fuel post_fuel.
have hhit := joint_pre_hit_bound pre_fuel fuel_nonneg setup_ll.
by smt().
qed.
