(*
  Exact finite arithmetic of the R1 sampler after obtaining XOF bytes.
  The bytes are parameters: this does not assert any distribution for fixed
  SHAKE128 or SHAKE256. The capped matrix sampler is a mathematical
  comparison program, not the unbounded Rust sampler.
*)
require import AllCore IntDiv List.
from Jasmin require import JWord.
from JazzEC require import Array192.

op q : int = 7681.

(* The R1 matrix sampler discards the three high bits of each LE u16. *)
op candidate (lo hi : W8.t) : int =
  (W8.to_uint lo + 256 * W8.to_uint hi) %% 8192.

lemma candidate_range lo hi : 0 <= candidate lo hi < 8192.
proof. rewrite /candidate; by smt(pmod_small). qed.

op acceptable (x : int) : bool = x < q.
op accepted (xs : int list) : int list = filter acceptable xs.

(* Exactly 512 candidates; the fallback zero row makes this total. *)
op capped_row (xs : int list) : int list =
  if 256 <= size (accepted xs)
  then take 256 (accepted xs)
  else nseq 256 0.

lemma capped_row_success xs :
  256 <= size (accepted xs) =>
  capped_row xs = take 256 (accepted xs).
proof. by move=> h; rewrite /capped_row h. qed.

lemma capped_row_failure xs :
  size (accepted xs) < 256 => capped_row xs = nseq 256 0.
proof. by move=> h; rewrite /capped_row; smt(). qed.

lemma capped_row_size xs : size (capped_row xs) = 256.
proof.
rewrite /capped_row.
case (256 <= size (accepted xs)) => h.
+ by rewrite size_take; smt().
by rewrite size_nseq.
qed.

(* The bit order is least-significant bit first within each byte. *)
op bit_at (bytes : W8.t Array192.t) (k : int) : int =
  (W8.to_uint bytes.[k %/ 8] %/ (2 ^ (k %% 8))) %% 2.

op cbd3_coeff (bytes : W8.t Array192.t) (j : int) : int =
    bit_at bytes (6*j) + bit_at bytes (6*j+1) + bit_at bytes (6*j+2)
  - bit_at bytes (6*j+3) - bit_at bytes (6*j+4) - bit_at bytes (6*j+5).

lemma bit_at_range bytes k : 0 <= k < 1536 => 0 <= bit_at bytes k < 2.
proof. move=> hk; rewrite /bit_at; by smt(pmod_small). qed.

lemma cbd3_coeff_range bytes j :
  0 <= j < 256 => -3 <= cbd3_coeff bytes j <= 3.
proof.
move=> hj.
have h0 := bit_at_range bytes (6*j) _.
+ by smt().
have h1 := bit_at_range bytes (6*j+1) _.
+ by smt().
have h2 := bit_at_range bytes (6*j+2) _.
+ by smt().
have h3 := bit_at_range bytes (6*j+3) _.
+ by smt().
have h4 := bit_at_range bytes (6*j+4) _.
+ by smt().
have h5 := bit_at_range bytes (6*j+5) _.
+ by smt().
by rewrite /cbd3_coeff; smt().
qed.

op cbd3_canonical (bytes : W8.t Array192.t) (j : int) : int =
  (q + cbd3_coeff bytes j) %% q.

lemma cbd3_canonical_range bytes j :
  0 <= j < 256 => 0 <= cbd3_canonical bytes j < q.
proof. move=> hj; rewrite /cbd3_canonical /q; by smt(pmod_small). qed.

lemma cbd3_canonical_exact bytes j :
  0 <= j < 256 =>
  cbd3_canonical bytes j =
    (if cbd3_coeff bytes j < 0 then q + cbd3_coeff bytes j
     else cbd3_coeff bytes j).
proof.
move=> hj.
have hb := cbd3_coeff_range bytes j hj.
rewrite /cbd3_canonical /q.
by smt(pmod_small).
qed.

(* Within a seed, keygen and encryption use the same tagged N role but
   disjoint nonce positions 0..12. Equal seeds intentionally share outputs. *)
op nonce_s (i : int) : int = i.
op nonce_e (i : int) : int = 6 + i.
op nonce_e2 : int = 12.

lemma nonce_ranges i :
  0 <= i < 6 =>
  0 <= nonce_s i < 6 /\ 6 <= nonce_e i < 12 /\ 12 <= nonce_e2 < 13.
proof. rewrite /nonce_s /nonce_e /nonce_e2; by smt(). qed.

lemma nonce_disjoint i j :
  0 <= i < 6 => 0 <= j < 6 =>
  nonce_s i <> nonce_e j /\
  nonce_s i <> nonce_e2 /\
  nonce_e j <> nonce_e2.
proof. rewrite /nonce_s /nonce_e /nonce_e2; by smt(). qed.

op matrix_index (i j : int) : int = 6*i+j.
lemma matrix_index_injective i j i' j' :
  0 <= i < 6 => 0 <= j < 6 =>
  0 <= i' < 6 => 0 <= j' < 6 =>
  matrix_index i j = matrix_index i' j' =>
  i = i' /\ j = j'.
proof. rewrite /matrix_index; by smt(). qed.
