(* Exact collision probability of the two independent ideal 256-bit seeds. *)
require import AllCore Distr R1_PKE_Codec_Semantics R1_Seeded_Correction
  R1_PreChallenge_Hit.

module SeedCollision = {
  proc main() : bool = {
    var sigma, coins : bytes32;
    sigma <$ d32;
    coins <$ d32;
    return sigma = coins;
  }
}.

lemma seed_collision_exact &m :
  Pr[SeedCollision.main() @ &m : res] = R1_PreChallenge_Hit.eps_msg.
proof.
byphoare => //.
proc.
rnd.
rnd.
auto => />.
have hpoint : forall x, mu d32 ((=) x) = R1_PreChallenge_Hit.eps_msg.
+ move=> x.
  rewrite (mu_eq _ _ (pred1 x)) 1:/#.
  exact (R1_PreChallenge_Hit.point_mass x).
have -> : (fun x => mu d32 ((=) x) = R1_PreChallenge_Hit.eps_msg) = predT.
+ by apply fun_ext => x; rewrite hpoint /predT.
by exact R1_FO_Explicit.d32_ll.
qed.
