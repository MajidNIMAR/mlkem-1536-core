(* Exact mathematical coefficient modulus and negacyclic ring.
   This module does not claim equivalence with the Rust implementation. *)
require import AllCore IntDiv ZModP PolyReduce.

clone import PolyReduce.PolyReduceZp as R1 with
  op Zp.p <- 7681,
  op PolyReduce.n <- 256
  proof Zp.ge2_p by smt()
  proof PolyReduce.gt0_n by smt().

type poly = R1.PolyReduce.polyXnD1.
op add (a b : poly) : poly = R1.PolyReduce.ComRingDflInv.(+) a b.
op mul (a b : poly) : poly = R1.PolyReduce.ComRingDflInv.( * ) a b.
op neg (a : poly) : poly = R1.PolyReduce.ComRingDflInv.([-]) a.
op zero : poly = R1.PolyReduce.ComRingDflInv.zeror.

lemma add_assoc (a b c : poly) : add (add a b) c = add a (add b c).
proof. rewrite /add; by smt(R1.PolyReduce.ComRingDflInv.addrA). qed.

lemma add_comm (a b : poly) : add a b = add b a.
proof. rewrite /add; by smt(R1.PolyReduce.ComRingDflInv.addrC). qed.

lemma cancel_right (a b : poly) : add (add a b) (neg b) = a.
proof.
rewrite /add /neg.
by smt(R1.PolyReduce.ComRingDflInv.addrA
       R1.PolyReduce.ComRingDflInv.addrC
       R1.PolyReduce.ComRingDflInv.addNr
       R1.PolyReduce.ComRingDflInv.add0r).
qed.
