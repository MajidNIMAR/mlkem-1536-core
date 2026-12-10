(* Algebraic R1 PKE skeleton in the exact quotient ring and rank six. *)
require import AllCore R1_Ring.
require Matrix.

clone import Matrix as M6 with
  op size <- 6,
  theory ZR <- R1_Ring.R1.PolyReduce.ComRingDflInv
  proof ge0_size by smt().

type poly = R1_Ring.poly.
type vector = M6.Vector.vector.
type matrix = M6.Matrix.matrix.

op pv_add (x y : vector) : vector = M6.Vector.(+) x y.
op dot (x y : vector) : poly = M6.Vector.dotp x y.
op matvec (a : matrix) (x : vector) : vector = M6.Matrix.( *^ ) a x.
op transpose (a : matrix) : matrix = M6.Matrix.trmx a.

op key_t (a : matrix) (s e : vector) : vector =
  pv_add (matvec a s) e.
op encrypt_u (a : matrix) (r e1 : vector) : vector =
  pv_add (matvec (transpose a) r) e1.
op encrypt_v (t r : vector) (e2 m : poly) : poly =
  R1_Ring.add (R1_Ring.add (dot t r) e2) m.
op decrypt_raw (s u : vector) (v : poly) : poly =
  R1_Ring.add v (R1_Ring.neg (dot s u)).

lemma decrypt_raw_additive (s u : vector) (v err : poly) :
  decrypt_raw s u (R1_Ring.add v err) =
  R1_Ring.add (decrypt_raw s u v) err.
proof.
rewrite /decrypt_raw.
by smt(R1_Ring.add_assoc R1_Ring.add_comm).
qed.

lemma decryption_error_identity
  (a : matrix) (s e r e1 : vector) (e2 m : poly) :
  decrypt_raw s (encrypt_u a r e1)
    (encrypt_v (key_t a s e) r e2 m) =
  R1_Ring.add
    (R1_Ring.add
      (R1_Ring.add m (dot e r)) e2)
    (R1_Ring.neg (dot s e1)).
proof.
rewrite /decrypt_raw /encrypt_v /key_t /encrypt_u /pv_add /dot /matvec /transpose.
by smt(M6.Vector.dotpDl M6.Vector.dotpDr M6.Vector.dotpC
       M6.Matrix.dotp_mulmxv M6.Matrix.mulmxTv
       R1.PolyReduce.ComRingDflInv.addrA
       R1.PolyReduce.ComRingDflInv.addrC
       R1.PolyReduce.ComRingDflInv.addNr
       R1.PolyReduce.ComRingDflInv.add0r).
qed.
