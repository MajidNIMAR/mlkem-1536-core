require import AllCore Distr R1_MGF_Byte25_Prob
  R1_Byte_Bad_Union.
from JazzEC require import Array256.

lemma signed_coefficient_event_prob &m (j : int)
  (E : int -> bool) :
  0 <= j < 256 =>
  Pr[R1_Byte_Bad_Union.ByteSignedArray.main() @ &m : E res.[j]] =
  mu (dmap R1_MGF_Byte25_Prob.dcoeff_five
    (fun v => R1_MGF_Byte25_Prob.coeff_noise_five v j)) E.
proof.
move=> hj.
have hpr :
  Pr[R1_Byte_Bad_Union.ByteSignedArray.main() @ &m : E res.[j]] =
  Pr[R1_MGF_Byte25_Prob.ByteOne.main() @ &m : E res.[j]]
  by byequiv R1_MGF_Byte25_Prob.signed_seq_one.
rewrite hpr (R1_MGF_Byte25_Prob.byte_one_prob &m
  (fun (a : int Array256.t) => E a.[j])).
have hmu := dmapE R1_MGF_Byte25_Prob.dbyte_five_flat_seq
  (fun v => (R1_MGF_Byte25_Prob.byte_array_five
    (R1_MGF_Byte25_Prob.nest_five v)).[j]) E.
rewrite /(\o) /= in hmu.
rewrite -hmu.
by rewrite (R1_MGF_Byte25_Prob.byte_index_distribution j hj).
qed.
