require import AllCore List.
require import R1_FO_Explicit.

print R1_FO.UU.TT.FinT.enum_spec.
print R1_FO.UU.TT.ge0_qH.
print R1_FO.UU.TT.ge0_qV.
print R1_FO.UU.TT.ge0_qP.
print R1_FO.UU.TT.ge0_qHC.
print R1_FO.UU.ge0_qHT.
print R1_FO.UU.ge0_qHU.
print R1_FO.UU.ge0_qD.
print R1_FO.ge0_qHK.
print R1_FO.UU.TT.FinT.card.
print R1_Enum_Explicit.explicit32_headroom.
print R1_FO.conclusion_fo_mlkem.

(* This closes only the numerical cardinality premise of the generic FO
   theorem for the explicit symbolic enumeration and illustrative cap. *)
lemma fo_cardinal_premise :
  2 * cap_q + 2 < R1_FO.UU.TT.FinT.card - 1.
proof.
rewrite /R1_FO.UU.TT.FinT.card /cap_q.
by apply R1_Enum_Explicit.explicit32_headroom.
qed.

print fo_cardinal_premise.
