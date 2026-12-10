(* Specialization of the bounded-prefix semantic lemma to the same explicit
   32-byte enumeration used by the V3 FO clone. No cost model is present. *)
require import AllCore List.
require import FO_Bounded_Prefix R1_FO_Explicit.

lemma bounded_explicit_prefix
  (queried : R1_Finite_Bytes32.bytes32 list) :
  size queried <= 2 * cap_q + 2 =>
  uniq queried =>
  head witness
    (filter (fun x => !x \in queried) R1_Enum_Card.explicit32) =
  head witness
    (filter (fun x => !x \in queried)
      (take (2 * cap_q + 3) R1_Enum_Card.explicit32)).
proof.
move => qsize quni.
have esize : 2 * cap_q + 3 <= size R1_Enum_Card.explicit32.
+ have H := R1_Enum_Explicit.explicit32_headroom.
  by rewrite /cap_q; smt().
have euniq : uniq R1_Enum_Card.explicit32.
+ by have [u _] := R1_Enum_Card.explicit32_finite_for.
apply (FO_Bounded_Prefix.bounded_first_missing
  R1_Enum_Card.explicit32 queried (2 * cap_q + 2)).
+ by rewrite /cap_q; smt().
+ by apply esize.
+ by apply qsize.
+ by apply euniq.
+ by apply quni.
qed.
