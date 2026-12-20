#!/bin/sh
# Pinned FO replay with an independently imported R1-size type adapter.
set -eu
scratch_root=$(realpath -m "${C01_WORK_ROOT:?set C01_WORK_ROOT to a scratch directory}")
workdir=$(realpath -m "${1:?pass a fresh child of C01_WORK_ROOT}")
case "$workdir" in
  "$scratch_root"/*) ;;
  *) echo 'work directory must be under C01_WORK_ROOT' >&2; exit 2 ;;
esac
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
kem_here=$(CDPATH= cd -- "$here/../c01_kem_control" && pwd)
sampler_here=$(CDPATH= cd -- "$here/../c01_sampler" && pwd)
if [ -e "$workdir/FO_MLKEM-v3.log" ]; then
  echo 'replay logs already exist; choose a fresh work directory to preserve them' >&2
  exit 2
fi
sh "$here/bootstrap.sh" "$workdir"
export C01_WORKDIR="$workdir"
export PATH="$workdir/cvc5-extract/cvc5-Linux-x86_64-static/bin:$workdir/z3-extract/z3-4.13.4-x64-glibc-2.35/bin:$PATH"

for name in R1_Finite_Bytes32 R1_Enum_Card R1_Enum_Bound R1_Enum_Explicit R1_FO_Explicit Audit_R1_FO_Explicit R1_Ring R1_PKE_Algebra R1_PKE_Semantics R1_FO_Semantic_Adapter Audit_R1_PKE_FO R1_PreChallenge_Hit Audit_R1_PreChallenge_Hit; do
  cp "$here/$name.ec" "$workdir/formosa-libjade/proofs/mlkem/security/$name.ec"
  cmp "$here/$name.ec" "$workdir/formosa-libjade/proofs/mlkem/security/$name.ec"
done
for name in FO_Bounded_Prefix FO_Bounded_Explicit Audit_FO_Bounded_Explicit R1_Enum_Index Audit_R1_Enum_Index R1_ByteCodec R1_RingCodec R1_VectorCodec R1_Quantize R1_PolyCompression R1_MessageCodec R1_PKE_Codec_Semantics R1_FO_Codec_Adapter Audit_R1_Codec_FO R1_Two_Stage_Trace Audit_R1_Two_Stage_Trace R1_FO_Prephase_Envelope R1_FO_Prephase_Budget R1_FO_KEM_Operations Audit_R1_FO_KEM_Operations R1_FO_CCA_Game_Binding Audit_R1_FO_CCA_Game_Binding R1_Eager_CCA_Direct Audit_R1_Eager_CCA_Direct R1_Source_Prephase_AFree Test_AFree_Application Audit_R1_Source_Prephase_AFree R1_Source_Bad Audit_R1_Source_Bad R1_Bad_Bridge Audit_R1_Bad_Bridge R1_Source_PreHit_Pointwise Audit_R1_Source_PreHit_Pointwise R1_Source_PreHit_Game R1_Source_PreHit_FullBound Audit_R1_Source_PreHit_FullBound R1_Bad_Event Audit_R1_Bad_Event R1_Correction_Marginal Audit_R1_Correction_Marginal R1_PreHit_Bridge Audit_R1_PreHit_Bridge R1_Post_Phase_Invariant Audit_R1_Post_Phase_Invariant R1_Post_Phase_Lossless Audit_R1_Post_Phase_Lossless R1_Post_Suffix_Bridge_Direct Audit_R1_Post_Suffix_Bridge_Direct; do
  cp "$here/$name.ec" "$workdir/formosa-libjade/proofs/mlkem/security/$name.ec"
  cmp "$here/$name.ec" "$workdir/formosa-libjade/proofs/mlkem/security/$name.ec"
done
for name in R1_Source_Composition_Partial R1_Source_Composition_Full Audit_R1_Source_Composition_Full R1_Arbitrary_KG_Ideal_Noise Audit_R1_Arbitrary_KG_Ideal_Noise; do
  cp "$here/$name.ec" "$workdir/formosa-libjade/proofs/mlkem/security/$name.ec"
  cmp "$here/$name.ec" "$workdir/formosa-libjade/proofs/mlkem/security/$name.ec"
done
for name in R1_Cross_Clone_CCA Audit_R1_Cross_Clone_CCA R1_Source_To_FO_K Audit_R1_Source_To_FO_K R1_Codec_Prephase_Budget Audit_R1_Codec_Prephase_Budget R1_Source_FO_Composition R1_Source_FO_FullBound Audit_R1_Source_FO_FullBound R1_FO_Phase_Contracts Audit_R1_FO_Phase_Contracts R1_Seeded_Correction Audit_R1_Seeded_Correction R1_Seed_Collision Audit_R1_Seed_Collision R1_Seeded_Collision_Link Audit_R1_Seeded_Collision_Link; do
  cp "$here/$name.ec" "$workdir/formosa-libjade/proofs/mlkem/security/$name.ec"
  cmp "$here/$name.ec" "$workdir/formosa-libjade/proofs/mlkem/security/$name.ec"
done
for name in R1_KEM_Control Audit_R1_KEM_Control; do
  cp "$kem_here/$name.ec" "$workdir/formosa-libjade/proofs/mlkem/security/$name.ec"
  cmp "$kem_here/$name.ec" "$workdir/formosa-libjade/proofs/mlkem/security/$name.ec"
done
for name in R1_Sampler_Core R1_Matrix_Cap R1_Noise_Adapter Audit_R1_Sampler R1_PKE_Sampler_Semantics R1_FO_Sampler_Adapter Audit_R1_Sampler_FO; do
  cp "$sampler_here/$name.ec" "$workdir/formosa-libjade/proofs/mlkem/security/$name.ec"
  cmp "$sampler_here/$name.ec" "$workdir/formosa-libjade/proofs/mlkem/security/$name.ec"
done
for name in R1_Noise_Only_Deterministic Audit_R1_Noise_Only_Deterministic R1_Decode_Safety Audit_R1_Decode_Safety; do
  cp "$here/$name.ec" "$workdir/formosa-libjade/proofs/mlkem/security/$name.ec"
  cmp "$here/$name.ec" "$workdir/formosa-libjade/proofs/mlkem/security/$name.ec"
done
for name in R1_Signed_Noise_Bridge Audit_R1_Signed_Noise_Bridge R1_Compression_Delta Audit_R1_Compression_Delta R1_Arbitrary_Key_Noise Audit_R1_Arbitrary_Key_Noise R1_Honest_Keypair_Noise Audit_R1_Honest_Keypair_Noise R1_Arbitrary_Noise_Bound Audit_R1_Arbitrary_Noise_Bound R1_Bad_Noise_Exists Audit_R1_Bad_Noise_Exists R1_Convolution_Base R1_Convolution_Noise R1_Convolution_CBD Audit_R1_Convolution R1_Ideal_N_Bad_Law Audit_R1_Ideal_N_Bad_Law R1_Correction_Bad_Marginal R1_Correction_FO_Four R1_FunRO_FirstGet_Marginal Audit_R1_Correction_Bad_Marginal R1_Honest_Bad_Conditional Audit_R1_Honest_Bad_Conditional R1_CBD_Bad_Transfer Audit_R1_CBD_Bad_Transfer R1_CBD_Bad_Probability Audit_R1_CBD_Bad_Probability R1_CBD_Bad_Five_Draw_Law Audit_R1_CBD_Bad_Five_Draw_Law R1_FO_Bad_Ideal_Gap Audit_R1_FO_Bad_Ideal_Gap R1_FO_Actual_Law Audit_R1_FO_Actual_Law R1_Honest_Context_Law R1_Honest_Bad_Exact_Law Audit_R1_Honest_Bad_Exact_Law R1_FO_Actual_Ideal_Gap Audit_R1_FO_Actual_Ideal_Gap R1_N25_PRG_Game Audit_R1_N25_PRG_Game R1_N_Lazy_Eager Audit_R1_N_Lazy_Eager R1_N25_Lazy_Instance Audit_R1_N25_Lazy_Instance R1_Independent_Corr_Bad Audit_R1_Independent_Corr_Bad R1_Source_FO_Bad_Composed Audit_R1_Source_FO_Bad_Composed R1_Source_FO_Ideal_Certificate Audit_R1_Source_FO_Ideal_Certificate R1_Source_FO_Tail_Certificate Audit_R1_Source_FO_Tail_Certificate; do
  cp "$here/$name.ec" "$workdir/formosa-libjade/proofs/mlkem/security/$name.ec"
  cmp "$here/$name.ec" "$workdir/formosa-libjade/proofs/mlkem/security/$name.ec"
done
for name in R1_Bad_Union Audit_R1_Bad_Union R1_Byte_Bad_Union Audit_R1_Byte_Bad_Union R1_N25_Projection Audit_R1_N25_Projection R1_Source_FO_Coeff_Certificate Audit_R1_Source_FO_Coeff_Certificate; do
  cp "$here/$name.ec" "$workdir/formosa-libjade/proofs/mlkem/security/$name.ec"
  cmp "$here/$name.ec" "$workdir/formosa-libjade/proofs/mlkem/security/$name.ec"
done
for name in R1_N25_Joint_List Audit_R1_N25_Joint_List R1_N25_Calendar_Law Audit_R1_N25_Calendar_Law R1_N25_Joint_Game Audit_R1_N25_Joint_Game R1_N25_DList_Packing Audit_R1_N25_DList_Packing R1_N25_Total_Ideal Audit_R1_N25_Total_Ideal R1_N25_Typed_Bridge Audit_R1_N25_Typed_Bridge R1_CBD_IID_BitGroups Audit_R1_CBD_IID_BitGroups R1_CBD_Sampler_Bridge Audit_R1_CBD_Sampler_Bridge R1_Convolution_Pairing Audit_R1_Convolution_Pairing R1_MGF_Markov Audit_R1_MGF_Markov R1_MGF_Sign Audit_R1_MGF_Sign R1_MGF_Factor Audit_R1_MGF_Factor R1_MGF_Recurrence Audit_R1_MGF_Recurrence R1_MGF_Abstract_3072 Audit_R1_MGF_Abstract_3072 R1_MGF_Pairing Audit_R1_MGF_Pairing R1_MGF_Zip Audit_R1_MGF_Zip R1_MGF_Product_Sign Audit_R1_MGF_Product_Sign R1_Hash_PKE_Clone Audit_R1_Hash_PKE_Clone R1_CPA_Cross_Clone Audit_R1_CPA_Cross_Clone R1_CPA_FO_Instantiate Audit_R1_CPA_FO_Instantiate; do
  cp "$here/$name.ec" "$workdir/formosa-libjade/proofs/mlkem/security/$name.ec"
  cmp "$here/$name.ec" "$workdir/formosa-libjade/proofs/mlkem/security/$name.ec"
done
for name in R1_N25_Ideal25_Final Audit_R1_N25_Ideal25_Final; do
  cp "$here/$name.ec" "$workdir/formosa-libjade/proofs/mlkem/security/$name.ec"
  cmp "$here/$name.ec" "$workdir/formosa-libjade/proofs/mlkem/security/$name.ec"
done
for name in R1_MGF_Signed_List Audit_R1_MGF_Signed_List R1_MGF_Signed_Conv Audit_R1_MGF_Signed_Conv R1_MGF_Signed_Pair Audit_R1_MGF_Signed_Pair R1_MGF_Pair_Array Audit_R1_MGF_Pair_Array R1_MGF_Outer12 Audit_R1_MGF_Outer12 R1_MGF_Byte25 Audit_R1_MGF_Byte25 R1_MGF_Eval12 Audit_R1_MGF_Eval12 R1_Product5_Algebra R1_MGF_Byte25_Prob Audit_R1_MGF_Byte25_Prob R1_MGF_Byte25_Event Audit_R1_MGF_Byte25_Event R1_MGF_Five_Law Audit_R1_MGF_Five_Law R1_MGF_Atomic_CBD Audit_R1_MGF_Atomic_CBD R1_MGF_Atomic_Product Audit_R1_MGF_Atomic_Product R1_MGF_Rational_Tail Audit_R1_MGF_Rational_Tail R1_MGF_Symmetric_Moment Audit_R1_MGF_Symmetric_Moment R1_CPA_FO_Coeff_Instantiate Audit_R1_CPA_FO_Coeff_Instantiate; do
  cp "$here/$name.ec" "$workdir/formosa-libjade/proofs/mlkem/security/$name.ec"
  cmp "$here/$name.ec" "$workdir/formosa-libjade/proofs/mlkem/security/$name.ec"
done
for name in R1_MGF_Ideal_Correction Audit_R1_MGF_Ideal_Correction; do
  cp "$here/$name.ec" "$workdir/formosa-libjade/proofs/mlkem/security/$name.ec"
  cmp "$here/$name.ec" "$workdir/formosa-libjade/proofs/mlkem/security/$name.ec"
done
for name in R1_Real_Factor256 R1_Source_FO_MGF_Certificate R1_CPA_FO_MGF_Instantiate Audit_R1_Source_FO_MGF_Certificate; do
  cp "$here/$name.ec" "$workdir/formosa-libjade/proofs/mlkem/security/$name.ec"
  cmp "$here/$name.ec" "$workdir/formosa-libjade/proofs/mlkem/security/$name.ec"
done
for name in R1_N25_Hybrid_Games Audit_R1_N25_Hybrid_Games; do
  cp "$here/$name.ec" "$workdir/formosa-libjade/proofs/mlkem/security/$name.ec"
  cmp "$here/$name.ec" "$workdir/formosa-libjade/proofs/mlkem/security/$name.ec"
done
for name in R1_MGF_Rational_Internal Audit_R1_MGF_Rational_Internal; do
  cp "$here/$name.ec" "$workdir/formosa-libjade/proofs/mlkem/security/$name.ec"
  cmp "$here/$name.ec" "$workdir/formosa-libjade/proofs/mlkem/security/$name.ec"
done
for name in R1_Source_FO_Three_Primitive Audit_R1_Source_FO_Three_Primitive; do
  cp "$here/$name.ec" "$workdir/formosa-libjade/proofs/mlkem/security/$name.ec"
  cmp "$here/$name.ec" "$workdir/formosa-libjade/proofs/mlkem/security/$name.ec"
done
for name in R1_MGF_Ideal_Dyadic300 Audit_R1_MGF_Ideal_Dyadic300; do
  cp "$here/$name.ec" "$workdir/formosa-libjade/proofs/mlkem/security/$name.ec"
  cmp "$here/$name.ec" "$workdir/formosa-libjade/proofs/mlkem/security/$name.ec"
done
for name in R1_Source_FO_Dyadic300 Audit_R1_Source_FO_Dyadic300; do
  cp "$here/$name.ec" "$workdir/formosa-libjade/proofs/mlkem/security/$name.ec"
  cmp "$here/$name.ec" "$workdir/formosa-libjade/proofs/mlkem/security/$name.ec"
done
for name in R1_Duman_Delta_Conditional Audit_R1_Duman_Delta_Conditional; do
  cp "$here/$name.ec" "$workdir/formosa-libjade/proofs/mlkem/security/$name.ec"
  cmp "$here/$name.ec" "$workdir/formosa-libjade/proofs/mlkem/security/$name.ec"
done
for name in R1_Duman_Finite_Selector Audit_R1_Duman_Finite_Selector; do
  cp "$here/$name.ec" "$workdir/formosa-libjade/proofs/mlkem/security/$name.ec"
  cmp "$here/$name.ec" "$workdir/formosa-libjade/proofs/mlkem/security/$name.ec"
done
for name in R1_Duman_Delta_Expectation Audit_R1_Duman_Delta_Expectation; do
  cp "$here/$name.ec" "$workdir/formosa-libjade/proofs/mlkem/security/$name.ec"
  cmp "$here/$name.ec" "$workdir/formosa-libjade/proofs/mlkem/security/$name.ec"
done

if find "$workdir/formosa-libjade/proofs" -name '*.eco' -print | grep -q .; then
  echo 'unverified .eco cache present' >&2; exit 1
fi

sh "$here/run-why3.sh" config detect -C "$workdir/why3.conf" > "$workdir/why3-detect-v3.log" 2>&1
cd "$workdir/formosa-libjade/proofs/mlkem"
for name in FO_MLKEM R1_Finite_Bytes32 R1_Enum_Card R1_Enum_Bound R1_Enum_Explicit R1_FO_Explicit Audit_R1_FO_Explicit; do
  sh "$here/run-easycrypt.sh" compile -why3 "$workdir/why3.conf" -no-eco "security/$name.ec" > "$workdir/$name-v3.log" 2>&1 || {
    tail -n 25 "$workdir/$name-v3.log" >&2
    exit 1
  }
  if grep -q '\[critical\]' "$workdir/$name-v3.log"; then
    echo "critical diagnostic: $name" >&2; exit 1
  fi
  echo "PASS $name"
done
audit="$workdir/Audit_R1_FO_Explicit-v3.log"
for name in enum_spec ge0_qH ge0_qV ge0_qP ge0_qHC ge0_qHT ge0_qHU ge0_qD ge0_qHK conclusion_fo_mlkem fo_cardinal_premise; do
  grep -q "^lemma $name:" "$audit" || { echo "missing lemma: $name" >&2; exit 1; }
done
if grep -q '^axiom ' "$audit"; then
  echo 'unexpected axiom in printed clone audit' >&2; exit 1
fi
if find "$workdir/formosa-libjade/proofs" -name '*.eco' -print | grep -q .; then
  echo 'unexpected .eco cache after replay' >&2; exit 1
fi
echo 'PASS explicit enumeration FO clone and cardinality premise'

for name in FO_Bounded_Prefix FO_Bounded_Explicit Audit_FO_Bounded_Explicit R1_Enum_Index Audit_R1_Enum_Index; do
  sh "$here/run-easycrypt.sh" compile -why3 "$workdir/why3.conf" -no-eco "security/$name.ec" > "$workdir/$name-enum.log" 2>&1 || {
    tail -n 25 "$workdir/$name-enum.log" >&2
    exit 1
  }
  if grep -q '\[critical\]' "$workdir/$name-enum.log"; then
    echo "critical diagnostic: $name" >&2; exit 1
  fi
  echo "PASS $name"
done
grep -q '^lemma bounded_explicit_prefix' "$workdir/Audit_FO_Bounded_Explicit-enum.log"
for name in nth_allpairs_block nth_alltuples_digit_step index_run_correct nth_explicit32_index_run nth_explicit32_prefix index_run_size; do
  grep -Eq "^lemma ${name}([[:space:]]|:)" "$workdir/Audit_R1_Enum_Index-enum.log" || { echo "missing lemma: $name" >&2; exit 1; }
done
if grep -q '^axiom ' "$workdir/Audit_R1_Enum_Index-enum.log"; then
  echo 'unexpected axiom in index audit' >&2; exit 1
fi
python3 "$here/prefix_control.py" > "$workdir/prefix-control.log"
echo 'PASS bounded explicit prefix and direct indexed generation'

for name in R1_Ring R1_PKE_Algebra R1_PKE_Semantics R1_FO_Semantic_Adapter Audit_R1_PKE_FO; do
  sh "$here/run-easycrypt.sh" compile -why3 "$workdir/why3.conf" -no-eco "security/$name.ec" > "$workdir/$name-pke.log" 2>&1 || {
    tail -n 25 "$workdir/$name-pke.log" >&2
    exit 1
  }
  if grep -q '\[critical\]' "$workdir/$name-pke.log"; then
    echo "critical diagnostic: $name" >&2; exit 1
  fi
  echo "PASS $name"
done
pke_audit="$workdir/Audit_R1_PKE_FO-pke.log"
for name in cancel_right decryption_error_identity compression_delta_identity explicit32_card fo_cardinal_premise conclusion_fo_mlkem; do
  grep -q "^lemma $name:" "$pke_audit" || { echo "missing lemma: $name" >&2; exit 1; }
done
for name in kg_total enc_total decrypt_total; do
  grep -q "^op $name " "$pke_audit" || { echo "missing defined PKE operator: $name" >&2; exit 1; }
done
if grep -q '^axiom ' "$pke_audit"; then
  echo 'unexpected axiom in printed PKE audit' >&2; exit 1
fi
if find "$workdir/formosa-libjade/proofs" -name '*.eco' -print | grep -q .; then
  echo 'unexpected .eco cache after PKE replay' >&2; exit 1
fi
echo 'PASS conditional R1 PKE algebra and FO import audit'

for name in R1_ByteCodec R1_RingCodec R1_VectorCodec R1_Quantize R1_PolyCompression R1_MessageCodec R1_PKE_Codec_Semantics R1_FO_Codec_Adapter Audit_R1_Codec_FO; do
  sh "$here/run-easycrypt.sh" compile -why3 "$workdir/why3.conf" -no-eco "security/$name.ec" > "$workdir/$name-codec.log" 2>&1 || {
    tail -n 25 "$workdir/$name-codec.log" >&2
    exit 1
  }
  if grep -q '\[critical\]' "$workdir/$name-codec.log"; then
    echo "critical diagnostic: $name" >&2; exit 1
  fi
  echo "PASS $name"
done
codec_audit="$workdir/Audit_R1_Codec_FO-codec.log"
for name in encode13_decode13_coefficients decode_poly_encode_poly decode_vector_encode_vector residual5_bound residual5_attained coefficient_residual5_bound recover_message_message_poly bit_decision_with_exact_rounding fo_cardinal_premise conclusion_fo_mlkem; do
  grep -q "^lemma $name:" "$codec_audit" || { echo "missing lemma: $name" >&2; exit 1; }
done
if grep -q '^axiom ' "$codec_audit"; then
  echo 'unexpected axiom in codec audit' >&2; exit 1
fi
echo 'PASS defined R1 codecs and conditional FO import'

for name in R1_KEM_Control Audit_R1_KEM_Control; do
  sh "$here/run-easycrypt.sh" compile -why3 "$workdir/why3.conf" -no-eco "security/$name.ec" > "$workdir/$name-kem.log" 2>&1 || {
    tail -n 25 "$workdir/$name-kem.log" >&2
    exit 1
  }
  if grep -q '\[critical\]' "$workdir/$name-kem.log"; then
    echo "critical diagnostic: $name" >&2; exit 1
  fi
  echo "PASS $name"
done
grep -q '^lemma independent_noncanonical_rejection:' "$workdir/Audit_R1_KEM_Control-kem.log"
if grep -q '^axiom ' "$workdir/Audit_R1_KEM_Control-kem.log"; then
  echo 'unexpected axiom in KEM audit' >&2; exit 1
fi
echo 'PASS conditional R1 KEM control model and import audit'

for name in R1_Sampler_Core R1_Matrix_Cap R1_Noise_Adapter Audit_R1_Sampler R1_PKE_Sampler_Semantics R1_FO_Sampler_Adapter Audit_R1_Sampler_FO; do
  sh "$here/run-easycrypt.sh" compile -why3 "$workdir/why3.conf" -no-eco "security/$name.ec" > "$workdir/$name-sampler.log" 2>&1 || {
    tail -n 25 "$workdir/$name-sampler.log" >&2
    exit 1
  }
  if grep -q '\[critical\]' "$workdir/$name-sampler.log"; then
    echo "critical diagnostic: $name" >&2; exit 1
  fi
  echo "PASS $name"
done
sampler_audit="$workdir/Audit_R1_Sampler-sampler.log"
for name in candidate_range capped_row_size cbd3_coeff_range cbd3_canonical_exact nonce_disjoint matrix_index_injective capped_matrix_row_size capped_row_matches_first_accepted noise_poly_coefficient keygen_nonce_schedule independent_capped_size independent_noise_range; do
  grep -q "^lemma $name:" "$sampler_audit" || { echo "missing lemma: $name" >&2; exit 1; }
done
grep -q '^op noise_poly ' "$workdir/Audit_R1_Sampler_FO-sampler.log"
grep -q '^lemma conclusion_fo_mlkem:' "$workdir/Audit_R1_Sampler_FO-sampler.log"
grep -q '^lemma sampler_fo_loaded:' "$workdir/Audit_R1_Sampler_FO-sampler.log"
if grep -q '^axiom ' "$sampler_audit" "$workdir/Audit_R1_Sampler_FO-sampler.log"; then
  echo 'unexpected axiom in sampler audit' >&2; exit 1
fi
python3 "$sampler_here/sampler_control.py" --verify > "$workdir/sampler-control.log"
if find "$workdir/formosa-libjade/proofs" -name '*.eco' -print | grep -q .; then
  echo 'unexpected .eco cache after sampler replay' >&2; exit 1
fi
echo 'PASS bounded sampler, defined CBD conversion and conditional FO clone'

for name in R1_PreChallenge_Hit Audit_R1_PreChallenge_Hit; do
  sh "$here/run-easycrypt.sh" compile -why3 "$workdir/why3.conf" -no-eco "security/$name.ec" > "$workdir/$name.log" 2>&1 || {
    tail -n 25 "$workdir/$name.log" >&2
    exit 1
  }
  if grep -q '\[critical\]' "$workdir/$name.log"; then
    echo "critical diagnostic: $name" >&2; exit 1
  fi
  echo "PASS $name"
done
hit_audit="$workdir/Audit_R1_PreChallenge_Hit.log"
for name in eps_msg_exact point_mass list_message_bound good_hit_implies_message_in_decryptions good_prechallenge_hit_bound prechallenge_hit_bound_with_correction independent_hit_bound; do
  grep -q "^lemma $name:" "$hit_audit" || { echo "missing lemma: $name" >&2; exit 1; }
done
if grep -q '^axiom ' "$hit_audit"; then
  echo 'unexpected axiom in printed prechallenge audit' >&2; exit 1
fi
if find "$workdir/formosa-libjade/proofs" -name '*.eco' -print | grep -q .; then
  echo 'unexpected .eco cache after prechallenge replay' >&2; exit 1
fi
echo 'PASS conditional prechallenge hit and FO import audit'

for name in R1_Two_Stage_Trace Audit_R1_Two_Stage_Trace R1_FO_Prephase_Envelope R1_FO_Prephase_Budget; do
  sh "$here/run-easycrypt.sh" compile -why3 "$workdir/why3.conf" -no-eco "security/$name.ec" > "$workdir/$name-two-stage.log" 2>&1 || {
    tail -n 25 "$workdir/$name-two-stage.log" >&2
    exit 1
  }
  if grep -q '\[critical\]' "$workdir/$name-two-stage.log"; then
    echo "critical diagnostic: $name" >&2; exit 1
  fi
  echo "PASS $name"
done
two_stage_audit="$workdir/Audit_R1_Two_Stage_Trace-two-stage.log"
for name in independent_two_world_statement independent_reverse_statement two_world_advantage_with_correction two_world_advantage_with_correction_reverse; do
  grep -q "^lemma $name:" "$two_stage_audit" || { echo "missing lemma: $name" >&2; exit 1; }
done
if grep -q '^axiom ' "$two_stage_audit"; then
  echo 'unexpected axiom in two-stage audit' >&2; exit 1
fi
if find "$workdir/formosa-libjade/proofs" -name '*.eco' -print | grep -q .; then
  echo 'unexpected .eco cache after replay' >&2; exit 1
fi
echo 'PASS abstract two-stage trace gap and typed envelope with conditional budget; concrete C01 remains open'

for name in R1_FO_KEM_Operations Audit_R1_FO_KEM_Operations; do
  sh "$here/run-easycrypt.sh" compile -why3 "$workdir/why3.conf" -no-eco "security/$name.ec" > "$workdir/$name-ops.log" 2>&1 || {
    tail -n 25 "$workdir/$name-ops.log" >&2
    exit 1
  }
  if grep -q '\[critical\]' "$workdir/$name-ops.log"; then
    echo "critical diagnostic: $name" >&2; exit 1
  fi
  echo "PASS $name"
done
ops_audit="$workdir/Audit_R1_FO_KEM_Operations-ops.log"
for name in fo_r1_kg fo_r1_enc fo_r1_dec; do
  grep -q "^lemma $name:" "$ops_audit" || {
    echo "missing scoped operation lemma: $name" >&2
    exit 1
  }
done
if grep -q '^axiom ' "$ops_audit"; then
  echo 'unexpected axiom in operation audit' >&2; exit 1
fi
if find "$workdir/formosa-libjade/proofs" -name '*.eco' -print | grep -q .; then
  echo 'unexpected .eco cache after operation replay' >&2; exit 1
fi
echo 'PASS scoped R1 KeyGen/Encaps/Decaps equivalences; concrete C01 remains open'

for name in R1_FO_CCA_Game_Binding Audit_R1_FO_CCA_Game_Binding; do
  sh "$here/run-easycrypt.sh" compile -why3 "$workdir/why3.conf" -no-eco "security/$name.ec" > "$workdir/$name-cca.log" 2>&1 || {
    tail -n 25 "$workdir/$name-cca.log" >&2
    exit 1
  }
  if grep -q '\[critical\]' "$workdir/$name-cca.log"; then
    echo "critical diagnostic: $name" >&2; exit 1
  fi
  echo "PASS $name"
done
cca_audit="$workdir/Audit_R1_FO_CCA_Game_Binding-cca.log"
grep -q '^lemma fo_r1_cca:' "$cca_audit" || {
  echo 'missing scoped whole-game lemma' >&2; exit 1
}
if grep -q '^axiom ' "$cca_audit"; then
  echo 'unexpected axiom in whole-game audit' >&2; exit 1
fi
if find "$workdir/formosa-libjade/proofs" -name '*.eco' -print | grep -q .; then
  echo 'unexpected .eco cache after whole-game replay' >&2; exit 1
fi
echo 'PASS mathematical R1/FO CCA.main equality under two operator identities; concrete C01 remains open'

for name in R1_Eager_CCA_Direct Audit_R1_Eager_CCA_Direct; do
  sh "$here/run-easycrypt.sh" compile -why3 "$workdir/why3.conf" -no-eco "security/$name.ec" > "$workdir/$name-eager.log" 2>&1 || {
    tail -n 25 "$workdir/$name-eager.log" >&2
    exit 1
  }
  if grep -q '\[critical\]' "$workdir/$name-eager.log"; then
    echo "critical diagnostic: $name" >&2; exit 1
  fi
  echo "PASS $name"
done
eager_audit="$workdir/Audit_R1_Eager_CCA_Direct-eager.log"
for name in cca_double_init_lazy cca_mainD_eager cca_lazy_to_total_g; do
  grep -q "^lemma $name:" "$eager_audit" || {
    echo "missing scoped eager CCA lemma: $name" >&2
    exit 1
  }
done
if grep -q '^axiom ' "$eager_audit"; then
  echo 'unexpected axiom in eager CCA audit' >&2; exit 1
fi
if find "$workdir/formosa-libjade/proofs" -name '*.eco' -print | grep -q .; then
  echo 'unexpected .eco cache after eager CCA replay' >&2; exit 1
fi
echo 'PASS semantic lazy-to-total G coupling for post-challenge CCA game; no table cost or concrete C01 claim'

for name in R1_Source_Prephase_AFree Test_AFree_Application Audit_R1_Source_Prephase_AFree; do
  sh "$here/run-easycrypt.sh" compile -why3 "$workdir/why3.conf" -no-eco "security/$name.ec" > "$workdir/$name-prephase.log" 2>&1 || {
    tail -n 25 "$workdir/$name-prephase.log" >&2
    exit 1
  }
  if grep -q '\[critical\]' "$workdir/$name-prephase.log"; then
    echo "critical diagnostic: $name" >&2; exit 1
  fi
  echo "PASS $name"
done
prephase_audit="$workdir/Audit_R1_Source_Prephase_AFree-prephase.log"
for name in full_post_unblocked source_post_blocked total_double_init source_to_blocked full_source_gap_identity; do
  grep -q "^lemma $name:" "$prephase_audit" || {
    echo "missing scoped source-prephase lemma: $name" >&2; exit 1
  }
done
if grep -q '^axiom ' "$prephase_audit"; then
  echo 'unexpected axiom in source-prephase audit' >&2; exit 1
fi
if find "$workdir/formosa-libjade/proofs" -name '*.eco' -print | grep -q .; then
  echo 'unexpected .eco cache after source-prephase replay' >&2; exit 1
fi
echo 'PASS source-game prephase identities and external abstract-adversary application; event gap and concrete C01 remain open'

for name in R1_Source_Bad Audit_R1_Source_Bad R1_Bad_Bridge Audit_R1_Bad_Bridge; do
  sh "$here/run-easycrypt.sh" compile -why3 "$workdir/why3.conf" -no-eco "security/$name.ec" > "$workdir/$name-bad.log" 2>&1 || {
    tail -n 25 "$workdir/$name-bad.log" >&2
    exit 1
  }
  if grep -q '\[critical\]' "$workdir/$name-bad.log"; then
    echo "critical diagnostic: $name" >&2; exit 1
  fi
  echo "PASS $name"
done
grep -q '^lemma main_gap:' "$workdir/Audit_R1_Source_Bad-bad.log" || {
  echo 'missing source bad-event game lemma' >&2; exit 1
}
grep -q '^lemma source_gap_bound:' "$workdir/Audit_R1_Bad_Bridge-bad.log" || {
  echo 'missing composed source-game gap lemma' >&2; exit 1
}
if grep -q '^axiom ' "$workdir/Audit_R1_Source_Bad-bad.log" "$workdir/Audit_R1_Bad_Bridge-bad.log"; then
  echo 'unexpected axiom in bad-event game audit' >&2; exit 1
fi
if find "$workdir/formosa-libjade/proofs" -name '*.eco' -print | grep -q .; then
  echo 'unexpected .eco cache after bad-event game replay' >&2; exit 1
fi
echo 'PASS source CCA game gap under explicit termination premise; event and concrete C01 remain open'

for name in R1_Source_PreHit_Pointwise Audit_R1_Source_PreHit_Pointwise R1_Source_PreHit_Game R1_Source_PreHit_FullBound Audit_R1_Source_PreHit_FullBound; do
  log="$workdir/$name-prehit.log"
  if grep -Eq '^[[:space:]]*axiom[[:space:]]' "$here/$name.ec"; then
    echo "unexpected axiom declaration: $name" >&2; exit 1
  fi
  sh "$here/run-easycrypt.sh" compile -why3 "$workdir/why3.conf" -no-eco "security/$name.ec" > "$log" 2>&1 || {
    tail -n 25 "$log" >&2
    exit 1
  }
  grep -q '100.0%' "$log" || { echo "incomplete proof: $name" >&2; exit 1; }
  if grep -Eiq '\[critical\]|no object' "$log"; then
    echo "proof or audit diagnostic: $name" >&2; exit 1
  fi
  echo "PASS $name"
done

pointwise_audit="$workdir/Audit_R1_Source_PreHit_Pointwise-prehit.log"
fullbound_audit="$workdir/Audit_R1_Source_PreHit_FullBound-prehit.log"
for name in r1_point_mass r1_list_message_bound r1_good_hit_message_in_decodings r1_prechallenge_hit_bound r1_guarded_decoded_bound; do
  grep -q "^lemma $name:" "$pointwise_audit" || {
    echo "missing pointwise lemma: $name" >&2; exit 1
  }
done
for name in pre_game_query_cap r1_good_hit_source_bound r1_hit_with_overflow_bound; do
  grep -q "^lemma $name:" "$fullbound_audit" || {
    echo "missing source-game lemma: $name" >&2; exit 1
  }
done
if grep -q '^axiom ' "$pointwise_audit" "$fullbound_audit"; then
  echo 'unexpected axiom in prechallenge-hit audit' >&2; exit 1
fi
if find "$workdir/formosa-libjade/proofs" -name '*.eco' -print | grep -q .; then
  echo 'unexpected .eco cache after prechallenge-hit replay' >&2; exit 1
fi
echo 'PASS instrumented source prechallenge-hit bound under total ideal G; concrete C01 remains open'

for name in R1_Bad_Event Audit_R1_Bad_Event R1_Correction_Marginal Audit_R1_Correction_Marginal R1_PreHit_Bridge Audit_R1_PreHit_Bridge R1_Post_Phase_Invariant Audit_R1_Post_Phase_Invariant R1_Post_Phase_Lossless Audit_R1_Post_Phase_Lossless R1_Post_Suffix_Bridge_Direct Audit_R1_Post_Suffix_Bridge_Direct; do
  log="$workdir/$name-source-bridge.log"
  if grep -Eq '^[[:space:]]*(axiom|admit|abort)[[:space:]]' "$here/$name.ec"; then
    echo "unexpected proof bypass declaration: $name" >&2; exit 1
  fi
  sh "$here/run-easycrypt.sh" compile -why3 "$workdir/why3.conf" -no-eco "security/$name.ec" > "$log" 2>&1 || {
    tail -n 25 "$log" >&2
    exit 1
  }
  grep -q '100.0%' "$log" || { echo "incomplete proof: $name" >&2; exit 1; }
  if grep -Eiq '\[critical\]|no object' "$log"; then
    echo "proof or audit diagnostic: $name" >&2; exit 1
  fi
  echo "PASS $name"
done
grep -q '^lemma bad_event_equality:' "$workdir/Audit_R1_Bad_Event-source-bridge.log"
grep -q '^lemma corr_marginal:' "$workdir/Audit_R1_Correction_Marginal-source-bridge.log"
for name in early_late_eq u_log_oracle_pre u_preonly_early; do
  grep -q "^lemma $name:" "$workdir/Audit_R1_PreHit_Bridge-source-bridge.log"
done
grep -q '^lemma post_preserves_bad:' "$workdir/Audit_R1_Post_Phase_Invariant-source-bridge.log"
grep -q '^lemma post_preserves_bad_phoare:' "$workdir/Audit_R1_Post_Phase_Lossless-source-bridge.log"
grep -q '^lemma suffix_bad_eq:' "$workdir/Audit_R1_Post_Suffix_Bridge_Direct-source-bridge.log"
for name in Bad_Event Correction_Marginal PreHit_Bridge Post_Phase_Invariant Post_Phase_Lossless Post_Suffix_Bridge_Direct; do
  if grep -q '^axiom ' "$workdir/Audit_R1_${name}-source-bridge.log"; then
    echo "unexpected axiom in source bridge audit: $name" >&2; exit 1
  fi
done
if find "$workdir/formosa-libjade/proofs" -name '*.eco' -print | grep -q .; then
  echo 'unexpected .eco cache after source bridge replay' >&2; exit 1
fi
echo 'PASS source bad-event, correction and prehit bridges under total ideal G; concrete C01 remains open'

for name in R1_Source_Composition_Partial R1_Source_Composition_Full Audit_R1_Source_Composition_Full; do
  log="$workdir/$name-composition.log"
  if grep -Eq '^[[:space:]]*(axiom|admit|abort)[[:space:]]' "$here/$name.ec"; then
    echo "unexpected proof bypass declaration: $name" >&2; exit 1
  fi
  sh "$here/run-easycrypt.sh" compile -why3 "$workdir/why3.conf" -no-eco "security/$name.ec" > "$log" 2>&1 || {
    tail -n 25 "$log" >&2
    exit 1
  }
  grep -q '100.0%' "$log" || { echo "incomplete proof: $name" >&2; exit 1; }
  if grep -Eiq '\[critical\]|no object' "$log"; then
    echo "proof or audit diagnostic: $name" >&2; exit 1
  fi
  echo "PASS $name"
done
grep -q '^lemma preonly_hit_prob:' "$workdir/Audit_R1_Source_Composition_Full-composition.log"
grep -q '^lemma source_gap_correction_overflow:' "$workdir/Audit_R1_Source_Composition_Full-composition.log"
if grep -q '^axiom ' "$workdir/Audit_R1_Source_Composition_Full-composition.log"; then
  echo 'unexpected axiom in source composition audit' >&2; exit 1
fi
if find "$workdir/formosa-libjade/proofs" -name '*.eco' -print | grep -q .; then
  echo 'unexpected .eco cache after source composition replay' >&2; exit 1
fi
echo 'PASS conditional source-game gap under total ideal G; concrete C01 remains open'

for name in R1_Cross_Clone_CCA Audit_R1_Cross_Clone_CCA R1_Source_To_FO_K Audit_R1_Source_To_FO_K; do
  log="$workdir/$name-fo-link.log"
  if grep -Eq '^[[:space:]]*(axiom|admit|abort)[[:space:]]' "$here/$name.ec"; then
    echo "unexpected proof bypass declaration: $name" >&2; exit 1
  fi
  sh "$here/run-easycrypt.sh" compile -why3 "$workdir/why3.conf" -no-eco "security/$name.ec" > "$log" 2>&1 || {
    tail -n 25 "$log" >&2
    exit 1
  }
  grep -q '100.0%' "$log" || { echo "incomplete proof: $name" >&2; exit 1; }
  if grep -Eiq '\[critical\]|no object' "$log"; then
    echo "proof or audit diagnostic: $name" >&2; exit 1
  fi
  echo "PASS $name"
done
for name in cca_same_oracle cca_clone_oracles cca_cross_clone_prob; do
  grep -q "^lemma $name:" "$workdir/Audit_R1_Cross_Clone_CCA-fo-link.log"
done
grep -q '^lemma source_gap_to_fo_k:' "$workdir/Audit_R1_Source_To_FO_K-fo-link.log"
if grep -q '^axiom ' "$workdir/Audit_R1_Cross_Clone_CCA-fo-link.log" "$workdir/Audit_R1_Source_To_FO_K-fo-link.log"; then
  echo 'unexpected axiom in FO game-link audit' >&2; exit 1
fi
if find "$workdir/formosa-libjade/proofs" -name '*.eco' -print | grep -q .; then
  echo 'unexpected .eco cache after FO game-link replay' >&2; exit 1
fi
echo 'PASS source-game hop to cloned FO_K challenger under explicit identities; concrete C01 remains open'

for name in R1_Codec_Prephase_Budget Audit_R1_Codec_Prephase_Budget; do
  log="$workdir/$name-codec-budget.log"
  if grep -Eq '^[[:space:]]*(axiom|admit|abort)[[:space:]]' "$here/$name.ec"; then
    echo "unexpected proof bypass declaration: $name" >&2; exit 1
  fi
  sh "$here/run-easycrypt.sh" compile -why3 "$workdir/why3.conf" -no-eco "security/$name.ec" > "$log" 2>&1 || {
    tail -n 25 "$log" >&2
    exit 1
  }
  grep -q '100.0%' "$log" || { echo "incomplete proof: $name" >&2; exit 1; }
  if grep -Eiq '\[critical\]|no object' "$log"; then
    echo "proof or audit diagnostic: $name" >&2; exit 1
  fi
  echo "PASS $name"
done
for name in codec_wrapper_count codec_wrapper_lossless codec_wrapper_cap codec_wrapper_lossless_x2; do
  grep -q "^lemma $name:" "$workdir/Audit_R1_Codec_Prephase_Budget-codec-budget.log" || {
    echo "missing codec H-budget lemma: $name" >&2; exit 1
  }
done
if grep -q '^axiom ' "$workdir/Audit_R1_Codec_Prephase_Budget-codec-budget.log"; then
  echo 'unexpected axiom in codec H-budget audit' >&2; exit 1
fi
if find "$workdir/formosa-libjade/proofs" -name '*.eco' -print | grep -q .; then
  echo 'unexpected .eco cache after codec H-budget replay' >&2; exit 1
fi
echo 'PASS conditional codec-clone direct-H query budget; concrete C01 remains open'

for name in R1_Source_FO_Composition R1_Source_FO_FullBound Audit_R1_Source_FO_FullBound; do
  log="$workdir/$name-full-fo.log"
  if grep -Eq '^[[:space:]]*(axiom|admit|abort)[[:space:]]' "$here/$name.ec"; then
    echo "unexpected proof bypass declaration: $name" >&2; exit 1
  fi
  sh "$here/run-easycrypt.sh" compile -why3 "$workdir/why3.conf" -no-eco "security/$name.ec" > "$log" 2>&1 || {
    tail -n 25 "$log" >&2
    exit 1
  }
  grep -q '100.0%' "$log" || { echo "incomplete proof: $name" >&2; exit 1; }
  if grep -Eiq '\[critical\]|no object' "$log"; then
    echo "proof or audit diagnostic: $name" >&2; exit 1
  fi
  echo "PASS $name"
done
grep -q '^lemma source_fo_full_conditional:' "$workdir/Audit_R1_Source_FO_FullBound-full-fo.log"
if grep -q '^axiom ' "$workdir/Audit_R1_Source_FO_FullBound-full-fo.log"; then
  echo 'unexpected axiom in complete conditional FO audit' >&2; exit 1
fi
if find "$workdir/formosa-libjade/proofs" -name '*.eco' -print | grep -q .; then
  echo 'unexpected .eco cache after complete conditional FO replay' >&2; exit 1
fi
echo 'PASS complete conditional source-to-FO bound; concrete C01 remains open'

for name in R1_FO_Phase_Contracts Audit_R1_FO_Phase_Contracts; do
  log="$workdir/$name-phase-contracts.log"
  if grep -Eq '^[[:space:]]*(axiom|admit|abort)[[:space:]]' "$here/$name.ec"; then
    echo "unexpected proof bypass declaration: $name" >&2; exit 1
  fi
  sh "$here/run-easycrypt.sh" compile -why3 "$workdir/why3.conf" -no-eco "security/$name.ec" > "$log" 2>&1 || {
    tail -n 25 "$log" >&2
    exit 1
  }
  grep -q '100.0%' "$log" || { echo "incomplete proof: $name" >&2; exit 1; }
  if grep -Eiq '\[critical\]|no object' "$log"; then
    echo "proof or audit diagnostic: $name" >&2; exit 1
  fi
  echo "PASS $name"
done
grep -q '^lemma fo_count_from_phase_contracts:' "$workdir/Audit_R1_FO_Phase_Contracts-phase-contracts.log"
grep -q '^lemma fo_lossless_from_phase_contracts:' "$workdir/Audit_R1_FO_Phase_Contracts-phase-contracts.log"
if grep -q '^axiom ' "$workdir/Audit_R1_FO_Phase_Contracts-phase-contracts.log"; then
  echo 'unexpected axiom in FO phase-contract audit' >&2; exit 1
fi
if find "$workdir/formosa-libjade/proofs" -name '*.eco' -print | grep -q .; then
  echo 'unexpected .eco cache after FO phase-contract replay' >&2; exit 1
fi
echo 'PASS universal two-phase-to-FO contracts; concrete C01 remains open'

for name in R1_Seeded_Correction Audit_R1_Seeded_Correction R1_Seed_Collision Audit_R1_Seed_Collision R1_Seeded_Collision_Link Audit_R1_Seeded_Collision_Link; do
  log="$workdir/$name-seeded-corr.log"
  if grep -Eq '^[[:space:]]*(axiom|admit|abort)[[:space:]]' "$here/$name.ec"; then
    echo "unexpected proof bypass declaration: $name" >&2; exit 1
  fi
  sh "$here/run-easycrypt.sh" compile -why3 "$workdir/why3.conf" -no-eco "security/$name.ec" > "$log" 2>&1 || {
    tail -n 25 "$log" >&2
    exit 1
  }
  grep -q '100.0%' "$log" || { echo "incomplete proof: $name" >&2; exit 1; }
  if grep -Eiq '\[critical\]|no object' "$log"; then
    echo "proof or audit diagnostic: $name" >&2; exit 1
  fi
  echo "PASS $name"
done
grep -q '^lemma same_failure_without_seed_collision:' "$workdir/Audit_R1_Seeded_Correction-seeded-corr.log"
grep -q '^lemma seeded_failure_le_independent_plus_collision:' "$workdir/Audit_R1_Seeded_Correction-seeded-corr.log"
grep -q '^lemma seed_collision_exact:' "$workdir/Audit_R1_Seed_Collision-seeded-corr.log"
grep -q '^lemma seeded_failure_explicit:' "$workdir/Audit_R1_Seeded_Collision_Link-seeded-corr.log"
for name in Audit_R1_Seeded_Correction Audit_R1_Seed_Collision Audit_R1_Seeded_Collision_Link; do
  if grep -q '^axiom ' "$workdir/$name-seeded-corr.log"; then
    echo "unexpected axiom in ideal seeded-correction audit: $name" >&2; exit 1
  fi
done
if find "$workdir/formosa-libjade/proofs" -name '*.eco' -print | grep -q .; then
  echo 'unexpected .eco cache after seeded-correction replay' >&2; exit 1
fi
echo 'PASS ideal seeded-correction comparison and collision probability; concrete C01 remains open'
for name in R1_Arbitrary_KG_Ideal_Noise Audit_R1_Arbitrary_KG_Ideal_Noise; do
  log="$workdir/$name-arbitrary-kg-ideal.log"
  if grep -Eq '^[[:space:]]*(axiom|admit|abort)[[:space:]]' "$here/$name.ec"; then
    echo "unexpected proof bypass declaration: $name" >&2; exit 1
  fi
  sh "$here/run-easycrypt.sh" compile -why3 "$workdir/why3.conf" -no-eco "security/$name.ec" > "$log" 2>&1 || {
    tail -n 25 "$log" >&2
    exit 1
  }
  grep -q '100.0%' "$log" || { echo "incomplete proof: $name" >&2; exit 1; }
  if grep -Eiq '\[critical\]|no object' "$log"; then
    echo "proof or audit diagnostic: $name" >&2; exit 1
  fi
  echo "PASS $name"
done
grep -q '^lemma arbitrary_kg_seed_collision_exact:' "$workdir/Audit_R1_Arbitrary_KG_Ideal_Noise-arbitrary-kg-ideal.log"
grep -q '^lemma arbitrary_kg_seeded_failure_explicit:' "$workdir/Audit_R1_Arbitrary_KG_Ideal_Noise-arbitrary-kg-ideal.log"
if grep -Eq '^[[:space:]]*(axiom|admit)[[:space:]]' "$workdir/Audit_R1_Arbitrary_KG_Ideal_Noise-arbitrary-kg-ideal.log"; then
  echo 'unexpected axiom or admission in arbitrary-KG ideal audit' >&2; exit 1
fi
echo 'PASS arbitrary-KG ideal correction coupling; concrete C01 remains open'
python3 -I -S -B "$here/verify_cbd_independent.py" > "$workdir/verify-cbd-independent.log"
grep -q 'PASS exact run-004 MGF and rational certificate comparison' "$workdir/verify-cbd-independent.log"
python3 -I -S -B "$here/check_rational_tail.py" > "$workdir/check-rational-tail.log"
grep -q 'PASS numeric premise of formal abstract-tail theorem' "$workdir/check-rational-tail.log"
echo 'PASS pinned independent CBD law and rational-certificate comparison; concrete C01 remains open'

for name in R1_Noise_Only_Deterministic Audit_R1_Noise_Only_Deterministic; do
  log="$workdir/$name-noise-identity.log"
  if grep -Eq '^[[:space:]]*(axiom|admit|abort)[[:space:]]' "$here/$name.ec"; then
    echo "unexpected proof bypass declaration: $name" >&2; exit 1
  fi
  sh "$here/run-easycrypt.sh" compile -why3 "$workdir/why3.conf" -no-eco "security/$name.ec" > "$log" 2>&1 || {
    tail -n 25 "$log" >&2
    exit 1
  }
  grep -q '100.0%' "$log" || { echo "incomplete proof: $name" >&2; exit 1; }
  if grep -Eiq '\[critical\]|no object' "$log"; then
    echo "proof or audit diagnostic: $name" >&2; exit 1
  fi
  if grep -q 'Dynlink error' "$log"; then
    echo "WARN Why3 plugin loader diagnostics recorded in $log" >&2
  fi
  echo "PASS $name"
done
noise_audit="$workdir/Audit_R1_Noise_Only_Deterministic-noise-identity.log"
for name in raw_noise_identity compressed_noise_identity compressed_noise_direct codec_vector_roundtrip decoded_failure_noise_form; do
  grep -q "^lemma $name:" "$noise_audit" || {
    echo "missing deterministic noise lemma: $name" >&2; exit 1
  }
done
if grep -Eq '^[[:space:]]*(axiom|admit)[[:space:]]' "$noise_audit"; then
  echo 'unexpected axiom or admission in deterministic noise audit' >&2; exit 1
fi
if find "$workdir/formosa-libjade/proofs" -name '*.eco' -print | grep -q .; then
  echo 'unexpected .eco cache after deterministic noise replay' >&2; exit 1
fi
echo 'PASS deterministic PKE decoding-noise identity; no correction probability or concrete C01 claim'

for name in R1_Decode_Safety Audit_R1_Decode_Safety; do
  log="$workdir/$name-decode-safety.log"
  if grep -Eq '^[[:space:]]*(axiom|admit|abort)[[:space:]]' "$here/$name.ec"; then
    echo "unexpected proof bypass declaration: $name" >&2; exit 1
  fi
  sh "$here/run-easycrypt.sh" compile -why3 "$workdir/why3.conf" -no-eco "security/$name.ec" > "$log" 2>&1 || {
    tail -n 25 "$log" >&2
    exit 1
  }
  grep -q '100.0%' "$log" || { echo "incomplete proof: $name" >&2; exit 1; }
  if grep -Eiq '\[critical\]|no object' "$log"; then
    echo "proof or audit diagnostic: $name" >&2; exit 1
  fi
  if grep -q 'Dynlink error' "$log"; then
    echo "WARN Why3 plugin loader diagnostics recorded in $log" >&2
  fi
  echo "PASS $name"
done
decode_audit="$workdir/Audit_R1_Decode_Safety-decode-safety.log"
grep -q '^op centered_coeff ' "$decode_audit"
for name in centered_coeff_mod coefficients_add recover_under_centered_noise; do
  grep -q "^lemma $name:" "$decode_audit" || {
    echo "missing decoder safety lemma: $name" >&2; exit 1
  }
done
if grep -Eq '^[[:space:]]*(axiom|admit)[[:space:]]' "$decode_audit"; then
  echo 'unexpected axiom or admission in decoder safety audit' >&2; exit 1
fi
if find "$workdir/formosa-libjade/proofs" -name '*.eco' -print | grep -q .; then
  echo 'unexpected .eco cache after decoder safety replay' >&2; exit 1
fi
echo 'PASS deterministic R1 decoder safety radius; no failure-probability or concrete C01 claim'

for name in R1_Signed_Noise_Bridge Audit_R1_Signed_Noise_Bridge R1_Compression_Delta Audit_R1_Compression_Delta R1_Arbitrary_Key_Noise Audit_R1_Arbitrary_Key_Noise R1_Honest_Keypair_Noise Audit_R1_Honest_Keypair_Noise R1_Arbitrary_Noise_Bound Audit_R1_Arbitrary_Noise_Bound R1_Bad_Noise_Exists Audit_R1_Bad_Noise_Exists; do
  log="$workdir/$name-signed-correction.log"
  if grep -Eq '^[[:space:]]*(axiom|admit|abort)[[:space:]]' "$here/$name.ec"; then
    echo "unexpected proof bypass declaration: $name" >&2; exit 1
  fi
  sh "$here/run-easycrypt.sh" compile -why3 "$workdir/why3.conf" -no-eco "security/$name.ec" > "$log" 2>&1 || {
    tail -n 25 "$log" >&2
    exit 1
  }
  grep -q '100.0%' "$log" || { echo "incomplete proof: $name" >&2; exit 1; }
  if grep -Eiq '\[critical\]|no object' "$log"; then
    echo "proof or audit diagnostic: $name" >&2; exit 1
  fi
  echo "PASS $name"
done
grep -q '^lemma signed_noise_radius:' "$workdir/Audit_R1_Signed_Noise_Bridge-signed-correction.log"
grep -q '^lemma honest_failure_implies_signed_bad:' "$workdir/Audit_R1_Compression_Delta-signed-correction.log"
grep -q '^lemma arbitrary_keypair_noise_form:' "$workdir/Audit_R1_Arbitrary_Key_Noise-signed-correction.log"
grep -q '^lemma keygen_noise:' "$workdir/Audit_R1_Honest_Keypair_Noise-signed-correction.log"
grep -q '^lemma arbitrary_failure_implies_bad:' "$workdir/Audit_R1_Arbitrary_Noise_Bound-signed-correction.log"
grep -q '^lemma bad_noise_exists:' "$workdir/Audit_R1_Bad_Noise_Exists-signed-correction.log"
for name in Audit_R1_Signed_Noise_Bridge Audit_R1_Compression_Delta Audit_R1_Arbitrary_Key_Noise Audit_R1_Honest_Keypair_Noise Audit_R1_Arbitrary_Noise_Bound Audit_R1_Bad_Noise_Exists; do
  if grep -Eq '^[[:space:]]*(axiom|admit)[[:space:]]' "$workdir/$name-signed-correction.log"; then
    echo "unexpected axiom or admission in $name audit" >&2; exit 1
  fi
done
if find "$workdir/formosa-libjade/proofs" -name '*.eco' -print | grep -q .; then
  echo 'unexpected .eco cache after signed-correction replay' >&2; exit 1
fi
echo 'PASS signed noise, exact compression, keypair identities and universal correction implication; concrete C01 remains open'

for name in R1_Convolution_Base R1_Convolution_Noise R1_Convolution_CBD Audit_R1_Convolution; do
  log="$workdir/$name-signed-convolution.log"
  if grep -Eq '^[[:space:]]*(axiom|admit|abort)[[:space:]]' "$here/$name.ec"; then
    echo "unexpected proof bypass declaration: $name" >&2; exit 1
  fi
  sh "$here/run-easycrypt.sh" compile -why3 "$workdir/why3.conf" -no-eco "security/$name.ec" > "$log" 2>&1 || {
    tail -n 25 "$log" >&2
    exit 1
  }
  grep -q '100.0%' "$log" || { echo "incomplete proof: $name" >&2; exit 1; }
  if grep -Eiq '\[critical\]|no object' "$log"; then
    echo "proof or audit diagnostic: $name" >&2; exit 1
  fi
  echo "PASS $name"
done
grep -q '^lemma cbd_bytes_noise_signed_mod:' "$workdir/Audit_R1_Convolution-signed-convolution.log"
if grep -Eq '^[[:space:]]*(axiom|admit)[[:space:]]' "$workdir/Audit_R1_Convolution-signed-convolution.log"; then
  echo 'unexpected axiom or admission in signed-convolution audit' >&2; exit 1
fi
echo 'PASS signed CBD-to-ring convolution; no probability or fixed-SHAKE claim'

for name in R1_Ideal_N_Bad_Law Audit_R1_Ideal_N_Bad_Law; do
  log="$workdir/$name-ideal-n-bad.log"
  if grep -Eq '^[[:space:]]*(axiom|admit|abort)[[:space:]]' "$here/$name.ec"; then
    echo "unexpected proof bypass declaration: $name" >&2; exit 1
  fi
  sh "$here/run-easycrypt.sh" compile -why3 "$workdir/why3.conf" -no-eco "security/$name.ec" > "$log" 2>&1 || {
    tail -n 25 "$log" >&2
    exit 1
  }
  grep -q '100.0%' "$log" || { echo "incomplete proof: $name" >&2; exit 1; }
  if grep -Eiq '\[critical\]|no object' "$log"; then
    echo "proof or audit diagnostic: $name" >&2; exit 1
  fi
  echo "PASS $name"
done
grep -q '^lemma ideal_n_bad_bound:' "$workdir/Audit_R1_Ideal_N_Bad_Law-ideal-n-bad.log"
if grep -Eq '^[[:space:]]*(axiom|admit)[[:space:]]' "$workdir/Audit_R1_Ideal_N_Bad_Law-ideal-n-bad.log"; then
  echo 'unexpected axiom or admission in ideal-N bad audit' >&2; exit 1
fi
echo 'PASS ideal-N noise-only correction bound; concrete C01 remains open'

for name in R1_Correction_Bad_Marginal R1_Correction_FO_Four R1_FunRO_FirstGet_Marginal Audit_R1_Correction_Bad_Marginal R1_Honest_Bad_Conditional Audit_R1_Honest_Bad_Conditional; do
  log="$workdir/$name-fo-noise-marginal.log"
  if grep -Eq '^[[:space:]]*(axiom|admit|abort)[[:space:]]' "$here/$name.ec"; then
    echo "unexpected proof bypass declaration: $name" >&2; exit 1
  fi
  sh "$here/run-easycrypt.sh" compile -why3 "$workdir/why3.conf" -no-eco "security/$name.ec" > "$log" 2>&1 || {
    tail -n 25 "$log" >&2
    exit 1
  }
  grep -q '100.0%' "$log" || { echo "incomplete proof: $name" >&2; exit 1; }
  if grep -Eiq '\[critical\]|no object' "$log"; then
    echo "proof or audit diagnostic: $name" >&2; exit 1
  fi
  echo "PASS $name"
done
grep -q '^lemma four_fo_correction_terms_le_bad:' "$workdir/Audit_R1_Correction_Bad_Marginal-fo-noise-marginal.log" || {
  echo 'missing four-FO correction lemma' >&2; exit 1
}
grep -Eq '^lemma independent_context_coins_marginal([[:space:]]|:)' "$workdir/Audit_R1_Correction_Bad_Marginal-fo-noise-marginal.log" || {
  echo 'missing independent-context marginal lemma' >&2; exit 1
}
grep -q '^lemma honest_bad_exact_failure_le_bad:' "$workdir/Audit_R1_Honest_Bad_Conditional-fo-noise-marginal.log" || {
  echo 'missing honest correction lemma' >&2; exit 1
}
for name in Audit_R1_Correction_Bad_Marginal Audit_R1_Honest_Bad_Conditional; do
  if grep -Eq '^[[:space:]]*(axiom|admit)[[:space:]]' "$workdir/$name-fo-noise-marginal.log"; then
    echo "unexpected axiom or admission in $name audit" >&2; exit 1
  fi
done
echo 'PASS exact four-FO correction envelope and conditional honest marginal; concrete C01 remains open'

for name in R1_CBD_Bad_Transfer Audit_R1_CBD_Bad_Transfer R1_CBD_Bad_Probability Audit_R1_CBD_Bad_Probability R1_CBD_Bad_Five_Draw_Law Audit_R1_CBD_Bad_Five_Draw_Law R1_FO_Bad_Ideal_Gap Audit_R1_FO_Bad_Ideal_Gap R1_FO_Actual_Law Audit_R1_FO_Actual_Law R1_Honest_Context_Law R1_Honest_Bad_Exact_Law Audit_R1_Honest_Bad_Exact_Law R1_FO_Actual_Ideal_Gap Audit_R1_FO_Actual_Ideal_Gap R1_N25_PRG_Game Audit_R1_N25_PRG_Game R1_N_Lazy_Eager Audit_R1_N_Lazy_Eager R1_N25_Lazy_Instance Audit_R1_N25_Lazy_Instance R1_Independent_Corr_Bad Audit_R1_Independent_Corr_Bad R1_Source_FO_Bad_Composed Audit_R1_Source_FO_Bad_Composed R1_Source_FO_Ideal_Certificate Audit_R1_Source_FO_Ideal_Certificate R1_Source_FO_Tail_Certificate Audit_R1_Source_FO_Tail_Certificate; do
  log="$workdir/$name-c01-new-bridges.log"
  if grep -Eq '^[[:space:]]*(axiom|admit|abort)[[:space:]]' "$here/$name.ec"; then
    echo "unexpected proof bypass declaration: $name" >&2; exit 1
  fi
  sh "$here/run-easycrypt.sh" compile -why3 "$workdir/why3.conf" -no-eco "security/$name.ec" > "$log" 2>&1 || {
    tail -n 25 "$log" >&2
    exit 1
  }
  grep -q '100.0%' "$log" || { echo "incomplete proof: $name" >&2; exit 1; }
  if grep -Eiq '\[critical\]|no object' "$log"; then
    echo "proof or audit diagnostic: $name" >&2; exit 1
  fi
  echo "PASS $name"
done
for name in R1_Bad_Union Audit_R1_Bad_Union R1_Byte_Bad_Union Audit_R1_Byte_Bad_Union R1_N25_Projection Audit_R1_N25_Projection R1_Source_FO_Coeff_Certificate Audit_R1_Source_FO_Coeff_Certificate; do
  log="$workdir/$name-c01-union-projection.log"
  if grep -Eq '^[[:space:]]*(axiom|admit|abort)[[:space:]]' "$here/$name.ec"; then
    echo "unexpected proof bypass declaration: $name" >&2; exit 1
  fi
  sh "$here/run-easycrypt.sh" compile -why3 "$workdir/why3.conf" -no-eco "security/$name.ec" > "$log" 2>&1 || {
    tail -n 25 "$log" >&2
    exit 1
  }
  grep -q '100.0%' "$log" || { echo "incomplete proof: $name" >&2; exit 1; }
  if grep -Eiq '\[critical\]|no object' "$log"; then
    echo "proof or audit diagnostic: $name" >&2; exit 1
  fi
  echo "PASS $name"
done
for name in R1_N25_Joint_List Audit_R1_N25_Joint_List R1_N25_Calendar_Law Audit_R1_N25_Calendar_Law R1_N25_Joint_Game Audit_R1_N25_Joint_Game R1_N25_DList_Packing Audit_R1_N25_DList_Packing R1_N25_Total_Ideal Audit_R1_N25_Total_Ideal R1_N25_Typed_Bridge Audit_R1_N25_Typed_Bridge R1_CBD_IID_BitGroups Audit_R1_CBD_IID_BitGroups R1_CBD_Sampler_Bridge Audit_R1_CBD_Sampler_Bridge R1_Convolution_Pairing Audit_R1_Convolution_Pairing R1_MGF_Markov Audit_R1_MGF_Markov R1_MGF_Sign Audit_R1_MGF_Sign R1_MGF_Factor Audit_R1_MGF_Factor R1_MGF_Recurrence Audit_R1_MGF_Recurrence R1_MGF_Abstract_3072 Audit_R1_MGF_Abstract_3072 R1_MGF_Pairing Audit_R1_MGF_Pairing R1_MGF_Zip Audit_R1_MGF_Zip R1_MGF_Product_Sign Audit_R1_MGF_Product_Sign R1_Hash_PKE_Clone Audit_R1_Hash_PKE_Clone R1_CPA_Cross_Clone Audit_R1_CPA_Cross_Clone R1_CPA_FO_Instantiate Audit_R1_CPA_FO_Instantiate; do
  log="$workdir/$name-c01-joint-cbd.log"
  if grep -Eq '^[[:space:]]*(axiom|admit|abort)[[:space:]]' "$here/$name.ec"; then
    echo "unexpected proof bypass declaration: $name" >&2; exit 1
  fi
  sh "$here/run-easycrypt.sh" compile -why3 "$workdir/why3.conf" -no-eco "security/$name.ec" > "$log" 2>&1 || {
    tail -n 25 "$log" >&2
    exit 1
  }
  grep -q '100.0%' "$log" || { echo "incomplete proof: $name" >&2; exit 1; }
  if grep -Eiq '\[critical\]|no object' "$log"; then
    echo "proof or audit diagnostic: $name" >&2; exit 1
  fi
  echo "PASS $name"
done
for name in R1_N25_Ideal25_Final Audit_R1_N25_Ideal25_Final; do
  log="$workdir/$name-c01-joint-cbd.log"
  if grep -Eq '^[[:space:]]*(axiom|admit|abort)[[:space:]]' "$here/$name.ec"; then
    echo "unexpected proof bypass declaration: $name" >&2; exit 1
  fi
  sh "$here/run-easycrypt.sh" compile -why3 "$workdir/why3.conf" -no-eco "security/$name.ec" > "$log" 2>&1 || {
    tail -n 25 "$log" >&2
    exit 1
  }
  grep -q '100.0%' "$log" || { echo "incomplete proof: $name" >&2; exit 1; }
  if grep -Eiq '\[critical\]|no object' "$log"; then
    echo "proof or audit diagnostic: $name" >&2; exit 1
  fi
  echo "PASS $name"
done
for name in R1_MGF_Signed_List Audit_R1_MGF_Signed_List R1_MGF_Signed_Conv Audit_R1_MGF_Signed_Conv R1_MGF_Signed_Pair Audit_R1_MGF_Signed_Pair R1_MGF_Pair_Array Audit_R1_MGF_Pair_Array R1_MGF_Outer12 Audit_R1_MGF_Outer12 R1_MGF_Byte25 Audit_R1_MGF_Byte25 R1_MGF_Eval12 Audit_R1_MGF_Eval12 R1_Product5_Algebra R1_MGF_Byte25_Prob Audit_R1_MGF_Byte25_Prob R1_MGF_Byte25_Event Audit_R1_MGF_Byte25_Event R1_MGF_Five_Law Audit_R1_MGF_Five_Law R1_MGF_Atomic_CBD Audit_R1_MGF_Atomic_CBD R1_MGF_Atomic_Product Audit_R1_MGF_Atomic_Product R1_MGF_Rational_Tail Audit_R1_MGF_Rational_Tail R1_MGF_Symmetric_Moment Audit_R1_MGF_Symmetric_Moment R1_CPA_FO_Coeff_Instantiate Audit_R1_CPA_FO_Coeff_Instantiate; do
  log="$workdir/$name-c01-joint-cbd.log"
  if grep -Eq '^[[:space:]]*(axiom|admit|abort)[[:space:]]' "$here/$name.ec"; then
    echo "unexpected proof bypass declaration: $name" >&2; exit 1
  fi
  sh "$here/run-easycrypt.sh" compile -why3 "$workdir/why3.conf" -no-eco "security/$name.ec" > "$log" 2>&1 || {
    tail -n 25 "$log" >&2
    exit 1
  }
  grep -q '100.0%' "$log" || { echo "incomplete proof: $name" >&2; exit 1; }
  if grep -Eiq '\[critical\]|no object' "$log"; then
    echo "proof or audit diagnostic: $name" >&2; exit 1
  fi
  echo "PASS $name"
done
for name in R1_MGF_Ideal_Correction Audit_R1_MGF_Ideal_Correction; do
  log="$workdir/$name-c01-joint-cbd.log"
  if grep -Eq '^[[:space:]]*(axiom|admit|abort)[[:space:]]' "$here/$name.ec"; then
    echo "unexpected proof bypass declaration: $name" >&2; exit 1
  fi
  sh "$here/run-easycrypt.sh" compile -why3 "$workdir/why3.conf" -no-eco "security/$name.ec" > "$log" 2>&1 || {
    tail -n 25 "$log" >&2
    exit 1
  }
  grep -q '100.0%' "$log" || { echo "incomplete proof: $name" >&2; exit 1; }
  if grep -Eiq '\[critical\]|no object' "$log"; then
    echo "proof or audit diagnostic: $name" >&2; exit 1
  fi
  echo "PASS $name"
done
for name in R1_Real_Factor256 R1_Source_FO_MGF_Certificate R1_CPA_FO_MGF_Instantiate Audit_R1_Source_FO_MGF_Certificate; do
  log="$workdir/$name-c01-mgf-source.log"
  if grep -Eq '^[[:space:]]*(axiom|admit|abort)[[:space:]]' "$here/$name.ec"; then
    echo "unexpected proof bypass declaration: $name" >&2; exit 1
  fi
  sh "$here/run-easycrypt.sh" compile -why3 "$workdir/why3.conf" -no-eco "security/$name.ec" > "$log" 2>&1 || {
    tail -n 25 "$log" >&2
    exit 1
  }
  grep -q '100.0%' "$log" || { echo "incomplete proof: $name" >&2; exit 1; }
  if grep -Eiq '\[critical\]|no object' "$log"; then
    echo "proof or audit diagnostic: $name" >&2; exit 1
  fi
  echo "PASS $name"
done
for name in R1_N25_Hybrid_Games Audit_R1_N25_Hybrid_Games; do
  log="$workdir/$name-c01-n25-hybrid.log"
  if grep -Eq '^[[:space:]]*(axiom|admit|abort)[[:space:]]' "$here/$name.ec"; then
    echo "unexpected proof bypass declaration: $name" >&2; exit 1
  fi
  sh "$here/run-easycrypt.sh" compile -why3 "$workdir/why3.conf" -no-eco "security/$name.ec" > "$log" 2>&1 || {
    tail -n 25 "$log" >&2
    exit 1
  }
  grep -q '100.0%' "$log" || { echo "incomplete proof: $name" >&2; exit 1; }
  if grep -Eiq '\[critical\]|no object' "$log"; then
    echo "proof or audit diagnostic: $name" >&2; exit 1
  fi
  echo "PASS $name"
done
for name in R1_MGF_Rational_Internal Audit_R1_MGF_Rational_Internal; do
  log="$workdir/$name-c01-rational-internal.log"
  if grep -Eq '^[[:space:]]*(axiom|admit|abort)[[:space:]]' "$here/$name.ec"; then
    echo "unexpected proof bypass declaration: $name" >&2; exit 1
  fi
  sh "$here/run-easycrypt.sh" compile -why3 "$workdir/why3.conf" -no-eco "security/$name.ec" > "$log" 2>&1 || {
    tail -n 25 "$log" >&2
    exit 1
  }
  grep -q '100.0%' "$log" || { echo "incomplete proof: $name" >&2; exit 1; }
  if grep -Eiq '\[critical\]|no object' "$log"; then
    echo "proof or audit diagnostic: $name" >&2; exit 1
  fi
  echo "PASS $name"
done
for name in R1_Source_FO_Three_Primitive Audit_R1_Source_FO_Three_Primitive; do
  log="$workdir/$name-c01-source-three.log"
  if grep -Eq '^[[:space:]]*(axiom|admit|abort)[[:space:]]' "$here/$name.ec"; then
    echo "unexpected proof bypass declaration: $name" >&2; exit 1
  fi
  sh "$here/run-easycrypt.sh" compile -why3 "$workdir/why3.conf" -no-eco "security/$name.ec" > "$log" 2>&1 || {
    tail -n 25 "$log" >&2
    exit 1
  }
  grep -q '100.0%' "$log" || { echo "incomplete proof: $name" >&2; exit 1; }
  if grep -Eiq '\[critical\]|no object' "$log"; then
    echo "proof or audit diagnostic: $name" >&2; exit 1
  fi
  echo "PASS $name"
done
for name in R1_MGF_Ideal_Dyadic300 Audit_R1_MGF_Ideal_Dyadic300; do
  log="$workdir/$name-c01-ideal-dyadic.log"
  if grep -Eq '^[[:space:]]*(axiom|admit|abort)[[:space:]]' "$here/$name.ec"; then
    echo "unexpected proof bypass declaration: $name" >&2; exit 1
  fi
  sh "$here/run-easycrypt.sh" compile -why3 "$workdir/why3.conf" -no-eco "security/$name.ec" > "$log" 2>&1 || {
    tail -n 25 "$log" >&2
    exit 1
  }
  grep -q '100.0%' "$log" || { echo "incomplete proof: $name" >&2; exit 1; }
  if grep -Eiq '\[critical\]|no object' "$log"; then
    echo "proof or audit diagnostic: $name" >&2; exit 1
  fi
  echo "PASS $name"
done
for name in R1_Source_FO_Dyadic300 Audit_R1_Source_FO_Dyadic300; do
  log="$workdir/$name-c01-source-dyadic.log"
  if grep -Eq '^[[:space:]]*(axiom|admit|abort)[[:space:]]' "$here/$name.ec"; then
    echo "unexpected proof bypass declaration: $name" >&2; exit 1
  fi
  sh "$here/run-easycrypt.sh" compile -why3 "$workdir/why3.conf" -no-eco "security/$name.ec" > "$log" 2>&1 || {
    tail -n 25 "$log" >&2
    exit 1
  }
  grep -q '100.0%' "$log" || { echo "incomplete proof: $name" >&2; exit 1; }
  if grep -Eiq '\[critical\]|no object' "$log"; then
    echo "proof or audit diagnostic: $name" >&2; exit 1
  fi
  echo "PASS $name"
done
for name in R1_Duman_Delta_Conditional Audit_R1_Duman_Delta_Conditional; do
  log="$workdir/$name-c01-duman-delta.log"
  if grep -Eq '^[[:space:]]*(axiom|admit|abort)[[:space:]]' "$here/$name.ec"; then
    echo "unexpected proof bypass declaration: $name" >&2; exit 1
  fi
  sh "$here/run-easycrypt.sh" compile -why3 "$workdir/why3.conf" -no-eco "security/$name.ec" > "$log" 2>&1 || {
    tail -n 25 "$log" >&2
    exit 1
  }
  grep -q '100.0%' "$log" || { echo "incomplete proof: $name" >&2; exit 1; }
  if grep -Eiq '\[critical\]|no object' "$log"; then
    echo "proof or audit diagnostic: $name" >&2; exit 1
  fi
  echo "PASS $name"
done
for name in R1_Duman_Finite_Selector Audit_R1_Duman_Finite_Selector; do
  log="$workdir/$name-c01-duman-selector.log"
  if grep -Eq '^[[:space:]]*(axiom|admit|abort)[[:space:]]' "$here/$name.ec"; then
    echo "unexpected proof bypass declaration: $name" >&2; exit 1
  fi
  sh "$here/run-easycrypt.sh" compile -why3 "$workdir/why3.conf" -no-eco "security/$name.ec" > "$log" 2>&1 || {
    tail -n 25 "$log" >&2
    exit 1
  }
  grep -q '100.0%' "$log" || { echo "incomplete proof: $name" >&2; exit 1; }
  if grep -Eiq '\[critical\]|no object' "$log"; then
    echo "proof or audit diagnostic: $name" >&2; exit 1
  fi
  echo "PASS $name"
done
for name in R1_Duman_Delta_Expectation Audit_R1_Duman_Delta_Expectation; do
  log="$workdir/$name-c01-duman-expectation.log"
  if grep -Eq '^[[:space:]]*(axiom|admit|abort)[[:space:]]' "$here/$name.ec"; then
    echo "unexpected proof bypass declaration: $name" >&2; exit 1
  fi
  sh "$here/run-easycrypt.sh" compile -why3 "$workdir/why3.conf" -no-eco "security/$name.ec" > "$log" 2>&1 || {
    tail -n 25 "$log" >&2
    exit 1
  }
  grep -q '100.0%' "$log" || { echo "incomplete proof: $name" >&2; exit 1; }
  if grep -Eiq '\[critical\]|no object' "$log"; then
    echo "proof or audit diagnostic: $name" >&2; exit 1
  fi
  echo "PASS $name"
done
require_audit_lemma() {
  lemma=$1
  log=$2
  grep -Eq "^lemma ${lemma}([[:space:]]|:)" "$log" || {
    echo "missing audit lemma: $lemma in $log" >&2
    exit 1
  }
}
require_audit_lemma byte_list_bad_implies_signed "$workdir/Audit_R1_CBD_Bad_Transfer-c01-new-bridges.log"
require_audit_lemma byte_bad_eta_le_signed "$workdir/Audit_R1_CBD_Bad_Probability-c01-new-bridges.log"
require_audit_lemma badalone_le_certified_tail "$workdir/Audit_R1_CBD_Bad_Five_Draw_Law-c01-new-bridges.log"
require_audit_lemma fo_bad_ideal_certificate "$workdir/Audit_R1_FO_Bad_Ideal_Gap-c01-new-bridges.log"
require_audit_lemma fo_actual_direct_prob "$workdir/Audit_R1_FO_Actual_Law-c01-new-bridges.log"
require_audit_lemma honest_bad_marginal "$workdir/Audit_R1_Honest_Bad_Exact_Law-c01-new-bridges.log"
require_audit_lemma fo_actual_ideal_certificate "$workdir/Audit_R1_FO_Actual_Ideal_Gap-c01-new-bridges.log"
require_audit_lemma fo_prg25_bad_bound "$workdir/Audit_R1_N25_PRG_Game-c01-new-bridges.log"
require_audit_lemma lazy_n_to_eager "$workdir/Audit_R1_N_Lazy_Eager-c01-new-bridges.log"
require_audit_lemma n25_lazy_eager "$workdir/Audit_R1_N25_Lazy_Instance-c01-new-bridges.log"
test "$(grep -c '<@ G.get(' "$here/R1_N25_Lazy_Instance.ec")" -eq 25
require_audit_lemma independent_corr_failure_le_bad_alone "$workdir/Audit_R1_Independent_Corr_Bad-c01-new-bridges.log"
require_audit_lemma source_fo_bad_bound "$workdir/Audit_R1_Source_FO_Bad_Composed-c01-new-bridges.log"
require_audit_lemma source_fo_ideal_certificate "$workdir/Audit_R1_Source_FO_Ideal_Certificate-c01-new-bridges.log"
require_audit_lemma source_fo_tail_certificate "$workdir/Audit_R1_Source_FO_Tail_Certificate-c01-new-bridges.log"
require_audit_lemma generic_union "$workdir/Audit_R1_Bad_Union-c01-union-projection.log"
require_audit_lemma byte_bad_signed_union "$workdir/Audit_R1_Byte_Bad_Union-c01-union-projection.log"
require_audit_lemma n25_lazy_total_prob "$workdir/Audit_R1_N25_Projection-c01-union-projection.log"
require_audit_lemma source_fo_coeff_certificate "$workdir/Audit_R1_Source_FO_Coeff_Certificate-c01-union-projection.log"
require_audit_lemma dfun_proj_list "$workdir/Audit_R1_N25_Joint_List-c01-joint-cbd.log"
require_audit_lemma addresses25_unique "$workdir/Audit_R1_N25_Calendar_Law-c01-joint-cbd.log"
require_audit_lemma total_table_25_distinct "$workdir/Audit_R1_N25_Calendar_Law-c01-joint-cbd.log"
require_audit_lemma total_table_13_collision "$workdir/Audit_R1_N25_Calendar_Law-c01-joint-cbd.log"
require_audit_lemma table_bad25_distribution "$workdir/Audit_R1_N25_Joint_Game-c01-joint-cbd.log"
require_audit_lemma table_bad13_distribution "$workdir/Audit_R1_N25_Joint_Game-c01-joint-cbd.log"
require_audit_lemma five25_law "$workdir/Audit_R1_N25_DList_Packing-c01-joint-cbd.log"
require_audit_lemma triple13_law "$workdir/Audit_R1_N25_DList_Packing-c01-joint-cbd.log"
require_audit_lemma total_list_prob "$workdir/Audit_R1_N25_Total_Ideal-c01-joint-cbd.log"
require_audit_lemma ideal_list_typed_prob "$workdir/Audit_R1_N25_Typed_Bridge-c01-joint-cbd.log"
require_audit_lemma n25_total_ideal25_prob "$workdir/Audit_R1_N25_Ideal25_Final-c01-joint-cbd.log"
require_audit_lemma byte_list_to_cbd_iid "$workdir/Audit_R1_CBD_IID_BitGroups-c01-joint-cbd.log"
require_audit_lemma byte_bit_at "$workdir/Audit_R1_CBD_IID_BitGroups-c01-joint-cbd.log"
require_audit_lemma dbytes192_signed_iid "$workdir/Audit_R1_CBD_Sampler_Bridge-c01-joint-cbd.log"
require_audit_lemma signed_conv_partner "$workdir/Audit_R1_Convolution_Pairing-c01-joint-cbd.log"
require_audit_lemma two_sided_moment_cap "$workdir/Audit_R1_MGF_Markov-c01-joint-cbd.log"
require_audit_lemma cbd3_neg_distribution "$workdir/Audit_R1_MGF_Sign-c01-joint-cbd.log"
require_audit_lemma exp_dprod_factor "$workdir/Audit_R1_MGF_Factor-c01-joint-cbd.log"
require_audit_lemma exp_sum_independent "$workdir/Audit_R1_MGF_Factor-c01-joint-cbd.log"
require_audit_lemma finite_dcbd3 "$workdir/Audit_R1_MGF_Recurrence-c01-joint-cbd.log"
require_audit_lemma exp_dlist_power "$workdir/Audit_R1_MGF_Recurrence-c01-joint-cbd.log"
require_audit_lemma abstract_correct_mgf "$workdir/Audit_R1_MGF_Abstract_3072-c01-joint-cbd.log"
require_audit_lemma cbd3_partner_iid "$workdir/Audit_R1_MGF_Pairing-c01-joint-cbd.log"
require_audit_lemma cbd3_partner_products_iid "$workdir/Audit_R1_MGF_Zip-c01-joint-cbd.log"
require_audit_lemma cbd3_product_symmetric "$workdir/Audit_R1_MGF_Product_Sign-c01-joint-cbd.log"
require_audit_lemma r1_kg_eq "$workdir/Audit_R1_Hash_PKE_Clone-c01-joint-cbd.log"
require_audit_lemma r1_enc_eq "$workdir/Audit_R1_Hash_PKE_Clone-c01-joint-cbd.log"
require_audit_lemma r1_dec_eq "$workdir/Audit_R1_Hash_PKE_Clone-c01-joint-cbd.log"
require_audit_lemma main_theorem "$workdir/Audit_R1_Hash_PKE_Clone-c01-joint-cbd.log"
require_audit_lemma cpa_cross_clone_prob "$workdir/Audit_R1_CPA_Cross_Clone-c01-joint-cbd.log"
require_audit_lemma fo_r1_cpa_four_term_bound "$workdir/Audit_R1_CPA_Cross_Clone-c01-joint-cbd.log"
require_audit_lemma source_fo_full_hash_bound "$workdir/Audit_R1_CPA_FO_Instantiate-c01-joint-cbd.log"
require_audit_lemma cbd3_negacyclic_signs_iid "$workdir/Audit_R1_MGF_Signed_List-c01-joint-cbd.log"
require_audit_lemma signed_conv_as_sumz "$workdir/Audit_R1_MGF_Signed_Conv-c01-joint-cbd.log"
require_audit_lemma signed_pair_products_iid "$workdir/Audit_R1_MGF_Signed_Pair-c01-joint-cbd.log"
require_audit_lemma signed_conv_from_lists "$workdir/Audit_R1_MGF_Pair_Array-c01-joint-cbd.log"
require_audit_lemma correct12_abstract_law "$workdir/Audit_R1_MGF_Outer12-c01-joint-cbd.log"
require_audit_lemma byte_noise_coeff_map "$workdir/Audit_R1_MGF_Byte25-c01-joint-cbd.log"
require_audit_lemma coeff_noise_as_eval12 "$workdir/Audit_R1_MGF_Eval12-c01-joint-cbd.log"
require_audit_lemma signed_coefficient_prob "$workdir/Audit_R1_MGF_Byte25_Prob-c01-joint-cbd.log"
require_audit_lemma signed_coefficient_event_prob "$workdir/Audit_R1_MGF_Byte25_Event-c01-joint-cbd.log"
require_audit_lemma noise_five_abstract "$workdir/Audit_R1_MGF_Five_Law-c01-joint-cbd.log"
require_audit_lemma ideal_bad_eta_from_finite_moment_bound "$workdir/Audit_R1_MGF_Ideal_Correction-c01-joint-cbd.log"
require_audit_lemma cbd3_moment_explicit "$workdir/Audit_R1_MGF_Atomic_CBD-c01-joint-cbd.log"
require_audit_lemma cbd3_product_moment_finite "$workdir/Audit_R1_MGF_Atomic_Product-c01-joint-cbd.log"
require_audit_lemma abstract_tail_from_atom_moments "$workdir/Audit_R1_MGF_Rational_Tail-c01-joint-cbd.log"
require_audit_lemma abstract_tail_from_two_atom_moments "$workdir/Audit_R1_MGF_Symmetric_Moment-c01-joint-cbd.log"
require_audit_lemma abstract_tail_from_finite_moment_bound "$workdir/Audit_R1_MGF_Symmetric_Moment-c01-joint-cbd.log"
require_audit_lemma source_fo_coeff_hash_certificate "$workdir/Audit_R1_CPA_FO_Coeff_Instantiate-c01-joint-cbd.log"
require_audit_lemma factor256 "$workdir/Audit_R1_Source_FO_MGF_Certificate-c01-mgf-source.log"
require_audit_lemma source_fo_mgf_certificate "$workdir/Audit_R1_Source_FO_MGF_Certificate-c01-mgf-source.log"
require_audit_lemma source_fo_mgf_eight_term_certificate "$workdir/Audit_R1_Source_FO_MGF_Certificate-c01-mgf-source.log"
require_audit_lemma fo_three_primitive_bad_bound "$workdir/Audit_R1_N25_Hybrid_Games-c01-n25-hybrid.log"
require_audit_lemma abstract_tail_dyadic300 "$workdir/Audit_R1_MGF_Rational_Internal-c01-rational-internal.log"
require_audit_lemma source_fo_three_primitive_bound "$workdir/Audit_R1_Source_FO_Three_Primitive-c01-source-three.log"
require_audit_lemma ideal_bad_dyadic300 "$workdir/Audit_R1_MGF_Ideal_Dyadic300-c01-ideal-dyadic.log"
require_audit_lemma source_fo_three_primitive_dyadic300 "$workdir/Audit_R1_Source_FO_Dyadic300-c01-source-dyadic.log"
require_audit_lemma duman_delta1_three_gap "$workdir/Audit_R1_Duman_Delta_Conditional-c01-duman-delta.log"
require_audit_lemma worst_pke_message_spec "$workdir/Audit_R1_Duman_Finite_Selector-c01-duman-selector.log"
require_audit_lemma duman_finite_worst_game_bound "$workdir/Audit_R1_Duman_Finite_Selector-c01-duman-selector.log"
require_audit_lemma correctness_expected_max "$workdir/Audit_R1_Duman_Delta_Expectation-c01-duman-expectation.log"
require_audit_lemma delta1_expected_three_gap "$workdir/Audit_R1_Duman_Delta_Expectation-c01-duman-expectation.log"
for name in Audit_R1_CBD_Bad_Transfer Audit_R1_CBD_Bad_Probability Audit_R1_CBD_Bad_Five_Draw_Law Audit_R1_FO_Bad_Ideal_Gap Audit_R1_FO_Actual_Law Audit_R1_Honest_Bad_Exact_Law Audit_R1_FO_Actual_Ideal_Gap Audit_R1_N25_PRG_Game Audit_R1_N_Lazy_Eager Audit_R1_N25_Lazy_Instance Audit_R1_Independent_Corr_Bad Audit_R1_Source_FO_Bad_Composed Audit_R1_Source_FO_Ideal_Certificate Audit_R1_Source_FO_Tail_Certificate; do
  if grep -Eq '^[[:space:]]*(axiom|admit)[[:space:]]' "$workdir/$name-c01-new-bridges.log"; then
    echo "unexpected axiom or admission in $name audit" >&2; exit 1
  fi
done
for name in Audit_R1_Bad_Union Audit_R1_Byte_Bad_Union Audit_R1_N25_Projection Audit_R1_Source_FO_Coeff_Certificate; do
  if grep -Eq '^[[:space:]]*(axiom|admit)[[:space:]]' "$workdir/$name-c01-union-projection.log"; then
    echo "unexpected axiom or admission in $name audit" >&2; exit 1
  fi
done
for name in Audit_R1_N25_Joint_List Audit_R1_N25_Calendar_Law Audit_R1_N25_Joint_Game Audit_R1_N25_DList_Packing Audit_R1_N25_Total_Ideal Audit_R1_N25_Typed_Bridge Audit_R1_CBD_IID_BitGroups Audit_R1_CBD_Sampler_Bridge Audit_R1_Convolution_Pairing Audit_R1_MGF_Markov Audit_R1_MGF_Sign Audit_R1_MGF_Factor Audit_R1_MGF_Recurrence Audit_R1_MGF_Abstract_3072 Audit_R1_MGF_Pairing Audit_R1_MGF_Zip Audit_R1_MGF_Product_Sign Audit_R1_MGF_Signed_List Audit_R1_MGF_Signed_Conv Audit_R1_MGF_Signed_Pair Audit_R1_MGF_Pair_Array Audit_R1_MGF_Outer12 Audit_R1_MGF_Byte25 Audit_R1_MGF_Eval12 Audit_R1_MGF_Byte25_Prob Audit_R1_MGF_Byte25_Event Audit_R1_MGF_Five_Law Audit_R1_MGF_Atomic_CBD Audit_R1_MGF_Atomic_Product Audit_R1_MGF_Rational_Tail Audit_R1_MGF_Symmetric_Moment Audit_R1_Hash_PKE_Clone Audit_R1_CPA_Cross_Clone Audit_R1_CPA_FO_Instantiate Audit_R1_CPA_FO_Coeff_Instantiate; do
  if grep -Eq '^[[:space:]]*(axiom|admit)[[:space:]]' "$workdir/$name-c01-joint-cbd.log"; then
    echo "unexpected axiom or admission in $name audit" >&2; exit 1
  fi
done
if grep -Eq '^[[:space:]]*(axiom|admit)[[:space:]]' \
  "$workdir/Audit_R1_N25_Ideal25_Final-c01-joint-cbd.log"; then
  echo 'unexpected axiom or admission in N25 Ideal25 audit' >&2; exit 1
fi
if grep -Eq '^[[:space:]]*(axiom|admit)[[:space:]]' \
  "$workdir/Audit_R1_MGF_Ideal_Correction-c01-joint-cbd.log"; then
  echo 'unexpected axiom or admission in ideal correction audit' >&2; exit 1
fi
if grep -Eq '^[[:space:]]*(axiom|admit)[[:space:]]' \
  "$workdir/Audit_R1_Source_FO_MGF_Certificate-c01-mgf-source.log"; then
  echo 'unexpected axiom or admission in source FO MGF audit' >&2; exit 1
fi
if grep -Eq '^[[:space:]]*(axiom|admit)[[:space:]]' \
  "$workdir/Audit_R1_N25_Hybrid_Games-c01-n25-hybrid.log"; then
  echo 'unexpected axiom or admission in N25 hybrid-game audit' >&2; exit 1
fi
if grep -Eq '^[[:space:]]*(axiom|admit)[[:space:]]' \
  "$workdir/Audit_R1_MGF_Rational_Internal-c01-rational-internal.log"; then
  echo 'unexpected axiom or admission in rational internal audit' >&2; exit 1
fi
if grep -Eq '^[[:space:]]*(axiom|admit)[[:space:]]' \
  "$workdir/Audit_R1_Source_FO_Three_Primitive-c01-source-three.log"; then
  echo 'unexpected axiom or admission in source three-primitive audit' >&2; exit 1
fi
if grep -Eq '^[[:space:]]*(axiom|admit)[[:space:]]' \
  "$workdir/Audit_R1_MGF_Ideal_Dyadic300-c01-ideal-dyadic.log"; then
  echo 'unexpected axiom or admission in ideal dyadic audit' >&2; exit 1
fi
if grep -Eq '^[[:space:]]*(axiom|admit)[[:space:]]' \
  "$workdir/Audit_R1_Source_FO_Dyadic300-c01-source-dyadic.log"; then
  echo 'unexpected axiom or admission in source FO dyadic audit' >&2; exit 1
fi
if grep -Eq '^[[:space:]]*(axiom|admit)[[:space:]]' \
  "$workdir/Audit_R1_Duman_Delta_Conditional-c01-duman-delta.log"; then
  echo 'unexpected axiom or admission in Duman correctness audit' >&2; exit 1
fi
if grep -Eq '^[[:space:]]*(axiom|admit)[[:space:]]' \
  "$workdir/Audit_R1_Duman_Finite_Selector-c01-duman-selector.log"; then
  echo 'unexpected axiom or admission in Duman selector audit' >&2; exit 1
fi
if grep -Eq '^[[:space:]]*(axiom|admit)[[:space:]]' \
  "$workdir/Audit_R1_Duman_Delta_Expectation-c01-duman-expectation.log"; then
  echo 'unexpected axiom or admission in Duman expectation audit' >&2; exit 1
fi
if find "$workdir/formosa-libjade/proofs" -name '*.eco' -print | grep -q .; then
  echo 'unexpected .eco cache after C01 bridge replay' >&2; exit 1
fi
echo 'PASS CBD bad transfer, actual FO noise law and conditional C01 composition; concrete C01 remains open'
