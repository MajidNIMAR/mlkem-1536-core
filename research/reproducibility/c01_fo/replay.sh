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
