#!/bin/sh
# Rebuild the isolated EasyCrypt toolchain from pinned public artifacts.
# Set C01_WORK_ROOT to a scratch directory, then pass a fresh child path.
set -eu
scratch_root=$(realpath -m "${C01_WORK_ROOT:?set C01_WORK_ROOT to a scratch directory}")
workdir=$(realpath -m "${1:?pass a fresh child of C01_WORK_ROOT}")
case "$workdir" in
  "$scratch_root"/*) ;;
  *) echo 'work directory must be under C01_WORK_ROOT' >&2; exit 2 ;;
esac
if [ -e "$workdir" ] && [ ! -f "$workdir/.c01_fo_workdir" ]; then
  echo 'refusing to reuse a non-package directory' >&2; exit 2
fi
mkdir -p "$workdir/downloads"
: > "$workdir/.c01_fo_workdir"

fetch() {
  name=$1 url=$2 sha=$3
  file="$workdir/downloads/$name"
  if [ ! -f "$file" ]; then
    curl --fail --location --retry 3 --silent --show-error --output "$file" "$url"
  fi
  printf '%s  %s\n' "$sha" "$file" | sha256sum --check --status || {
    echo "hash check failed: $name" >&2; exit 1;
  }
}

ubuntu=https://archive.ubuntu.com/ubuntu
fetch easycrypt.deb https://repo.formosa-crypto.org/debian/pool/main/e/easycrypt/easycrypt_2026.10-1_amd64.deb 25bb5781c87d65e1889c5574e1b889f19b1082c64d6004021b16d6aeb65049d1
fetch libc6-noble.deb "$ubuntu/pool/main/g/glibc/libc6_2.39-0ubuntu8_amd64.deb" af36c7ac770770fe3d3c10e85d6bc538e76e57570ba7db7d397fb9f654783ef3
fetch libstdc-noble.deb "$ubuntu/pool/main/g/gcc-14/libstdc++6_14-20240412-0ubuntu1_amd64.deb" 4863e880d6ee538e4734c430c5579c1ac933b88a42c25bc9980d0f148c54b21e
fetch libgcc-noble.deb "$ubuntu/pool/main/g/gcc-14/libgcc-s1_14-20240412-0ubuntu1_amd64.deb" a39efdcaa2245f026dc3254ce14fcff255fc430a17064632b6ba7c5da974a912
fetch why3.deb "$ubuntu/pool/universe/w/why3/why3_1.8.1-1_amd64.deb" ee3e7d740c3b01b45b17e5717854dc9e83f911d0df40c29bf7cd1526fcac9d82
fetch libc6-questing.deb "$ubuntu/pool/main/g/glibc/libc6_2.42-0ubuntu3_amd64.deb" 7c0850ba2c8ec4029970d869b08a4eb3131c3334d578dec173aa827118586876
fetch libstdc-questing.deb "$ubuntu/pool/main/g/gcc-15/libstdc++6_15.2.0-4ubuntu4_amd64.deb" b8c22d58331521eb920a8c00fc4ecd986f4efff8a60bff73ced30684f56252f6
fetch libgcc-questing.deb "$ubuntu/pool/main/g/gcc-15/libgcc-s1_15.2.0-4ubuntu4_amd64.deb" d6b402572df890d133095f12007a172a57c0215bafc1ffb7c8095d771eab6921
fetch cvc5.zip https://github.com/cvc5/cvc5/releases/download/cvc5-1.3.0/cvc5-Linux-x86_64-static.zip 1e5a30c66f8fc3b65ddac69a3ac299bf03914cc58fc562e0ab6c730bf6bbfe6f
fetch z3.zip https://github.com/Z3Prover/z3/releases/download/z3-4.13.4/z3-4.13.4-x64-glibc-2.35.zip 93f91f9c6f4a00a041c19fc7a74adc1f441c8244ce70d486e19abcd89c6a014b
fetch proot-x86_64 https://github.com/selkies-project/proot-next/releases/download/0.3.11/proot-x86_64 e3885742b77e3ebe6cf7fa8919d925fc3d33433b3b7d495a4ba4f0ec7ab6e93f

if [ ! -d "$workdir/extract" ]; then dpkg-deb -x "$workdir/downloads/easycrypt.deb" "$workdir/extract"; fi
if [ ! -d "$workdir/why3-extract" ]; then dpkg-deb -x "$workdir/downloads/why3.deb" "$workdir/why3-extract"; fi
mkdir -p "$workdir/sysroot" "$workdir/sysroot-questing"
for pkg in libc6-noble libstdc-noble libgcc-noble; do
  dpkg-deb -x "$workdir/downloads/$pkg.deb" "$workdir/sysroot"
done
for pkg in libc6-questing libstdc-questing libgcc-questing; do
  dpkg-deb -x "$workdir/downloads/$pkg.deb" "$workdir/sysroot-questing"
done
if [ ! -d "$workdir/cvc5-extract" ]; then python3 -m zipfile -e "$workdir/downloads/cvc5.zip" "$workdir/cvc5-extract"; fi
if [ ! -d "$workdir/z3-extract" ]; then python3 -m zipfile -e "$workdir/downloads/z3.zip" "$workdir/z3-extract"; fi
cp "$workdir/downloads/proot-x86_64" "$workdir/proot-x86_64"
chmod +x "$workdir/proot-x86_64" "$workdir/cvc5-extract/cvc5-Linux-x86_64-static/bin/cvc5" "$workdir/z3-extract/z3-4.13.4-x64-glibc-2.35/bin/z3"

if [ ! -d "$workdir/formosa-libjade/.git" ]; then
  git -c core.autocrlf=false init "$workdir/formosa-libjade"
  git -C "$workdir/formosa-libjade" remote add origin https://github.com/formosa-crypto/formosa-libjade.git
  git -C "$workdir/formosa-libjade" -c core.autocrlf=false fetch --depth 1 origin 519f154039dbc3af58d638c812843b274cce4552
  git -C "$workdir/formosa-libjade" -c core.autocrlf=false checkout --detach FETCH_HEAD
fi
[ "$(git -C "$workdir/formosa-libjade" rev-parse HEAD)" = 519f154039dbc3af58d638c812843b274cce4552 ] || { echo 'Formosa pin mismatch' >&2; exit 1; }
if [ ! -d "$workdir/jasmin-2026.09/.git" ]; then
  git -c core.autocrlf=false clone --depth 1 --branch v2026.09.0 https://github.com/jasmin-lang/jasmin.git "$workdir/jasmin-2026.09"
fi
[ "$(git -C "$workdir/jasmin-2026.09" rev-parse HEAD)" = 7b15324a3168af0e26444a55f536c15f4080b3ea ] || { echo 'Jasmin pin mismatch' >&2; exit 1; }
printf '%s  %s\n' c3fa37f651119db9116028ee3db0c542cb859a2d9e4a4d36fe3adff716d70071 "$workdir/formosa-libjade/proofs/mlkem/security/FO_MLKEM.ec" | sha256sum --check --status || { echo 'FO source hash mismatch' >&2; exit 1; }

# Keep the two upstream theories named MLWE and mLWE out of the same search
# path on case-insensitive hosts. DistrExtras needs no other file from utils.
extras="$workdir/formosa-libjade/proofs/mldsa/security/utils/DistrExtras.ec"
printf '%s  %s\n' d489c3f786f7e9ed85c1303812b8d13098c42318e03862958b1788b2f3fa2cf6 "$extras" | sha256sum --check --status || { echo 'DistrExtras source hash mismatch' >&2; exit 1; }
mkdir -p "$workdir/easycrypt-imports"
cp "$extras" "$workdir/easycrypt-imports/DistrExtras.ec"
cmp "$extras" "$workdir/easycrypt-imports/DistrExtras.ec"

project="$workdir/formosa-libjade/proofs/mlkem/easycrypt.project"
python3 - "$project" "$workdir/jasmin-2026.09/eclib" <<'PY'
from pathlib import Path
import sys
p, jasmin = Path(sys.argv[1]), sys.argv[2]
s = p.read_text()
needle = 'idirs = JazzEC:../arrays\n'
extra = f'idirs = Jasmin:{jasmin}\n'
if extra not in s:
    assert needle in s, 'unexpected EasyCrypt project syntax'
    s = s.replace(needle, needle + extra, 1)
# The upstream 5-second SMT limit has failed intermittently on the generic
# theorem under concurrent load. Keep the source pin and raise only the
# verifier's local per-goal limit; preserve every failed replay log.
assert s.count('timeout = 5\n') + s.count('timeout = 30\n') == 1, 'unexpected EasyCrypt timeout setting'
p.write_text(s.replace('timeout = 5\n', 'timeout = 30\n', 1))
PY

echo "bootstrapped: $workdir"
