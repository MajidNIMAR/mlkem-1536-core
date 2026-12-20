#!/bin/sh
set -eu
task_root=${C01_WORKDIR:?set C01_WORKDIR}
if [ "${1:-}" = compile ]; then
  shift
  set -- compile -R "$task_root/formosa-libjade/proofs/mldsa/security/utils" "$@"
fi
exec "$task_root/proot-x86_64" \
  -b "$task_root/extract/usr/lib/easycrypt:/usr/lib/easycrypt" \
  -b "$task_root/why3-extract/usr/share/why3:/usr/share/why3" \
  -b "$task_root/why3-extract/usr/lib/x86_64-linux-gnu/ocaml/5.3.0/why3:/usr/lib/x86_64-linux-gnu/ocaml/5.3.0/why3" \
  -b "$task_root/sysroot-questing/usr/lib/x86_64-linux-gnu/ld-linux-x86-64.so.2:/lib64/ld-linux-x86-64.so.2" \
  -b "$task_root/sysroot-questing/usr/lib/x86_64-linux-gnu/libc.so.6:/lib/x86_64-linux-gnu/libc.so.6" \
  -b "$task_root/sysroot-questing/usr/lib/x86_64-linux-gnu/libm.so.6:/lib/x86_64-linux-gnu/libm.so.6" \
  -b "$task_root/sysroot-questing/usr/lib/x86_64-linux-gnu/libstdc++.so.6:/lib/x86_64-linux-gnu/libstdc++.so.6" \
  -b "$task_root/sysroot-questing/usr/lib/x86_64-linux-gnu/libgcc_s.so.1:/lib/x86_64-linux-gnu/libgcc_s.so.1" \
  "$task_root/sysroot/usr/lib/x86_64-linux-gnu/ld-linux-x86-64.so.2" \
  --library-path "$task_root/sysroot/usr/lib/x86_64-linux-gnu:/lib/x86_64-linux-gnu" \
  "$task_root/extract/usr/bin/easycrypt" "$@"
