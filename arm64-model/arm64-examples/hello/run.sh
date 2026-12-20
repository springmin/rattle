#!/bin/sh
set -eu
here=$(CDPATH= cd -- "$(dirname "$0")" && pwd)
clang=${CLANG:-clang}
lld=${LLD:-ld.lld}
out=${TMPDIR:-/tmp}/arm64-hello.$$
trap 'rm -f "$out.o" "$out"' EXIT
"$clang" --target=aarch64-linux-gnu -c "$here/hello.S" -o "$out.o"
"$lld" -m aarch64linux -T "$here/arm64.ld" "$out.o" -o "$out"
"$here/../../arm64-run/.lake/build/bin/arm64-run" "$out"
