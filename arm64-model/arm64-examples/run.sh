#!/bin/sh
# SPDX-License-Identifier: Apache-2.0
# Build and run all AArch64 ELF examples on the Lean model via arm64-run.
set -eu
here=$(CDPATH= cd -- "$(dirname "$0")" && pwd)
root=$(CDPATH= cd -- "$here/.." && pwd)
clang=${CLANG:-clang}
lld=${LLD:-ld.lld}
runner="$root/arm64-run/.lake/build/bin/arm64-run"
[ -x "$runner" ] || { echo "build first: (cd $root && lake build)" >&2; exit 1; }

tmp=${TMPDIR:-/tmp}/arm64-examples.$$
mkdir -p "$tmp"
trap 'rm -rf "$tmp"' EXIT

build_arch() {
  march=$1; src=$2; out=$3
  "$clang" --target=aarch64-linux-gnu -march="$march" -c "$src" -o "$out.o"
  "$lld" -m aarch64linux -T "$here/$(basename "$(dirname "$src")")/arm64.ld" "$out.o" -o "$out" 2>/dev/null ||
    "$lld" -m aarch64linux -T "$here/hello/arm64.ld" "$out.o" -o "$out"
}
build() {
  build_arch armv8.1-a "$1" "$2"
}
# For large tests whose .text exceeds 4 KiB, place .data well past .text.
build_wide() {
  "$clang" --target=aarch64-linux-gnu -march=armv8.1-a -c "$1" -o "$2.o"
  "$lld" -m aarch64linux -T "$here/syscalls/arm64-wide.ld" "$2.o" -o "$2"
}

# chip_id: MIDR/ID register profile values for default and --cpu profiles
build_arch armv9-a+sve+sme "$here/chip/chip_id.S" "$tmp/chip_id"
set +e; "$runner" "$tmp/chip_id"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "chip_id default failed: exit=$rc" >&2; exit 1; }
echo "ok chip_id: exit=$rc"
set +e; "$runner" --cpu cortex-a53 "$tmp/chip_id"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "chip_id cortex-a53 failed: exit=$rc" >&2; exit 1; }
echo "ok chip_id-cortex-a53: exit=$rc"

# hello: check output and exit code
build "$here/hello/hello.S" "$tmp/hello"
out=$("$runner" "$tmp/hello" 2>&1 || true)
[ "$out" = "hello arm64!" ] || { echo "hello output mismatch: [$out]" >&2; exit 1; }
echo "ok hello: $out"

# arith: exit code 0
build "$here/arith/arith.S" "$tmp/arith"
set +e; "$runner" "$tmp/arith"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "arith failed: exit=$rc" >&2; exit 1; }
echo "ok arith: exit=$rc"

# stack: sum(5) - 15 = 0
build "$here/stack/stack.S" "$tmp/stack"
set +e; "$runner" "$tmp/stack"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "stack failed: exit=$rc" >&2; exit 1; }
echo "ok stack: exit=$rc"


# branch: csel/cset/adds/subs/movn/blr/ldrb/strb/ldrh/strh/ldur/stur
build "$here/branch/branch.S" "$tmp/branch"
set +e; "$runner" "$tmp/branch"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "branch failed: exit=$rc" >&2; exit 1; }
echo "ok branch: exit=$rc"


# bitops: UBFM/SBFM, logical immediates, variable shifts, DIV, CLZ/REV/RBIT
build "$here/bitops/bitops.S" "$tmp/bitops"
set +e; "$runner" "$tmp/bitops"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "bitops failed: exit=$rc" >&2; exit 1; }
echo "ok bitops: exit=$rc"

# crc32: CRC32/CRC32C B/H/W/X instruction semantics and chained updates
build_arch armv8.1-a+crc "$here/crc/crc32.S" "$tmp/crc32"
set +e; "$runner" "$tmp/crc32"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "crc32 failed: exit=$rc" >&2; exit 1; }
echo "ok crc32: exit=$rc"

# sha3: AdvSIMD EOR3/BCAX/RAX1/XAR encoding and execution semantics
build_arch armv8.2-a+sha3 "$here/sha3/sha3.S" "$tmp/sha3"
set +e; "$runner" "$tmp/sha3"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sha3 failed: exit=$rc" >&2; exit 1; }
echo "ok sha3: exit=$rc"

# tbl: AdvSIMD TBL/TBX table lookup with 8B/16B and 1-4 table registers
build "$here/vector/tbl.S" "$tmp/tbl"
set +e; "$runner" "$tmp/tbl"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "tbl failed: exit=$rc" >&2; exit 1; }
echo "ok tbl: exit=$rc"

# dot: AdvSIMD SDOT/UDOT vector and indexed-element forms (4S/2S)
build_arch armv8.2-a+dotprod "$here/vector/dot.S" "$tmp/dot"
set +e; "$runner" "$tmp/dot"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "dot failed: exit=$rc" >&2; exit 1; }
echo "ok dot: exit=$rc"

# sqdmulh: AdvSIMD SQDMULH/SQRDMULH/SQRDMLAH/SQRDMLSH (4H/8H/2S/4S)
build "$here/vector/sqdmulh.S" "$tmp/sqdmulh"
set +e; "$runner" "$tmp/sqdmulh"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sqdmulh failed: exit=$rc" >&2; exit 1; }
echo "ok sqdmulh: exit=$rc"

# sqdmull: AdvSIMD SQDMULL/SQDMLAL/SQDMLSL long and upper-half forms
build "$here/vector/sqdmull.S" "$tmp/sqdmull"
set +e; "$runner" "$tmp/sqdmull"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sqdmull failed: exit=$rc" >&2; exit 1; }
echo "ok sqdmull: exit=$rc"

# fmlal: AdvSIMD FP16 widening FMLAL/FMLAL2/FMLSL/FMLSL2
build_arch armv8.2-a+fp16fml "$here/vector/fmlal.S" "$tmp/fmlal"
set +e; "$runner" "$tmp/fmlal"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "fmlal failed: exit=$rc" >&2; exit 1; }
echo "ok fmlal: exit=$rc"

# mmla: AdvSIMD I8MM SMMLA/UMMLA/USMMLA matrix multiply-accumulate
build_arch armv8.6-a+i8mm "$here/vector/mmla.S" "$tmp/mmla"
set +e; "$runner" "$tmp/mmla"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "mmla failed: exit=$rc" >&2; exit 1; }
echo "ok mmla: exit=$rc"

# fcmla: AdvSIMD FCMLA complex multiply-accumulate rotations/sizes
build_arch armv8.3-a+fp16 "$here/vector/fcmla.S" "$tmp/fcmla"
set +e; "$runner" "$tmp/fcmla"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "fcmla failed: exit=$rc" >&2; exit 1; }
echo "ok fcmla: exit=$rc"

# fcadd: AdvSIMD FCADD complex add rotations/sizes
build_arch armv8.3-a+fp16 "$here/vector/fcadd.S" "$tmp/fcadd"
set +e; "$runner" "$tmp/fcadd"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "fcadd failed: exit=$rc" >&2; exit 1; }
echo "ok fcadd: exit=$rc"

# fcvtxn: AdvSIMD FCVTXN/FCVTXN2 and scalar FCVTXN round-to-odd conversions
build_arch armv8.3-a+fp16 "$here/vector/fcvtxn.S" "$tmp/fcvtxn"
set +e; "$runner" "$tmp/fcvtxn"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "fcvtxn failed: exit=$rc" >&2; exit 1; }
echo "ok fcvtxn: exit=$rc"

# frint_wide: FRINT32Z/FRINT32X/FRINT64Z/FRINT64X scalar and vector
build_arch armv8.5-a "$here/vector/frint_wide.S" "$tmp/frint_wide"
set +e; "$runner" "$tmp/frint_wide"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "frint_wide failed: exit=$rc" >&2; exit 1; }
echo "ok frint_wide: exit=$rc"

# bf16: AdvSIMD BFDOT/BFMMLA/BFCVT/BFCVTN BF16 instructions
build_arch armv8.2-a+bf16 "$here/vector/bf16.S" "$tmp/bf16"
set +e; "$runner" "$tmp/bf16"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "bf16 failed: exit=$rc" >&2; exit 1; }
echo "ok bf16: exit=$rc"

# fcmla_idx: AdvSIMD FCMLA by element for 4S/4H/8H rotations
build_arch armv8.3-a+fp16 "$here/vector/fcmla_idx.S" "$tmp/fcmla_idx"
set +e; "$runner" "$tmp/fcmla_idx"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "fcmla_idx failed: exit=$rc" >&2; exit 1; }
echo "ok fcmla_idx: exit=$rc"

# fp_by_elem: AdvSIMD by-element FMLA/FMLS/FMUL for 2S/4S/4H/8H/2D
build_arch armv8.3-a+fp16 "$here/vector/fp_by_elem.S" "$tmp/fp_by_elem"
set +e; "$runner" "$tmp/fp_by_elem"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "fp_by_elem failed: exit=$rc" >&2; exit 1; }
echo "ok fp_by_elem: exit=$rc"

# fp_by_elem_scalar: vector FMULX and scalar FMLA/FMLS/FMUL/FMULX by element
build_arch armv8.3-a+fp16 "$here/vector/fp_by_elem_scalar.S" "$tmp/fp_by_elem_scalar"
set +e; "$runner" "$tmp/fp_by_elem_scalar"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "fp_by_elem_scalar failed: exit=$rc" >&2; exit 1; }
echo "ok fp_by_elem_scalar: exit=$rc"

# fp_recp: AdvSIMD FMULX/FRECPS/FRSQRTS reciprocal-step instructions
build_arch armv8.3-a+fp16 "$here/vector/fp_recp.S" "$tmp/fp_recp"
set +e; "$runner" "$tmp/fp_recp"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "fp_recp failed: exit=$rc" >&2; exit 1; }
echo "ok fp_recp: exit=$rc"

# fp_recp_scalar: scalar FMULX/FRECPS/FRSQRTS H/S/D forms
build_arch armv8.3-a+fp16 "$here/vector/fp_recp_scalar.S" "$tmp/fp_recp_scalar"
set +e; "$runner" "$tmp/fp_recp_scalar"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "fp_recp_scalar failed: exit=$rc" >&2; exit 1; }
echo "ok fp_recp_scalar: exit=$rc"

# frecpe: scalar/vector FP16 FRECPE and FRSQRTE estimates
build_arch armv8.3-a+fp16 "$here/vector/frecpe.S" "$tmp/frecpe"
set +e; "$runner" "$tmp/frecpe"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "frecpe failed: exit=$rc" >&2; exit 1; }
echo "ok frecpe: exit=$rc"

# frecpe_sd: scalar/vector FP32/FP64 FRECPE and FRSQRTE estimates
build_arch armv8.3-a+fp16 "$here/vector/frecpe_sd.S" "$tmp/frecpe_sd"
set +e; "$runner" "$tmp/frecpe_sd"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "frecpe_sd failed: exit=$rc" >&2; exit 1; }
echo "ok frecpe_sd: exit=$rc"

# frecpe_rpres: FEAT_AFP/FPCR.AH and FEAT_RPRES 12-bit estimate behavior
build_arch armv8.6-a "$here/vector/frecpe_rpres.S" "$tmp/frecpe_rpres"
set +e; "$runner" "$tmp/frecpe_rpres"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "frecpe_rpres failed: exit=$rc" >&2; exit 1; }
echo "ok frecpe_rpres: exit=$rc"

# frecpe_afp_cpu: AFP/RPRES IDs, FPCR.AH mask and estimate gating by chip
build_arch armv8.6-a "$here/vector/frecpe_afp_cpu.S" "$tmp/frecpe_afp_cpu"
set +e; "$runner" "$tmp/frecpe_afp_cpu"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "frecpe_afp_cpu default failed: exit=$rc" >&2; exit 1; }
echo "ok frecpe_afp_cpu: exit=$rc"
set +e; "$runner" --cpu cortex-a53 "$tmp/frecpe_afp_cpu"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "frecpe_afp_cpu cortex-a53 failed: exit=$rc" >&2; exit 1; }
echo "ok frecpe_afp_cpu-cortex-a53: exit=$rc"

# fp_pair_reduce: AdvSIMD pairwise FP and across-lane max/min reductions
build_arch armv8.3-a+fp16 "$here/vector/fp_pair_reduce.S" "$tmp/fp_pair_reduce"
set +e; "$runner" "$tmp/fp_pair_reduce"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "fp_pair_reduce failed: exit=$rc" >&2; exit 1; }
echo "ok fp_pair_reduce: exit=$rc"

# fp_vector_h: AdvSIMD FP16 vector arithmetic, unary ops and FMA
build_arch armv8.3-a+fp16 "$here/vector/fp_vector_h.S" "$tmp/fp_vector_h"
set +e; "$runner" "$tmp/fp_vector_h"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "fp_vector_h failed: exit=$rc" >&2; exit 1; }
echo "ok fp_vector_h: exit=$rc"

# fp_h_convert_cmp: AdvSIMD FP16 vector compares, conversions and rounding
build_arch armv8.3-a+fp16 "$here/vector/fp_h_convert_cmp.S" "$tmp/fp_h_convert_cmp"
set +e; "$runner" "$tmp/fp_h_convert_cmp"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "fp_h_convert_cmp failed: exit=$rc" >&2; exit 1; }
echo "ok fp_h_convert_cmp: exit=$rc"

# fp_h_widen_narrow: AdvSIMD FP16<->FP32 FCVTL/FCVTL2 and FCVTN/FCVTN2
build_arch armv8.3-a+fp16 "$here/vector/fp_h_widen_narrow.S" "$tmp/fp_h_widen_narrow"
set +e; "$runner" "$tmp/fp_h_widen_narrow"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "fp_h_widen_narrow failed: exit=$rc" >&2; exit 1; }
echo "ok fp_h_widen_narrow: exit=$rc"

# fp_cmp_zero: AdvSIMD FP compare-with-zero FCMEQ/FCMGT/FCMGE/FCMLE/FCMLT
build_arch armv8.3-a+fp16 "$here/vector/fp_cmp_zero.S" "$tmp/fp_cmp_zero"
set +e; "$runner" "$tmp/fp_cmp_zero"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "fp_cmp_zero failed: exit=$rc" >&2; exit 1; }
echo "ok fp_cmp_zero: exit=$rc"

# fp_sat_narrow: AdvSIMD saturating narrow SQXTN/UQXTN/SQXTUN variants
build_arch armv8.3-a+fp16 "$here/vector/fp_sat_narrow.S" "$tmp/fp_sat_narrow"
set +e; "$runner" "$tmp/fp_sat_narrow"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "fp_sat_narrow failed: exit=$rc" >&2; exit 1; }
echo "ok fp_sat_narrow: exit=$rc"

# simd_sat_unary: AdvSIMD saturating SQABS/SQNEG and SUQADD/USQADD
build_arch armv8.3-a+fp16 "$here/vector/simd_sat_unary.S" "$tmp/simd_sat_unary"
set +e; "$runner" "$tmp/simd_sat_unary"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "simd_sat_unary failed: exit=$rc" >&2; exit 1; }
echo "ok simd_sat_unary: exit=$rc"

# simd_clz_addhn: AdvSIMD CLS/CLZ and halving narrow add/sub variants
build_arch armv8.3-a+fp16 "$here/vector/simd_clz_addhn.S" "$tmp/simd_clz_addhn"
set +e; "$runner" "$tmp/simd_clz_addhn"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "simd_clz_addhn failed: exit=$rc" >&2; exit 1; }
echo "ok simd_clz_addhn: exit=$rc"

# simd_pair_half: AdvSIMD pairwise max/min and halving add/sub
build_arch armv8.3-a+fp16 "$here/vector/simd_pair_half.S" "$tmp/simd_pair_half"
set +e; "$runner" "$tmp/simd_pair_half"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "simd_pair_half failed: exit=$rc" >&2; exit 1; }
echo "ok simd_pair_half: exit=$rc"

# simd_addlv: AdvSIMD across-lane widening add long SADDLV/UADDLV
build_arch armv8.3-a+fp16 "$here/vector/simd_addlv.S" "$tmp/simd_addlv"
set +e; "$runner" "$tmp/simd_addlv"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "simd_addlv failed: exit=$rc" >&2; exit 1; }
echo "ok simd_addlv: exit=$rc"

# simd_mod_imm: AdvSIMD MVNI, ORR/BIC immediate and MOVI regression
build_arch armv8.3-a+fp16 "$here/vector/simd_mod_imm.S" "$tmp/simd_mod_imm"
set +e; "$runner" "$tmp/simd_mod_imm"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "simd_mod_imm failed: exit=$rc" >&2; exit 1; }
echo "ok simd_mod_imm: exit=$rc"

# simd_rbit: AdvSIMD per-byte bit reverse RBIT 8B/16B
build_arch armv8.3-a+fp16 "$here/vector/simd_rbit.S" "$tmp/simd_rbit"
set +e; "$runner" "$tmp/simd_rbit"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "simd_rbit failed: exit=$rc" >&2; exit 1; }
echo "ok simd_rbit: exit=$rc"

# simd_mul_long: AdvSIMD widening multiply-accumulate/subtract
build_arch armv8.3-a+fp16 "$here/vector/simd_mul_long.S" "$tmp/simd_mul_long"
set +e; "$runner" "$tmp/simd_mul_long"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "simd_mul_long failed: exit=$rc" >&2; exit 1; }
echo "ok simd_mul_long: exit=$rc"

# simd_add_wide: AdvSIMD widening add/subtract SADDW/UADDW/SSUBW/USUBW
build_arch armv8.3-a+fp16 "$here/vector/simd_add_wide.S" "$tmp/simd_add_wide"
set +e; "$runner" "$tmp/simd_add_wide"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "simd_add_wide failed: exit=$rc" >&2; exit 1; }
echo "ok simd_add_wide: exit=$rc"

# simd_add_long: AdvSIMD widening add/subtract SADDL/UADDL/SSUBL/USUBL
build_arch armv8.3-a+fp16 "$here/vector/simd_add_long.S" "$tmp/simd_add_long"
set +e; "$runner" "$tmp/simd_add_long"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "simd_add_long failed: exit=$rc" >&2; exit 1; }
echo "ok simd_add_long: exit=$rc"

# simd_absdiff_long: AdvSIMD widening absolute difference SABDL/UABDL/SABAL/UABAL
build_arch armv8.3-a+fp16 "$here/vector/simd_absdiff_long.S" "$tmp/simd_absdiff_long"
set +e; "$runner" "$tmp/simd_absdiff_long"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "simd_absdiff_long failed: exit=$rc" >&2; exit 1; }
echo "ok simd_absdiff_long: exit=$rc"

# simd_aba_shift: AdvSIMD SABA/UABA and saturating variable vector shifts
build_arch armv8.3-a+fp16 "$here/vector/simd_aba_shift.S" "$tmp/simd_aba_shift"
set +e; "$runner" "$tmp/simd_aba_shift"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "simd_aba_shift failed: exit=$rc" >&2; exit 1; }
echo "ok simd_aba_shift: exit=$rc"

# fp_h_scalar_misc: scalar FP16 int conversions, FRECPX and SQDMULH/SQRDMULH
build_arch armv8.3-a+fp16 "$here/vector/fp_h_scalar_misc.S" "$tmp/fp_h_scalar_misc"
set +e; "$runner" "$tmp/fp_h_scalar_misc"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "fp_h_scalar_misc failed: exit=$rc" >&2; exit 1; }
echo "ok fp_h_scalar_misc: exit=$rc"

# simd_shift_imm: AdvSIMD immediate saturating/rounding and narrow shifts
build_arch armv8.3-a+fp16 "$here/vector/simd_shift_imm.S" "$tmp/simd_shift_imm"
set +e; "$runner" "$tmp/simd_shift_imm"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "simd_shift_imm failed: exit=$rc" >&2; exit 1; }
echo "ok simd_shift_imm: exit=$rc"

# simd_shift_insert: AdvSIMD SRI/SLI vector shift-instructions
build_arch armv8.3-a+fp16 "$here/vector/simd_shift_insert.S" "$tmp/simd_shift_insert"
set +e; "$runner" "$tmp/simd_shift_insert"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "simd_shift_insert failed: exit=$rc" >&2; exit 1; }
echo "ok simd_shift_insert: exit=$rc"

# simd_narrow_shift: AdvSIMD non-saturating narrowing SHRN/RSHRN shifts
build_arch armv8.3-a+fp16 "$here/vector/simd_narrow_shift.S" "$tmp/simd_narrow_shift"
set +e; "$runner" "$tmp/simd_narrow_shift"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "simd_narrow_shift failed: exit=$rc" >&2; exit 1; }
echo "ok simd_narrow_shift: exit=$rc"

# simd_rounding_shift: AdvSIMD rounding variable shifts SRSHL/URSHL
build_arch armv8.3-a+fp16 "$here/vector/simd_rounding_shift.S" "$tmp/simd_rounding_shift"
set +e; "$runner" "$tmp/simd_rounding_shift"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "simd_rounding_shift failed: exit=$rc" >&2; exit 1; }
echo "ok simd_rounding_shift: exit=$rc"

# simd_int_by_elem: AdvSIMD integer indexed-element MUL/MLA/MLS
build_arch armv8.3-a+fp16 "$here/vector/simd_int_by_elem.S" "$tmp/simd_int_by_elem"
set +e; "$runner" "$tmp/simd_int_by_elem"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "simd_int_by_elem failed: exit=$rc" >&2; exit 1; }
echo "ok simd_int_by_elem: exit=$rc"

# simd_sqdmulh_idx: AdvSIMD indexed-element SQDMULH/SQRDMULH/SQRDMLAH/SQRDMLSH
build_arch armv8.3-a+fp16 "$here/vector/simd_sqdmulh_idx.S" "$tmp/simd_sqdmulh_idx"
set +e; "$runner" "$tmp/simd_sqdmulh_idx"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "simd_sqdmulh_idx failed: exit=$rc" >&2; exit 1; }
echo "ok simd_sqdmulh_idx: exit=$rc"

# fp_scalar_h: scalar FP16 arithmetic, unary and FMA instruction group
build_arch armv8.3-a+fp16 "$here/vector/fp_scalar_h.S" "$tmp/fp_scalar_h"
set +e; "$runner" "$tmp/fp_scalar_h"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "fp_scalar_h failed: exit=$rc" >&2; exit 1; }
echo "ok fp_scalar_h: exit=$rc"

# fp_scalar_h2: scalar FP16 compare, rounding, move and FCVT H<->S/D
build_arch armv8.3-a+fp16 "$here/vector/fp_scalar_h2.S" "$tmp/fp_scalar_h2"
set +e; "$runner" "$tmp/fp_scalar_h2"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "fp_scalar_h2 failed: exit=$rc" >&2; exit 1; }
echo "ok fp_scalar_h2: exit=$rc"

# fp_scalar_h_int: scalar FP16 <-> GPR conversions
build_arch armv8.3-a+fp16 "$here/vector/fp_scalar_h_int.S" "$tmp/fp_scalar_h_int"
set +e; "$runner" "$tmp/fp_scalar_h_int"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "fp_scalar_h_int failed: exit=$rc" >&2; exit 1; }
echo "ok fp_scalar_h_int: exit=$rc"

# fp_scalar_h_round: scalar FP16 rounded integer conversions to GPR
build_arch armv8.3-a+fp16 "$here/vector/fp_scalar_h_round.S" "$tmp/fp_scalar_h_round"
set +e; "$runner" "$tmp/fp_scalar_h_round"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "fp_scalar_h_round failed: exit=$rc" >&2; exit 1; }
echo "ok fp_scalar_h_round: exit=$rc"

# fp_scalar_h_fmove: scalar FP16 FMOV immediate and FCSEL H
build_arch armv8.3-a+fp16 "$here/vector/fp_scalar_h_fmove.S" "$tmp/fp_scalar_h_fmove"
set +e; "$runner" "$tmp/fp_scalar_h_fmove"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "fp_scalar_h_fmove failed: exit=$rc" >&2; exit 1; }
echo "ok fp_scalar_h_fmove: exit=$rc"

# fjcvtzs: JavaScript double-to-int32 conversion with exactness flags
build_arch armv8.3-a "$here/vector/fjcvtzs.S" "$tmp/fjcvtzs"
set +e; "$runner" "$tmp/fjcvtzs"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "fjcvtzs failed: exit=$rc" >&2; exit 1; }
echo "ok fjcvtzs: exit=$rc"

# fp_scalar_h_int_round: scalar FP16 to 16-bit integer-in-H conversions
build_arch armv8.3-a+fp16 "$here/vector/fp_scalar_h_int_round.S" "$tmp/fp_scalar_h_int_round"
set +e; "$runner" "$tmp/fp_scalar_h_int_round"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "fp_scalar_h_int_round failed: exit=$rc" >&2; exit 1; }
echo "ok fp_scalar_h_int_round: exit=$rc"

# fabd: AdvSIMD/scalar FABD floating-point absolute difference
build_arch armv8.3-a+fp16 "$here/vector/fabd.S" "$tmp/fabd"
set +e; "$runner" "$tmp/fabd"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "fabd failed: exit=$rc" >&2; exit 1; }
echo "ok fabd: exit=$rc"

# usdot: AdvSIMD USDOT unsigned-by-signed dot product (vector/indexed)
build_arch armv8.6-a+i8mm "$here/vector/usdot.S" "$tmp/usdot"
set +e; "$runner" "$tmp/usdot"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "usdot failed: exit=$rc" >&2; exit 1; }
echo "ok usdot: exit=$rc"


# syscalls: getpid/brk/mmap/close/mprotect/exit_group
build "$here/syscalls/syscalls.S" "$tmp/syscalls"
set +e; "$runner" "$tmp/syscalls"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "syscalls failed: exit=$rc" >&2; exit 1; }
echo "ok syscalls: exit=$rc"

# user_sysreg: MRS/MSR NZCV and MRS CTR_EL0/DCZID_EL0
build "$here/syscalls/user_sysreg.S" "$tmp/user_sysreg"
set +e; "$runner" "$tmp/user_sysreg"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "user_sysreg failed: exit=$rc" >&2; exit 1; }
echo "ok user_sysreg: exit=$rc"

# mpidr: MRS MPIDR_EL1 returns the emulated UP/MT identifier value
build "$here/syscalls/mpidr.S" "$tmp/mpidr"
set +e; "$runner" "$tmp/mpidr"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "mpidr failed: exit=$rc" >&2; exit 1; }
echo "ok mpidr: exit=$rc"

# fpcr_fpsr: MRS/MSR FPCR/FPSR with writable-mask readback
build "$here/syscalls/fpcr_fpsr.S" "$tmp/fpcr_fpsr"
set +e; "$runner" "$tmp/fpcr_fpsr"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "fpcr_fpsr failed: exit=$rc" >&2; exit 1; }
echo "ok fpcr_fpsr: exit=$rc"

# prctl: PR_SET/GET_NAME, PDEATHSIG, DUMPABLE option/value validation
build "$here/syscalls/prctl.S" "$tmp/prctl"
set +e; "$runner" "$tmp/prctl"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "prctl failed: exit=$rc" >&2; exit 1; }
echo "ok prctl: exit=$rc"

# sched_priority: get/setpriority, sched_get/setparam, policy and RR interval
build "$here/syscalls/sched_priority.S" "$tmp/sched_priority"
set +e; "$runner" "$tmp/sched_priority"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sched_priority failed: exit=$rc" >&2; exit 1; }
echo "ok sched_priority: exit=$rc"

# close_range: close_range range close, CLOEXEC/UNSHARE and validation
build "$here/syscalls/close_range.S" "$tmp/close_range"
set +e; "$runner" "$tmp/close_range"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "close_range failed: exit=$rc" >&2; exit 1; }
echo "ok close_range: exit=$rc"

# statfs: statfs/fstatfs 120-byte AArch64 struct statfs and validation
build "$here/syscalls/statfs.S" "$tmp/statfs"
set +e; "$runner" "$tmp/statfs"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "statfs failed: exit=$rc" >&2; exit 1; }
echo "ok statfs: exit=$rc"

# memfd: memfd_create anonymous in-memory file descriptor operations
build "$here/syscalls/memfd.S" "$tmp/memfd"
set +e; "$runner" "$tmp/memfd"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "memfd failed: exit=$rc" >&2; exit 1; }
echo "ok memfd: exit=$rc"

# linux_abi: getgid/getegid, set_tid_address/clear_child_tid, getrandom, writev/readv
build "$here/syscalls/linux_abi.S" "$tmp/linux_abi"
set +e
printf 'abcdefgh' | "$runner" "$tmp/linux_abi" > "$tmp/linux_abi.out"; rc=$?
set -e
[ "$rc" -eq 0 ] || { echo "linux_abi failed: exit=$rc" >&2; exit 1; }
[ "$(cat "$tmp/linux_abi.out")" = "hello linuxv" ] || {
  echo "linux_abi output mismatch: [$(cat "$tmp/linux_abi.out")]" >&2; exit 1; }
echo "ok linux_abi: exit=$rc"

# robust_rseq: set/get_robust_list, rseq registration and per-thread state
build "$here/syscalls/robust_rseq.S" "$tmp/robust_rseq"
set +e; "$runner" "$tmp/robust_rseq"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "robust_rseq failed: exit=$rc" >&2; exit 1; }
echo "ok robust_rseq: exit=$rc"

# prlimit64: default/set/get rlimit64, validation and cross-process limits
build "$here/syscalls/prlimit64.S" "$tmp/prlimit64"
set +e; "$runner" "$tmp/prlimit64"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "prlimit64 failed: exit=$rc" >&2; exit 1; }
echo "ok prlimit64: exit=$rc"

# fd_pipe: per-process fd table, pipe2, close, dup/dup3, read/write/writev/readv
build "$here/syscalls/fd_pipe.S" "$tmp/fd_pipe"
set +e; "$runner" "$tmp/fd_pipe"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "fd_pipe failed: exit=$rc" >&2; exit 1; }
echo "ok fd_pipe: exit=$rc"

# file_map: openat/lseek/fstatat/read/write and file-backed mmap
printf 'abcdef' > "$tmp/data.txt"
build "$here/syscalls/file_map.S" "$tmp/file_map"
set +e; ( cd "$tmp" && "$runner" ./file_map ); rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "file_map failed: exit=$rc" >&2; exit 1; }
echo "ok file_map: exit=$rc"

# dir_path: mkdirat/symlinkat/readlinkat/getdents64/unlinkat directory semantics
build "$here/syscalls/dir_path.S" "$tmp/dir_path"
set +e; ( cd "$tmp" && "$runner" ./dir_path ); rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "dir_path failed: exit=$rc" >&2; exit 1; }
echo "ok dir_path: exit=$rc"

# cwd_faccessat: getcwd/chdir/faccessat and cwd-relative path resolution
build "$here/syscalls/cwd_faccessat.S" "$tmp/cwd_faccessat"
set +e; ( cd "$tmp" && "$runner" ./cwd_faccessat ); rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "cwd_faccessat failed: exit=$rc" >&2; exit 1; }
echo "ok cwd_faccessat: exit=$rc"

# fchdir_fstat: fchdir/fstat/faccessat2 fd metadata and flag semantics
build "$here/syscalls/fchdir_fstat.S" "$tmp/fchdir_fstat"
set +e; ( cd "$tmp" && "$runner" ./fchdir_fstat ); rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "fchdir_fstat failed: exit=$rc" >&2; exit 1; }
echo "ok fchdir_fstat: exit=$rc"

# file_perm: creation mode/umask, fchmod/fchmodat and DAC permission checks
build "$here/syscalls/file_perm.S" "$tmp/file_perm"
set +e; ( cd "$tmp" && "$runner" ./file_perm ); rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "file_perm failed: exit=$rc" >&2; exit 1; }
echo "ok file_perm: exit=$rc"

# fchmodat2: flags, symlink nofollow/follow, AT_EMPTY_PATH and dirfd paths
build "$here/syscalls/fchmodat2.S" "$tmp/fchmodat2"
set +e; ( cd "$tmp" && "$runner" ./fchmodat2 ); rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "fchmodat2 failed: exit=$rc" >&2; exit 1; }
echo "ok fchmodat2: exit=$rc"

# fchown: ownership updates, -1 sentinels, symlink/dirfd paths and non-root EPERM
build "$here/syscalls/fchown.S" "$tmp/fchown"
set +e; ( cd "$tmp" && "$runner" ./fchown ); rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "fchown failed: exit=$rc" >&2; exit 1; }
echo "ok fchown: exit=$rc"

# openat2: struct open_how validation, resolve flags and dirfd-relative opens
build "$here/syscalls/openat2.S" "$tmp/openat2"
set +e; ( cd "$tmp" && "$runner" ./openat2 ); rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "openat2 failed: exit=$rc" >&2; exit 1; }
echo "ok openat2: exit=$rc"

# epoll_pwait2: timespec timeout, nanosecond virtual-time and timerfd readiness
build "$here/syscalls/epoll_pwait2.S" "$tmp/epoll_pwait2"
set +e; ( cd "$tmp" && "$runner" ./epoll_pwait2 ); rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "epoll_pwait2 failed: exit=$rc" >&2; exit 1; }
echo "ok epoll_pwait2: exit=$rc"

# sendto_recvfrom: stream socket sendto/recvfrom and source address reporting
build "$here/syscalls/sendto_recvfrom.S" "$tmp/sendto_recvfrom"
set +e; ( cd "$tmp" && "$runner" ./sendto_recvfrom ); rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sendto_recvfrom failed: exit=$rc" >&2; exit 1; }
echo "ok sendto_recvfrom: exit=$rc"

# sendmsg_recvmsg: msghdr/iovec scatter-gather socket transfers
build "$here/syscalls/sendmsg_recvmsg.S" "$tmp/sendmsg_recvmsg"
set +e; ( cd "$tmp" && "$runner" ./sendmsg_recvmsg ); rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sendmsg_recvmsg failed: exit=$rc" >&2; exit 1; }
echo "ok sendmsg_recvmsg: exit=$rc"

# shebang: interpreter argv/envp rewriting, nested error paths and execve path
build "$here/syscalls/shebang_interp.S" "$tmp/shebang_interp"
build "$here/syscalls/shebang_main.S" "$tmp/shebang_main"
printf '#!./shebang_interp -opt -x\nignored body\n' > "$tmp/script.sh"
printf 'not an elf\n' > "$tmp/bad_script"
printf '#!./loopB\n' > "$tmp/loopA"
printf '#!./loopA\n' > "$tmp/loopB"
printf '#!./no_such_interp\n' > "$tmp/missing_interp.sh"
set +e; ( cd "$tmp" && "$runner" ./shebang_main ); rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "shebang failed: exit=$rc" >&2; exit 1; }
echo "ok shebang: exit=$rc"

# file_meta: fcntl/F_DUPFD/F_GETFL/F_SETFL/O_APPEND, truncate/ftruncate, fsync
build "$here/syscalls/file_meta.S" "$tmp/file_meta"
set +e; ( cd "$tmp" && "$runner" ./file_meta ); rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "file_meta failed: exit=$rc" >&2; exit 1; }
echo "ok file_meta: exit=$rc"

# pread_pwrite: positioned file I/O without changing the shared file offset
build "$here/syscalls/pread_pwrite.S" "$tmp/pread_pwrite"
set +e; ( cd "$tmp" && "$runner" ./pread_pwrite ); rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "pread_pwrite failed: exit=$rc" >&2; exit 1; }
echo "ok pread_pwrite: exit=$rc"

# preadv_pwritev: positioned iovec gather/scatter file I/O preserving offset
build "$here/syscalls/preadv_pwritev.S" "$tmp/preadv_pwritev"
set +e; ( cd "$tmp" && "$runner" ./preadv_pwritev ); rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "preadv_pwritev failed: exit=$rc" >&2; exit 1; }
echo "ok preadv_pwritev: exit=$rc"

# preadv2_pwritev2: RWF_* flags, -1 current offset and positioned I/O invariants
build "$here/syscalls/preadv2.S" "$tmp/preadv2"
set +e; ( cd "$tmp" && "$runner" ./preadv2 ); rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "preadv2 failed: exit=$rc" >&2; exit 1; }
echo "ok preadv2: exit=$rc"

# ioctl: FIONREAD/FIOCLEX/FIONCLEX/FIONBIO and validation paths
build "$here/syscalls/ioctl.S" "$tmp/ioctl"
set +e; ( cd "$tmp" && "$runner" ./ioctl ); rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "ioctl failed: exit=$rc" >&2; exit 1; }
echo "ok ioctl: exit=$rc"

# membarrier: query/registration/private expedited flags and validation
build "$here/syscalls/membarrier.S" "$tmp/membarrier"
set +e; ( cd "$tmp" && "$runner" ./membarrier ); rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "membarrier failed: exit=$rc" >&2; exit 1; }
echo "ok membarrier: exit=$rc"

# file_advice: readahead/fadvise64/sync_file_range validation
build "$here/syscalls/file_advice.S" "$tmp/file_advice"
set +e; ( cd "$tmp" && "$runner" ./file_advice ); rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "file_advice failed: exit=$rc" >&2; exit 1; }
echo "ok file_advice: exit=$rc"

# sendmmsg_recvmmsg: 64-byte mmsghdr vectors, msg_len and partial returns
build "$here/syscalls/sendmmsg_recvmmsg.S" "$tmp/sendmmsg_recvmmsg"
set +e; "$runner" "$tmp/sendmmsg_recvmmsg"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sendmmsg_recvmmsg failed: exit=$rc" >&2; exit 1; }
echo "ok sendmmsg_recvmmsg: exit=$rc"

# memfd_seals: F_ADD_SEALS/F_GET_SEALS and shrink/grow/write enforcement
build "$here/syscalls/memfd_seals.S" "$tmp/memfd_seals"
set +e; "$runner" "$tmp/memfd_seals"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "memfd_seals failed: exit=$rc" >&2; exit 1; }
echo "ok memfd_seals: exit=$rc"

# memfd_secret: secret anonymous fd creation, I/O and validation (QEMU self-skip)
build "$here/syscalls/memfd_secret.S" "$tmp/memfd_secret"
set +e; "$runner" "$tmp/memfd_secret"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "memfd_secret failed: exit=$rc" >&2; exit 1; }
echo "ok memfd_secret: exit=$rc"

# mincore: page-aligned vector residency writes and validation errors
build "$here/syscalls/mincore.S" "$tmp/mincore"
set +e; "$runner" "$tmp/mincore"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "mincore failed: exit=$rc" >&2; exit 1; }
echo "ok mincore: exit=$rc"

# mremap: shrink/move/fixed/dontunmap and address/size/flag validation
build "$here/syscalls/mremap.S" "$tmp/mremap"
set +e; "$runner" "$tmp/mremap"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "mremap failed: exit=$rc" >&2; exit 1; }
echo "ok mremap: exit=$rc"

# process_madvise: pidfd/iovec DONTNEED zeroing and advice validation (QEMU self-skip)
build "$here/syscalls/process_madvise.S" "$tmp/process_madvise"
set +e; "$runner" "$tmp/process_madvise"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "process_madvise failed: exit=$rc" >&2; exit 1; }
echo "ok process_madvise: exit=$rc"

# getrlimit/setrlimit: default/updated limits and validation
build "$here/syscalls/rlimit.S" "$tmp/rlimit"
set +e; "$runner" "$tmp/rlimit"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "rlimit failed: exit=$rc" >&2; exit 1; }
echo "ok rlimit: exit=$rc"

# futex_waitv: waiter vector validation, mismatch/timeout and errors (QEMU self-skip)
build "$here/syscalls/futex_waitv.S" "$tmp/futex_waitv"
set +e; "$runner" "$tmp/futex_waitv"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "futex_waitv failed: exit=$rc" >&2; exit 1; }
echo "ok futex_waitv: exit=$rc"

# futex2: futex_wake/futex_wait/futex_requeue waiter enqueue/wake/migration (QEMU self-skip)
build "$here/syscalls/futex2.S" "$tmp/futex2"
set +e; "$runner" "$tmp/futex2"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "futex2 failed: exit=$rc" >&2; exit 1; }
echo "ok futex2: exit=$rc"

# landlock: create_ruleset/add_rule/restrict_self core (QEMU self-skip)
build "$here/syscalls/landlock.S" "$tmp/landlock"
set +e; "$runner" "$tmp/landlock"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "landlock failed: exit=$rc" >&2; exit 1; }
echo "ok landlock: exit=$rc"

# io_uring: setup/enter/register core (QEMU self-skip)
build "$here/syscalls/io_uring.S" "$tmp/io_uring"
set +e; "$runner" "$tmp/io_uring"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "io_uring failed: exit=$rc" >&2; exit 1; }
echo "ok io_uring: exit=$rc"

# mount API: open_tree/move_mount/fsopen/fsconfig/fsmount/fspick/mount_setattr core (QEMU self-skip)
build "$here/syscalls/mount_api.S" "$tmp/mount_api"
set +e; "$runner" "$tmp/mount_api"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "mount_api failed: exit=$rc" >&2; exit 1; }
echo "ok mount_api: exit=$rc"

# statmount/listmount: mount metadata and mount-id listing core (QEMU self-skip)
build "$here/syscalls/statmount.S" "$tmp/statmount"
set +e; "$runner" "$tmp/statmount"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "statmount failed: exit=$rc" >&2; exit 1; }
echo "ok statmount: exit=$rc"

# lsm: get_self_attr/set_self_attr/list_modules core (QEMU self-skip)
build "$here/syscalls/lsm.S" "$tmp/lsm"
set +e; "$runner" "$tmp/lsm"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "lsm failed: exit=$rc" >&2; exit 1; }
echo "ok lsm: exit=$rc"

# memory extras: process_mrelease/set_mempolicy_home_node/cachestat/map_shadow_stack core (QEMU self-skip)
build "$here/syscalls/memory_extras.S" "$tmp/memory_extras"
set +e; "$runner" "$tmp/memory_extras"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "memory_extras failed: exit=$rc" >&2; exit 1; }
echo "ok memory_extras: exit=$rc"

# mempolicy: mbind/get_mempolicy/set_mempolicy core (QEMU self-skip)
build "$here/syscalls/mempolicy.S" "$tmp/mempolicy"
set +e; "$runner" "$tmp/mempolicy"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "mempolicy failed: exit=$rc" >&2; exit 1; }
echo "ok mempolicy: exit=$rc"

# process_meta: ioprio_set/get, capget/capset and personality core (QEMU self-skip)
build "$here/syscalls/process_meta.S" "$tmp/process_meta"
set +e; "$runner" "$tmp/process_meta"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "process_meta failed: exit=$rc" >&2; exit 1; }
echo "ok process_meta: exit=$rc"

# time64: aliases 403-423 for supported 64-bit-time handlers (QEMU self-skip)
build "$here/syscalls/time64.S" "$tmp/time64"
set +e; "$runner" "$tmp/time64"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "time64 failed: exit=$rc" >&2; exit 1; }
echo "ok time64: exit=$rc"

# process_control: unshare/pkey/seccomp/reboot/swapon/swapoff/vhangup core
build "$here/syscalls/process_control.S" "$tmp/process_control"
set +e; "$runner" "$tmp/process_control"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "process_control failed: exit=$rc" >&2; exit 1; }
echo "ok process_control: exit=$rc"

# fs_misc: mknodat/linkat/utimensat(+64)/acct/migrate_pages/remap/nfsservctl
build "$here/syscalls/fs_misc.S" "$tmp/fs_misc"
set +e; "$runner" "$tmp/fs_misc"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "fs_misc failed: exit=$rc" >&2; exit 1; }
echo "ok fs_misc: exit=$rc"

# aio: legacy AIO setup/submit/cancel/getevents/pgetevents core (QEMU self-skip)
build "$here/syscalls/aio.S" "$tmp/aio"
set +e; "$runner" "$tmp/aio"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "aio failed: exit=$rc" >&2; exit 1; }
echo "ok aio: exit=$rc"

# misc2: lookup_dcookie/mount/umount2/restart/clock_adjtime/kcmp core
build "$here/syscalls/misc2.S" "$tmp/misc2"
set +e; "$runner" "$tmp/misc2"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "misc2 failed: exit=$rc" >&2; exit 1; }
echo "ok misc2: exit=$rc"

# keys_handles: add_key/request_key/keyctl, name_to_handle_at/open_by_handle_at, adjtimex core
build "$here/syscalls/keys_handles.S" "$tmp/keys_handles"
set +e; "$runner" "$tmp/keys_handles"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "keys_handles failed: exit=$rc" >&2; exit 1; }
echo "ok keys_handles: exit=$rc"

# admin: chroot/pivot_root/setns/ptrace/syslog/quotactl/kexec/modules/move_pages core
build "$here/syscalls/admin.S" "$tmp/admin"
set +e; "$runner" "$tmp/admin"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "admin failed: exit=$rc" >&2; exit 1; }
echo "ok admin: exit=$rc"

# sysv_ipc: msg/sem/shm SysV IPC core (QEMU self-skip)
build_wide "$here/syscalls/sysv_ipc.S" "$tmp/sysv_ipc"
set +e; "$runner" "$tmp/sysv_ipc"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sysv_ipc failed: exit=$rc" >&2; exit 1; }
echo "ok sysv_ipc: exit=$rc"

# fd_suite: POSIX message queues, fanotify, userfaultfd, bpf and perf_event_open core
build_wide "$here/syscalls/fd_suite.S" "$tmp/fd_suite"
set +e; "$runner" "$tmp/fd_suite"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "fd_suite failed: exit=$rc" >&2; exit 1; }
echo "ok fd_suite: exit=$rc"

# utsname: sethostname/setdomainname privilege checks and uname stability
build "$here/syscalls/utsname.S" "$tmp/utsname"
set +e; "$runner" "$tmp/utsname"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "utsname failed: exit=$rc" >&2; exit 1; }
echo "ok utsname: exit=$rc"

# sendfile_sync: sendfile file/socket copy, explicit offsets, sync/syncfs
build "$here/syscalls/sendfile_sync.S" "$tmp/sendfile_sync"
set +e; ( cd "$tmp" && "$runner" ./sendfile_sync ); rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sendfile_sync failed: exit=$rc" >&2; exit 1; }
echo "ok sendfile_sync: exit=$rc"

# splice: vmsplice/splice/tee pipe/file transfers, offsets, flags and EOF/EAGAIN
build "$here/syscalls/splice.S" "$tmp/splice"
set +e; ( cd "$tmp" && "$runner" ./splice ); rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "splice failed: exit=$rc" >&2; exit 1; }
echo "ok splice: exit=$rc"

# inotify: init1/add_watch/rm_watch events, record layout and validation
build "$here/syscalls/inotify.S" "$tmp/inotify"
set +e; ( cd "$tmp" && "$runner" ./inotify ); rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "inotify failed: exit=$rc" >&2; exit 1; }
echo "ok inotify: exit=$rc"

# posix_timer: timer_create/settime/gettime/getoverrun/delete lifecycle
build "$here/syscalls/posix_timer.S" "$tmp/posix_timer"
set +e; "$runner" "$tmp/posix_timer"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "posix_timer failed: exit=$rc" >&2; exit 1; }
echo "ok posix_timer: exit=$rc"

# xattr: path/fd xattr set/get/list/remove, flags and size queries
build "$here/syscalls/xattr.S" "$tmp/xattr"
set +e; ( cd "$tmp" && "$runner" ./xattr ); rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "xattr failed: exit=$rc" >&2; exit 1; }
echo "ok xattr: exit=$rc"

# clock_set: clock_settime/settimeofday privilege checks and read paths
build "$here/syscalls/clock_set.S" "$tmp/clock_set"
set +e; "$runner" "$tmp/clock_set"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "clock_set failed: exit=$rc" >&2; exit 1; }
echo "ok clock_set: exit=$rc"

# fallocate: allocation/extend, KEEP_SIZE, PUNCH_HOLE and ZERO_RANGE
build "$here/syscalls/fallocate.S" "$tmp/fallocate"
set +e; ( cd "$tmp" && "$runner" ./fallocate ); rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "fallocate failed: exit=$rc" >&2; exit 1; }
echo "ok fallocate: exit=$rc"

# msync: shared file mapping writeback and msync validation
build "$here/syscalls/msync.S" "$tmp/msync"
set +e; ( cd "$tmp" && "$runner" ./msync ); rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "msync failed: exit=$rc" >&2; exit 1; }
echo "ok msync: exit=$rc"

# madvise: page/advice validation and DONTNEED page zeroing
build "$here/syscalls/madvise.S" "$tmp/madvise"
set +e; ( cd "$tmp" && "$runner" ./madvise ); rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "madvise failed: exit=$rc" >&2; exit 1; }
echo "ok madvise: exit=$rc"

# mlock: mlock/munlock resident-memory no-op semantics
build "$here/syscalls/mlock.S" "$tmp/mlock"
set +e; ( cd "$tmp" && "$runner" ./mlock ); rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "mlock failed: exit=$rc" >&2; exit 1; }
echo "ok mlock: exit=$rc"

# gettimeofday: deterministic timeval/tz output and NULL pointer combinations
build "$here/syscalls/gettimeofday.S" "$tmp/gettimeofday"
set +e; ( cd "$tmp" && "$runner" ./gettimeofday ); rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "gettimeofday failed: exit=$rc" >&2; exit 1; }
echo "ok gettimeofday: exit=$rc"

# sched_attr: sched_setattr/sched_getattr layout, nice and validation
build "$here/syscalls/sched_attr.S" "$tmp/sched_attr"
set +e; ( cd "$tmp" && "$runner" ./sched_attr ); rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sched_attr failed: exit=$rc" >&2; exit 1; }
echo "ok sched_attr: exit=$rc"

# ELF loader positive and negative tests
python3 "$here/elf/elf_tests.py" "$runner"


# fp: scalar D-register arithmetic/conversions plus 16-byte vector add/eor/orr
build "$here/fp/fp.S" "$tmp/fp"
set +e; "$runner" "$tmp/fp"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "fp failed: exit=$rc" >&2; exit 1; }
echo "ok fp: exit=$rc"


# signals: rt_sigaction/rt_sigprocmask/kill/getppid syscall ABI smoke test
build "$here/signals/signals.S" "$tmp/signals"
set +e; "$runner" "$tmp/signals"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "signals failed: exit=$rc" >&2; exit 1; }
echo "ok signals: exit=$rc"


# arm64-demo compiler -> ELF -> arm64-run exit code checks
demo="$root/arm64-demo/.lake/build/bin/compile"
if [ -x "$demo" ]; then
  "$demo" 2 3 add 4 mul > "$tmp/demo1.elf"
  set +e; "$runner" "$tmp/demo1.elf"; rc=$?; set -e
  [ "$rc" -eq 20 ] || { echo "demo1 expected exit 20, got $rc" >&2; exit 1; }
  "$demo" 5 neg 3 add > "$tmp/demo2.elf"
  set +e; "$runner" "$tmp/demo2.elf"; rc=$?; set -e
  [ "$rc" -eq 254 ] || { echo "demo2 expected exit 254, got $rc" >&2; exit 1; }
  echo "ok demo: 2 cases"
fi


# fp2: FABS/FNEG/FSQRT/FMAX/FMIN/FMADD/FMSUB, BIC/ORN/EON/BICS, vector SUB/AND/BIC
build "$here/fp/fp2.S" "$tmp/fp2"
set +e; "$runner" "$tmp/fp2"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "fp2 failed: exit=$rc" >&2; exit 1; }
echo "ok fp2: exit=$rc"


# C: clang -O2 compiled C function linked with AArch64 _start wrapper
if command -v clang >/dev/null 2>&1 && command -v ld.lld >/dev/null 2>&1; then
  clang --target=aarch64-linux-gnu -O2 -ffreestanding -c "$here/c/compute.c" -o "$tmp/compute.o"
  clang --target=aarch64-linux-gnu -c "$here/c/start.S" -o "$tmp/start.o"
  ld.lld -m aarch64linux -T "$here/hello/arm64.ld" "$tmp/start.o" "$tmp/compute.o" -o "$tmp/c.elf"
  set +e; "$runner" "$tmp/c.elf"; rc=$?; set -e
  [ "$rc" -eq 0 ] || { echo "c example failed: exit=$rc" >&2; exit 1; }
  echo "ok c: exit=$rc"

  # Larger clang -O2 C example: sum of squares uses UMULH/MADD W/EXTR inside 64-bit math.
  clang --target=aarch64-linux-gnu -O2 -ffreestanding -fno-stack-protector -c "$here/c/sumsq.c" -o "$tmp/sumsq.o"
  clang --target=aarch64-linux-gnu -c "$here/c/sumsq_start.S" -o "$tmp/sumsq_start.o"
  ld.lld -m aarch64linux -T "$here/hello/arm64.ld" "$tmp/sumsq_start.o" "$tmp/sumsq.o" -o "$tmp/sumsq.elf"
  set +e; "$runner" "$tmp/sumsq.elf"; rc=$?; set -e
  [ "$rc" -eq 0 ] || { echo "c sumsq failed: exit=$rc" >&2; exit 1; }
  echo "ok c-sumsq: exit=$rc"

  # clang -O2 C array sum (uses MOVZ W, data segment loads, loops).
  clang --target=aarch64-linux-gnu -O2 -ffreestanding -fno-stack-protector -c "$here/c/array.c" -o "$tmp/array.o"
  clang --target=aarch64-linux-gnu -c "$here/c/array_start.S" -o "$tmp/array_start.o"
  ld.lld -m aarch64linux -T "$here/hello/arm64.ld" "$tmp/array_start.o" "$tmp/array.o" -o "$tmp/array.elf"
  set +e; "$runner" "$tmp/array.elf"; rc=$?; set -e
  [ "$rc" -eq 0 ] || { echo "c array failed: exit=$rc" >&2; exit 1; }
  echo "ok c-array: exit=$rc"

  # Larger real-program validation: quicksort + CRC32 + SHA-256 + matmul in C (O2/O3).
  for ropt in O2 O3; do
    clang --target=aarch64-linux-gnu -$ropt -ffreestanding -fno-stack-protector -c "$here/c/realprog.c" -o "$tmp/realprog_$ropt.o"
    clang --target=aarch64-linux-gnu -c "$here/c/realprog_start.S" -o "$tmp/realprog_start.o"
    ld.lld -m aarch64linux -T "$here/hello/arm64.ld" "$tmp/realprog_start.o" "$tmp/realprog_$ropt.o" -o "$tmp/realprog_$ropt.elf"
    set +e; "$runner" "$tmp/realprog_$ropt.elf"; rc=$?; set -e
    [ "$rc" -eq 0 ] || { echo "c realprog-$ropt failed: exit=$rc" >&2; exit 1; }
    echo "ok c-realprog-$ropt: exit=$rc"
  done

  # Realistic freestanding C static program using regular files, read/write/lseek,
  # MAP_SHARED coherence/writeback and MAP_PRIVATE non-writeback.
  clang --target=aarch64-linux-gnu -O2 -ffreestanding -fno-stack-protector -c "$here/c/file_shared.c" -o "$tmp/file_shared.o"
  clang --target=aarch64-linux-gnu -c "$here/c/file_shared_start.S" -o "$tmp/file_shared_start.o"
  ld.lld -m aarch64linux -T "$here/hello/arm64.ld" "$tmp/file_shared_start.o" "$tmp/file_shared.o" -o "$tmp/file_shared.elf"
  set +e; ( cd "$tmp" && "$runner" ./file_shared.elf ); rc=$?; set -e
  [ "$rc" -eq 0 ] || { echo "c file-shared failed: exit=$rc" >&2; exit 1; }
  echo "ok c-file-shared: exit=$rc"

  # Realistic freestanding C static program: statx + eventfd + epoll event loop.
  clang --target=aarch64-linux-gnu -O2 -ffreestanding -fno-stack-protector -c "$here/c/epoll_statx.c" -o "$tmp/epoll_statx.o"
  clang --target=aarch64-linux-gnu -c "$here/c/epoll_statx_start.S" -o "$tmp/epoll_statx_start.o"
  ld.lld -m aarch64linux -T "$here/hello/arm64.ld" "$tmp/epoll_statx_start.o" "$tmp/epoll_statx.o" -o "$tmp/epoll_statx.elf"
  set +e; ( cd "$tmp" && "$runner" ./epoll_statx.elf ); rc=$?; set -e
  [ "$rc" -eq 0 ] || { echo "c epoll-statx failed: exit=$rc" >&2; exit 1; }
  echo "ok c-epoll-statx: exit=$rc"

  # Realistic freestanding C static program: loopback TCP-style server/client
  # sockets, socketpair and socket options.
  clang --target=aarch64-linux-gnu -O2 -ffreestanding -fno-stack-protector -c "$here/c/socket_echo.c" -o "$tmp/socket_echo.o"
  clang --target=aarch64-linux-gnu -c "$here/c/socket_echo_start.S" -o "$tmp/socket_echo_start.o"
  ld.lld -m aarch64linux -T "$here/hello/arm64.ld" "$tmp/socket_echo_start.o" "$tmp/socket_echo.o" -o "$tmp/socket_echo.elf"
  set +e; ( cd "$tmp" && "$runner" ./socket_echo.elf ); rc=$?; set -e
  [ "$rc" -eq 0 ] || { echo "c socket-echo failed: exit=$rc" >&2; exit 1; }
  echo "ok c-socket-echo: exit=$rc"

  # Realistic freestanding C static program: loopback HTTP/1.1 server and two
  # clients driven by epoll with partial request accumulation and path routing.
  clang --target=aarch64-linux-gnu -O2 -fno-vectorize -fno-slp-vectorize -fno-jump-tables -ffreestanding -fno-stack-protector -c "$here/c/http_server.c" -o "$tmp/http_server.o"
  clang --target=aarch64-linux-gnu -c "$here/c/http_server_start.S" -o "$tmp/http_server_start.o"
  ld.lld -m aarch64linux -T "$here/hello/arm64.ld" "$tmp/http_server_start.o" "$tmp/http_server.o" -o "$tmp/http_server.elf"
  set +e; ( cd "$tmp" && "$runner" ./http_server.elf ); rc=$?; set -e
  [ "$rc" -eq 0 ] || { echo "c http-server failed: exit=$rc" >&2; exit 1; }
  echo "ok c-http-server: exit=$rc"

  # Realistic freestanding C static program: signalfd4 + blocked signals + epoll.
  clang --target=aarch64-linux-gnu -O2 -fno-vectorize -fno-slp-vectorize -ffreestanding -fno-stack-protector -c "$here/c/signalfd_signal.c" -o "$tmp/signalfd_signal.o"
  clang --target=aarch64-linux-gnu -c "$here/c/signalfd_signal_start.S" -o "$tmp/signalfd_signal_start.o"
  ld.lld -m aarch64linux -T "$here/hello/arm64.ld" "$tmp/signalfd_signal_start.o" "$tmp/signalfd_signal.o" -o "$tmp/signalfd_signal.elf"
  set +e; ( cd "$tmp" && "$runner" ./signalfd_signal.elf ); rc=$?; set -e
  [ "$rc" -eq 0 ] || { echo "c signalfd-signal failed: exit=$rc" >&2; exit 1; }
  echo "ok c-signalfd-signal: exit=$rc"

  # Realistic freestanding C static program: timerfd + virtual-time epoll waits.
  clang --target=aarch64-linux-gnu -O2 -fno-vectorize -fno-slp-vectorize -ffreestanding -fno-stack-protector -c "$here/c/timerfd_timer.c" -o "$tmp/timerfd_timer.o"
  clang --target=aarch64-linux-gnu -c "$here/c/timerfd_timer_start.S" -o "$tmp/timerfd_timer_start.o"
  ld.lld -m aarch64linux -T "$here/hello/arm64.ld" "$tmp/timerfd_timer_start.o" "$tmp/timerfd_timer.o" -o "$tmp/timerfd_timer.elf"
  set +e; ( cd "$tmp" && "$runner" ./timerfd_timer.elf ); rc=$?; set -e
  [ "$rc" -eq 0 ] || { echo "c timerfd-timer failed: exit=$rc" >&2; exit 1; }
  echo "ok c-timerfd-timer: exit=$rc"

  # Realistic freestanding C static program: coherent clocks + nanosleep + timerfd.
  clang --target=aarch64-linux-gnu -O2 -fno-vectorize -fno-slp-vectorize -ffreestanding -fno-stack-protector -c "$here/c/clock_time.c" -o "$tmp/clock_time.o"
  clang --target=aarch64-linux-gnu -c "$here/c/clock_time_start.S" -o "$tmp/clock_time_start.o"
  ld.lld -m aarch64linux -T "$here/hello/arm64.ld" "$tmp/clock_time_start.o" "$tmp/clock_time.o" -o "$tmp/clock_time.elf"
  set +e; ( cd "$tmp" && "$runner" ./clock_time.elf ); rc=$?; set -e
  [ "$rc" -eq 0 ] || { echo "c clock-time failed: exit=$rc" >&2; exit 1; }
  echo "ok c-clock-time: exit=$rc"

  # Realistic freestanding C static program: nanosleep + POSIX interval timers.
  clang --target=aarch64-linux-gnu -O2 -fno-vectorize -fno-slp-vectorize -ffreestanding -fno-stack-protector -c "$here/c/itimer_signal.c" -o "$tmp/itimer_signal.o"
  clang --target=aarch64-linux-gnu -c "$here/c/itimer_signal_start.S" -o "$tmp/itimer_signal_start.o"
  ld.lld -m aarch64linux -T "$here/hello/arm64.ld" "$tmp/itimer_signal_start.o" "$tmp/itimer_signal.o" -o "$tmp/itimer_signal.elf"
  set +e; ( cd "$tmp" && "$runner" ./itimer_signal.elf ); rc=$?; set -e
  [ "$rc" -eq 0 ] || { echo "c itimer-signal failed: exit=$rc" >&2; exit 1; }
  echo "ok c-itimer-signal: exit=$rc"

  # Realistic freestanding C static program: rt_sigpending + rt_sigtimedwait.
  clang --target=aarch64-linux-gnu -O2 -fno-vectorize -fno-slp-vectorize -ffreestanding -fno-stack-protector -c "$here/c/sigtimedwait_signal.c" -o "$tmp/sigtimedwait_signal.o"
  clang --target=aarch64-linux-gnu -c "$here/c/sigtimedwait_signal_start.S" -o "$tmp/sigtimedwait_signal_start.o"
  ld.lld -m aarch64linux -T "$here/hello/arm64.ld" "$tmp/sigtimedwait_signal_start.o" "$tmp/sigtimedwait_signal.o" -o "$tmp/sigtimedwait_signal.elf"
  set +e; ( cd "$tmp" && "$runner" ./sigtimedwait_signal.elf ); rc=$?; set -e
  [ "$rc" -eq 0 ] || { echo "c sigtimedwait-signal failed: exit=$rc" >&2; exit 1; }
  echo "ok c-sigtimedwait-signal: exit=$rc"

  # Realistic freestanding C static program: rt_sigsuspend + handler/mask restore.
  clang --target=aarch64-linux-gnu -O2 -fno-vectorize -fno-slp-vectorize -ffreestanding -fno-stack-protector -fno-pic -fno-pie -c "$here/c/sigsuspend_signal.c" -o "$tmp/sigsuspend_signal.o"
  clang --target=aarch64-linux-gnu -c "$here/c/sigsuspend_signal_start.S" -o "$tmp/sigsuspend_signal_start.o"
  ld.lld -m aarch64linux -T "$here/hello/arm64.ld" "$tmp/sigsuspend_signal_start.o" "$tmp/sigsuspend_signal.o" -o "$tmp/sigsuspend_signal.elf"
  set +e; ( cd "$tmp" && "$runner" ./sigsuspend_signal.elf ); rc=$?; set -e
  [ "$rc" -eq 0 ] || { echo "c sigsuspend-signal failed: exit=$rc" >&2; exit 1; }
  echo "ok c-sigsuspend-signal: exit=$rc"

  # Realistic freestanding C static program: renameat + renameat2 path semantics.
  clang --target=aarch64-linux-gnu -O2 -fno-vectorize -fno-slp-vectorize -ffreestanding -fno-stack-protector -c "$here/c/rename_path.c" -o "$tmp/rename_path.o"
  clang --target=aarch64-linux-gnu -c "$here/c/rename_path_start.S" -o "$tmp/rename_path_start.o"
  ld.lld -m aarch64linux -T "$here/hello/arm64.ld" "$tmp/rename_path_start.o" "$tmp/rename_path.o" -o "$tmp/rename_path.elf"
  set +e; ( cd "$tmp" && "$runner" ./rename_path.elf ); rc=$?; set -e
  [ "$rc" -eq 0 ] || { echo "c rename-path failed: exit=$rc" >&2; exit 1; }
  echo "ok c-rename-path: exit=$rc"

  # Realistic freestanding C static program: umask + times + getrusage + sysinfo.
  clang --target=aarch64-linux-gnu -O2 -fno-vectorize -fno-slp-vectorize -ffreestanding -fno-stack-protector -c "$here/c/resource_info.c" -o "$tmp/resource_info.o"
  clang --target=aarch64-linux-gnu -c "$here/c/resource_info_start.S" -o "$tmp/resource_info_start.o"
  ld.lld -m aarch64linux -T "$here/hello/arm64.ld" "$tmp/resource_info_start.o" "$tmp/resource_info.o" -o "$tmp/resource_info.elf"
  set +e; ( cd "$tmp" && "$runner" ./resource_info.elf ); rc=$?; set -e
  [ "$rc" -eq 0 ] || { echo "c resource-info failed: exit=$rc" >&2; exit 1; }
  echo "ok c-resource-info: exit=$rc"

  # Realistic freestanding C static program: uname + new_utsname layout.
  clang --target=aarch64-linux-gnu -O2 -fno-vectorize -fno-slp-vectorize -ffreestanding -fno-stack-protector -c "$here/c/uname_info.c" -o "$tmp/uname_info.o"
  clang --target=aarch64-linux-gnu -c "$here/c/uname_info_start.S" -o "$tmp/uname_info_start.o"
  ld.lld -m aarch64linux -T "$here/hello/arm64.ld" "$tmp/uname_info_start.o" "$tmp/uname_info.o" -o "$tmp/uname_info.elf"
  set +e; ( cd "$tmp" && "$runner" ./uname_info.elf ); rc=$?; set -e
  [ "$rc" -eq 0 ] || { echo "c uname-info failed: exit=$rc" >&2; exit 1; }
  echo "ok c-uname-info: exit=$rc"

  # Realistic freestanding C static program: CPU affinity, yield and getcpu.
  clang --target=aarch64-linux-gnu -O2 -fno-vectorize -fno-slp-vectorize -ffreestanding -fno-stack-protector -c "$here/c/cpu_affinity.c" -o "$tmp/cpu_affinity.o"
  clang --target=aarch64-linux-gnu -c "$here/c/cpu_affinity_start.S" -o "$tmp/cpu_affinity_start.o"
  ld.lld -m aarch64linux -T "$here/hello/arm64.ld" "$tmp/cpu_affinity_start.o" "$tmp/cpu_affinity.o" -o "$tmp/cpu_affinity.elf"
  set +e; ( cd "$tmp" && "$runner" ./cpu_affinity.elf ); rc=$?; set -e
  [ "$rc" -eq 0 ] || { echo "c cpu-affinity failed: exit=$rc" >&2; exit 1; }
  echo "ok c-cpu-affinity: exit=$rc"

  # Realistic freestanding C static program: process credentials + groups.
  clang --target=aarch64-linux-gnu -O2 -fno-vectorize -fno-slp-vectorize -ffreestanding -fno-stack-protector -c "$here/c/cred_process.c" -o "$tmp/cred_process.o"
  clang --target=aarch64-linux-gnu -c "$here/c/cred_process_start.S" -o "$tmp/cred_process_start.o"
  ld.lld -m aarch64linux -T "$here/hello/arm64.ld" "$tmp/cred_process_start.o" "$tmp/cred_process.o" -o "$tmp/cred_process.elf"
  set +e; ( cd "$tmp" && "$runner" ./cred_process.elf ); rc=$?; set -e
  [ "$rc" -eq 0 ] || { echo "c cred-process failed: exit=$rc" >&2; exit 1; }
  echo "ok c-cred-process: exit=$rc"

  # Realistic freestanding C static program: ppoll + pselect6 multiplexing.
  clang --target=aarch64-linux-gnu -O2 -fno-vectorize -fno-slp-vectorize -ffreestanding -fno-stack-protector -c "$here/c/poll_select.c" -o "$tmp/poll_select.o"
  clang --target=aarch64-linux-gnu -c "$here/c/poll_select_start.S" -o "$tmp/poll_select_start.o"
  ld.lld -m aarch64linux -T "$here/hello/arm64.ld" "$tmp/poll_select_start.o" "$tmp/poll_select.o" -o "$tmp/poll_select.elf"
  set +e; ( cd "$tmp" && "$runner" ./poll_select.elf ); rc=$?; set -e
  [ "$rc" -eq 0 ] || { echo "c poll-select failed: exit=$rc" >&2; exit 1; }
  echo "ok c-poll-select: exit=$rc"

  # SVE2 auto-vectorized C kernels (scalar+scalar SVE memory, FMAD, FP compare/select).
  for ropt in O2 O3; do
    clang --target=aarch64-linux-gnu -march=armv8.5-a+sve2 -$ropt -ffreestanding -fno-stack-protector -c "$here/c/realprog_sve.c" -o "$tmp/realprog_sve_$ropt.o"
    clang --target=aarch64-linux-gnu -c "$here/c/realprog_sve_start.S" -o "$tmp/realprog_sve_start.o"
    ld.lld -m aarch64linux -T "$here/hello/arm64.ld" "$tmp/realprog_sve_start.o" "$tmp/realprog_sve_$ropt.o" -o "$tmp/realprog_sve_$ropt.elf"
    set +e; "$runner" "$tmp/realprog_sve_$ropt.elf"; rc=$?; set -e
    [ "$rc" -eq 0 ] || { echo "c realprog_sve-$ropt failed: exit=$rc" >&2; exit 1; }
    echo "ok c-realprog-sve-$ropt: exit=$rc"
  done

  # clang -O2 C single-precision float example (S-register FNMSUB).
  clang --target=aarch64-linux-gnu -O2 -ffreestanding -c "$here/c/mixf.c" -o "$tmp/mixf.o"
  clang --target=aarch64-linux-gnu -c "$here/c/mixf_start.S" -o "$tmp/mixf_start.o"
  ld.lld -m aarch64linux -T "$here/hello/arm64.ld" "$tmp/mixf_start.o" "$tmp/mixf.o" -o "$tmp/mixf.elf"
  set +e; "$runner" "$tmp/mixf.elf"; rc=$?; set -e
  [ "$rc" -eq 0 ] || { echo "c mixf failed: exit=$rc" >&2; exit 1; }
  echo "ok c-mixf: exit=$rc"

  # clang -O3 auto-vectorized C example (LDP/STP Q, SADDW/SADDW2, ADDP, MOVI zero).
  clang --target=aarch64-linux-gnu -O3 -ffreestanding -fno-stack-protector -c "$here/c/simd.c" -o "$tmp/simd.o"
  clang --target=aarch64-linux-gnu -O3 -ffreestanding -fno-stack-protector -c "$here/c/simd_main.c" -o "$tmp/simd_main.o"
  clang --target=aarch64-linux-gnu -c "$here/c/simd_start.S" -o "$tmp/simd_start.o"
  ld.lld -m aarch64linux -T "$here/hello/arm64.ld" "$tmp/simd_start.o" "$tmp/simd_main.o" "$tmp/simd.o" -o "$tmp/simd.elf"
  set +e; "$runner" "$tmp/simd.elf"; rc=$?; set -e
  [ "$rc" -eq 0 ] || { echo "c simd failed: exit=$rc" >&2; exit 1; }
  echo "ok c-simd: exit=$rc"

  # clang -O3 auto-vectorized clamp/scale/select_max C example:
  # SMAX/SMIN, SSRA, MOVI immediate, vector compare/select loops.
  clang --target=aarch64-linux-gnu -O3 -ffreestanding -fno-stack-protector -c "$here/c/vecops.c" -o "$tmp/vecops.o"
  clang --target=aarch64-linux-gnu -c "$here/c/vecops_start.S" -o "$tmp/vecops_start.o"
  ld.lld -m aarch64linux -T "$here/hello/arm64.ld" "$tmp/vecops_start.o" "$tmp/vecops.o" -o "$tmp/vecops.elf"
  set +e; "$runner" "$tmp/vecops.elf"; rc=$?; set -e
  [ "$rc" -eq 0 ] || { echo "c vecops failed: exit=$rc" >&2; exit 1; }
  echo "ok c-vecops: exit=$rc"


  # clang -O3 auto-vectorized float scale/convert/mix C example:
  # vector FMLA, FCVTZS, FNEG, LDP/STP Q.
  clang --target=aarch64-linux-gnu -O3 -ffreestanding -fno-stack-protector -c "$here/c/vecfp.c" -o "$tmp/vecfp.o"
  clang --target=aarch64-linux-gnu -c "$here/c/vecfp_start.S" -o "$tmp/vecfp_start.o"
  ld.lld -m aarch64linux -T "$here/hello/arm64.ld" "$tmp/vecfp_start.o" "$tmp/vecfp.o" -o "$tmp/vecfp.elf"
  set +e; "$runner" "$tmp/vecfp.elf"; rc=$?; set -e
  [ "$rc" -eq 0 ] || { echo "c vecfp failed: exit=$rc" >&2; exit 1; }
  echo "ok c-vecfp: exit=$rc"


  # clang -O3 auto-vectorized float scale/clamp/convert/mix example:
  # vector/scalar FMOV immediate, BIT, DUP lane, FCSEL, FCVTZS W.
  clang --target=aarch64-linux-gnu -O3 -ffreestanding -fno-stack-protector -c "$here/c/vecfp_mix.c" -o "$tmp/vecfpmix.o"
  clang --target=aarch64-linux-gnu -c "$here/c/vecfp_mix_start.S" -o "$tmp/vecfpmix_start.o"
  ld.lld -m aarch64linux -T "$here/hello/arm64.ld" "$tmp/vecfpmix_start.o" "$tmp/vecfpmix.o" -o "$tmp/vecfpmix.elf"
  set +e; "$runner" "$tmp/vecfpmix.elf"; rc=$?; set -e
  [ "$rc" -eq 0 ] || { echo "c vecfp-mix failed: exit=$rc" >&2; exit 1; }
  echo "ok c-vecfp-mix: exit=$rc"


  # clang -O3 auto-vectorized integer/float/long reduction loops:
  # ADDV, SMAXV, FADD/FMAX, scalar FMOV, DUP, ADDP D, LDUR/LDR S scalar FP.
  clang --target=aarch64-linux-gnu -O3 -ffreestanding -fno-stack-protector -c "$here/c/vecred.c" -o "$tmp/vecred.o"
  clang --target=aarch64-linux-gnu -c "$here/c/vecred_start.S" -o "$tmp/vecred_start.o"
  ld.lld -m aarch64linux -T "$here/hello/arm64.ld" "$tmp/vecred_start.o" "$tmp/vecred.o" -o "$tmp/vecred.elf"
  set +e; "$runner" "$tmp/vecred.elf"; rc=$?; set -e
  [ "$rc" -eq 0 ] || { echo "c vecred failed: exit=$rc" >&2; exit 1; }
  echo "ok c-vecred: exit=$rc"


  # clang -O3 auto-vectorized float/double/int/unsigned conversion loops:
  # FCVTL/FCVTN, FCVTZS/ZU, SCVTF/UCVTF, SSHLL, UZP1, Q pair post-index.
  clang --target=aarch64-linux-gnu -O3 -ffreestanding -fno-stack-protector -c "$here/c/vecconv.c" -o "$tmp/vecconv.o"
  clang --target=aarch64-linux-gnu -c "$here/c/vecconv_start.S" -o "$tmp/vecconv_start.o"
  ld.lld -m aarch64linux -T "$here/hello/arm64.ld" "$tmp/vecconv_start.o" "$tmp/vecconv.o" -o "$tmp/vecconv.elf"
  set +e; "$runner" "$tmp/vecconv.elf"; rc=$?; set -e
  [ "$rc" -eq 0 ] || { echo "c vecconv failed: exit=$rc" >&2; exit 1; }
  echo "ok c-vecconv: exit=$rc"


  # Recursive clang -O2 C function with stack frames, LDP/STP x and branches.
  clang --target=aarch64-linux-gnu -O2 -ffreestanding -fno-stack-protector -c "$here/c/fib.c" -o "$tmp/fib.o"
  clang --target=aarch64-linux-gnu -c "$here/c/fib_start.S" -o "$tmp/fib_start.o"
  ld.lld -m aarch64linux -T "$here/hello/arm64.ld" "$tmp/fib_start.o" "$tmp/fib.o" -o "$tmp/fib.elf"
  set +e; "$runner" "$tmp/fib.elf"; rc=$?; set -e
  [ "$rc" -eq 0 ] || { echo "c fib failed: exit=$rc" >&2; exit 1; }
  echo "ok c-fib: exit=$rc"
fi


# vector memory: LDR Q / STR Q
build "$here/vector/vector.S" "$tmp/vector"
set +e; "$runner" "$tmp/vector"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "vector failed: exit=$rc" >&2; exit 1; }
echo "ok vector: exit=$rc"


# fp3: single-precision S-register FP, conversions, FMA variants
build "$here/fp/fp3.S" "$tmp/fp3"
set +e; "$runner" "$tmp/fp3"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "fp3 failed: exit=$rc" >&2; exit 1; }
echo "ok fp3: exit=$rc"


# fp4: FRINT rounding and FCVT rounding conversions
build "$here/fp/fp4.S" "$tmp/fp4"
set +e; "$runner" "$tmp/fp4"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "fp4 failed: exit=$rc" >&2; exit 1; }
echo "ok fp4: exit=$rc"


# vector2: 8B/4S/2D add/sub/mul, DUP, LDR/STR D/S
build "$here/vector/vector2.S" "$tmp/vector2"
set +e; "$runner" "$tmp/vector2"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "vector2 failed: exit=$rc" >&2; exit 1; }
echo "ok vector2: exit=$rc"


# vector3: LDP/STP Q and MOVI zero
build "$here/vector/vector3.S" "$tmp/vector3"
set +e; "$runner" "$tmp/vector3"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "vector3 failed: exit=$rc" >&2; exit 1; }
echo "ok vector3: exit=$rc"


# wops: 32-bit W register arithmetic/logical/compare
build "$here/vector/wops.S" "$tmp/wops"
set +e; "$runner" "$tmp/wops"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "wops failed: exit=$rc" >&2; exit 1; }
echo "ok wops: exit=$rc"


# memops: post-index/pre-index and register-offset load/store forms
build "$here/memops/memops.S" "$tmp/memops"
set +e; "$runner" "$tmp/memops"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "memops failed: exit=$rc" >&2; exit 1; }
echo "ok memops: exit=$rc"


# clock: clock_gettime timespec ABI / vDSO fallback syscall
build "$here/syscalls/clock.S" "$tmp/clock"
set +e; "$runner" "$tmp/clock"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "clock failed: exit=$rc" >&2; exit 1; }
echo "ok clock: exit=$rc"


# atomics: LDAR/STLR, LDXR/STXR, LDADD, CAS
build "$here/atomics/atomics.S" "$tmp/atomics"
set +e; "$runner" "$tmp/atomics"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "atomics failed: exit=$rc" >&2; exit 1; }
echo "ok atomics: exit=$rc"


# wops2: 32-bit bitfield/extract/logical inverted forms
build "$here/vector/wops2.S" "$tmp/wops2"
set +e; "$runner" "$tmp/wops2"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "wops2 failed: exit=$rc" >&2; exit 1; }
echo "ok wops2: exit=$rc"


# fp5: single-precision min/max, FRINT, FCVT rounding conversions, FMOV S<->W
build "$here/fp/fp5.S" "$tmp/fp5"
set +e; "$runner" "$tmp/fp5"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "fp5 failed: exit=$rc" >&2; exit 1; }
echo "ok fp5: exit=$rc"


# fp6: strict single-rounding fused FMA edges for scalar S/D and AdvSIMD FMLA/FMLS
build "$here/fp/fp6.S" "$tmp/fp6"
set +e; "$runner" "$tmp/fp6"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "fp6 failed: exit=$rc" >&2; exit 1; }
echo "ok fp6: exit=$rc"


# vector4: vector arithmetic/minmax/compare/shift/unary/MLA on 8H/4H/2S/4S/16B/2D
build "$here/vector/vector4.S" "$tmp/vector4"
set +e; "$runner" "$tmp/vector4"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "vector4 failed: exit=$rc" >&2; exit 1; }
echo "ok vector4: exit=$rc"


# vector5: vector FP arithmetic/unary/FMLA/conversions/FRINT/FCVT/compare (4S/2D)
build "$here/vector/vector5.S" "$tmp/vector5"
set +e; "$runner" "$tmp/vector5"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "vector5 failed: exit=$rc" >&2; exit 1; }
echo "ok vector5: exit=$rc"


# vector6: BIT/BSL/BIF, DUP lane, vector/scalar FMOV immediate, FCSEL, FCVT to W
build "$here/vector/vector6.S" "$tmp/vector6"
set +e; "$runner" "$tmp/vector6"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "vector6 failed: exit=$rc" >&2; exit 1; }
echo "ok vector6: exit=$rc"


# vector7: across-lane reductions ADDV/SMAXV/SMINV/UMAXV/UMINV/FMAXV/FMINV/FMAXNMV/FMINNMV
build "$here/vector/vector7.S" "$tmp/vector7"
set +e; "$runner" "$tmp/vector7"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "vector7 failed: exit=$rc" >&2; exit 1; }
echo "ok vector7: exit=$rc"


# vector8: vector pairwise ADDP/FADDP and EXT
build "$here/vector/vector8.S" "$tmp/vector8"
set +e; "$runner" "$tmp/vector8"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "vector8 failed: exit=$rc" >&2; exit 1; }
echo "ok vector8: exit=$rc"


# vector9: UMOV/SMOV lane reads and INS lane writes (GPR and element forms)
build "$here/vector/vector9.S" "$tmp/vector9"
set +e; "$runner" "$tmp/vector9"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "vector9 failed: exit=$rc" >&2; exit 1; }
echo "ok vector9: exit=$rc"


# vector10: UZP/ZIP/TRN permutes, FCVTL/FCVTN, widening shifts, scalar SIMD conversions, Q pair post/pre-index
build "$here/vector/vector10.S" "$tmp/vector10"
set +e; "$runner" "$tmp/vector10"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "vector10 failed: exit=$rc" >&2; exit 1; }
echo "ok vector10: exit=$rc"


# carry: TBZ/TBNZ and ADC/ADCS/SBC/SBCS
build "$here/arith/carry.S" "$tmp/carry"
set +e; "$runner" "$tmp/carry"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "carry failed: exit=$rc" >&2; exit 1; }
echo "ok carry: exit=$rc"

# flagm: SB, CFINV, AXFLAG/XAFLAG condition-flag transformations
build_arch armv8.6-a+flagm "$here/arith/flagm.S" "$tmp/flagm"
set +e; "$runner" "$tmp/flagm"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "flagm failed: exit=$rc" >&2; exit 1; }
echo "ok flagm: exit=$rc"

# cssc: FEAT_CSSC scalar ABS/CNT/CTZ and SMAX/SMIN/UMAX/UMIN register/immediate
build "$here/arith/cssc.S" "$tmp/cssc"
set +e; "$runner" "$tmp/cssc"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "cssc failed: exit=$rc" >&2; exit 1; }
echo "ok cssc: exit=$rc"

# wfxt: FEAT_WFxT WFET/WFIT timed wait instructions are sequential no-ops
build_arch armv8.7-a "$here/arith/wfxt.S" "$tmp/wfxt"
set +e; "$runner" "$tmp/wfxt"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "wfxt failed: exit=$rc" >&2; exit 1; }
echo "ok wfxt: exit=$rc"

# fp_compare: FCMPE/FCCMP/FCCMPE scalar compare forms and FPSR.IOC
build "$here/arith/fp_compare.S" "$tmp/fp_compare"
set +e; "$runner" "$tmp/fp_compare"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "fp_compare failed: exit=$rc" >&2; exit 1; }
echo "ok fp_compare: exit=$rc"

# rng: FEAT_RNG RNDR/RNDRRS MRS reads and success flags
build "$here/syscalls/rng.S" "$tmp/rng"
set +e; "$runner" "$tmp/rng"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "rng failed: exit=$rc" >&2; exit 1; }
echo "ok rng: exit=$rc"

# hbc: FEAT_HBC BC.<cond> hinted conditional branches
build "$here/arith/hbc.S" "$tmp/hbc"
set +e; "$runner" "$tmp/hbc"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "hbc failed: exit=$rc" >&2; exit 1; }
echo "ok hbc: exit=$rc"

# cntss: FEAT_ECV self-synchronizing counter read aliases
build "$here/syscalls/cntss.S" "$tmp/cntss"
set +e; "$runner" "$tmp/cntss"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "cntss failed: exit=$rc" >&2; exit 1; }
echo "ok cntss: exit=$rc"

# tpidr2: FEAT_SME TPIDR2_EL0 EL0 read/write independence
build "$here/syscalls/tpidr2.S" "$tmp/tpidr2"
set +e; "$runner" "$tmp/tpidr2"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "tpidr2 failed: exit=$rc" >&2; exit 1; }
echo "ok tpidr2: exit=$rc"

# user_fpregs: runner FPMR/SVCR/TCO/DIT/SSBS user-mode access
build "$here/syscalls/user_fpregs.S" "$tmp/user_fpregs"
set +e; "$runner" "$tmp/user_fpregs"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "user_fpregs failed: exit=$rc" >&2; exit 1; }
echo "ok user_fpregs: exit=$rc"

# scxtnum: FEAT_SCXTNUM SCXTNUM_EL0 user-mode state
build "$here/syscalls/scxtnum.S" "$tmp/scxtnum"
set +e; "$runner" "$tmp/scxtnum"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "scxtnum failed: exit=$rc" >&2; exit 1; }
echo "ok scxtnum: exit=$rc"

# amu: FEAT_AMUv1 ID/configuration/event-type user-mode reads
build "$here/syscalls/amu.S" "$tmp/amu"
set +e; "$runner" "$tmp/amu"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "amu failed: exit=$rc" >&2; exit 1; }
echo "ok amu: exit=$rc"

# specres: runner accepts FEAT_SPECRES prediction-restriction no-ops
build "$here/syscalls/specres.S" "$tmp/specres"
set +e; "$runner" "$tmp/specres"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "specres failed: exit=$rc" >&2; exit 1; }
echo "ok specres: exit=$rc"

# rprfm: FEAT_RPRFM range prefetch instruction no-ops
build "$here/memops/rprfm.S" "$tmp/rprfm"
set +e; "$runner" "$tmp/rprfm"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "rprfm failed: exit=$rc" >&2; exit 1; }
echo "ok rprfm: exit=$rc"

# famax_famin: AdvSIMD FEAT_FAMINMAX absolute max/min H/S/D vectors
build "$here/vector/famax_famin.S" "$tmp/famax_famin"
set +e; "$runner" "$tmp/famax_famin"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "famax_famin failed: exit=$rc" >&2; exit 1; }
echo "ok famax_famin: exit=$rc"

# memops2: CLS/W bit ops, signed unscaled loads, narrow unscaled stores, LDP/STP W forms
build "$here/memops/memops2.S" "$tmp/memops2"
set +e; "$runner" "$tmp/memops2"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "memops2 failed: exit=$rc" >&2; exit 1; }
echo "ok memops2: exit=$rc"

# ldnp_stnp: integer LDNP/STNP W/X no-allocate pair loads/stores
build "$here/memops/ldnp_stnp.S" "$tmp/ldnp_stnp"
set +e; "$runner" "$tmp/ldnp_stnp"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "ldnp_stnp failed: exit=$rc" >&2; exit 1; }
echo "ok ldnp_stnp: exit=$rc"

# signed_loads: LDRSB/LDRSH W/X and LDRSW immediate/register-offset forms
build "$here/memops/signed_loads.S" "$tmp/signed_loads"
set +e; "$runner" "$tmp/signed_loads"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "signed_loads failed: exit=$rc" >&2; exit 1; }
echo "ok signed_loads: exit=$rc"

# fp_pair: LDP/STP S/D offset/pre/post-index and LDNP/STNP S/D/Q no-allocate
build "$here/memops/fp_pair.S" "$tmp/fp_pair"
set +e; "$runner" "$tmp/fp_pair"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "fp_pair failed: exit=$rc" >&2; exit 1; }
echo "ok fp_pair: exit=$rc"

# ld1_lane: LD1/ST1 single-structure lane B/H/S/D no-offset/post-index immediate/register
build "$here/memops/ld1_lane.S" "$tmp/ld1_lane"
set +e; "$runner" "$tmp/ld1_lane"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "ld1_lane failed: exit=$rc" >&2; exit 1; }
echo "ok ld1_lane: exit=$rc"

# ldra: LDRA/LDRAB signed offset loads, negative offset and writeback
build_arch armv8.6-a+pauth "$here/memops/ldra.S" "$tmp/ldra"
set +e; "$runner" "$tmp/ldra"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "ldra failed: exit=$rc" >&2; exit 1; }
echo "ok ldra: exit=$rc"

# mte_block: LDGM/STGM slice tags and STZGM zero+tag block
build_arch armv8.5-a+memtag "$here/memops/mte_block.S" "$tmp/mte_block"
set +e; "$runner" "$tmp/mte_block"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "mte_block failed: exit=$rc" >&2; exit 1; }
echo "ok mte_block: exit=$rc"

# dc_gva: DC GVA/DC GZVA address-tag block tag updates and zeroing
build_arch armv8.5-a+memtag "$here/memops/dc_gva.S" "$tmp/dc_gva"
set +e; "$runner" "$tmp/dc_gva"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "dc_gva failed: exit=$rc" >&2; exit 1; }
echo "ok dc_gva: exit=$rc"

# dc_cigvac: DC CIGVAC/DC CIGDVAC preserve data and MTE tags
build_arch armv8.5-a+memtag "$here/memops/dc_cigvac.S" "$tmp/dc_cigvac"
set +e; "$runner" "$tmp/dc_cigvac"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "dc_cigvac failed: exit=$rc" >&2; exit 1; }
echo "ok dc_cigvac: exit=$rc"

# dc_cgvac: DC CGVAC/CGDVAC/CGVAP/CGDVAP/CGVADP/CGDVADP preserve data and tags
build_arch armv8.5-a+memtag "$here/memops/dc_cgvac.S" "$tmp/dc_cgvac"
set +e; "$runner" "$tmp/dc_cgvac"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "dc_cgvac failed: exit=$rc" >&2; exit 1; }
echo "ok dc_cgvac: exit=$rc"

# gmid: GMID_EL1 system register read and default MTE block behavior
build_arch armv8.5-a+memtag "$here/memops/gmid.S" "$tmp/gmid"
set +e; "$runner" "$tmp/gmid"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "gmid failed: exit=$rc" >&2; exit 1; }
echo "ok gmid: exit=$rc"

# prfm: scalar PRFM immediate/register/literal and PRFUM hints are no-ops
build "$here/memops/prfm.S" "$tmp/prfm"
set +e; "$runner" "$tmp/prfm"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "prfm failed: exit=$rc" >&2; exit 1; }
echo "ok prfm: exit=$rc"

# literal_fp: PC-relative LDR S/D/Q and LDRSW literal loads
build "$here/memops/literal_fp.S" "$tmp/literal_fp"
set +e; "$runner" "$tmp/literal_fp"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "literal_fp failed: exit=$rc" >&2; exit 1; }
echo "ok literal_fp: exit=$rc"

# dc_zva: DC ZVA clears the aligned 64-byte block containing Xt
build "$here/memops/dc_zva.S" "$tmp/dc_zva"
set +e; "$runner" "$tmp/dc_zva"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "dc_zva failed: exit=$rc" >&2; exit 1; }
echo "ok dc_zva: exit=$rc"

# ccmp: CCMP/CCMN X/W register and immediate forms
build "$here/arith/ccmp.S" "$tmp/ccmp"
set +e; "$runner" "$tmp/ccmp"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "ccmp failed: exit=$rc" >&2; exit 1; }
echo "ok ccmp: exit=$rc"

# extaddr: ADD/SUB extended register X/W, SP operands, extensions and flags
build "$here/arith/extaddr.S" "$tmp/extaddr"
set +e; "$runner" "$tmp/extaddr"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "extaddr failed: exit=$rc" >&2; exit 1; }
echo "ok extaddr: exit=$rc"

# mullong: SMADDL/SMSUBL/UMADDL/UMSUBL, SMULL/UMULL, LDPSW, barriers/hints, CLREX
build "$here/arith/mullong.S" "$tmp/mullong"
set +e; "$runner" "$tmp/mullong"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "mullong failed: exit=$rc" >&2; exit 1; }
echo "ok mullong: exit=$rc"

# vector11: vector saturating add/sub and absolute difference
build "$here/vector/vector11.S" "$tmp/vector11"
set +e; "$runner" "$tmp/vector11"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "vector11 failed: exit=$rc" >&2; exit 1; }
echo "ok vector11: exit=$rc"

# vector12: SADDLP/UADDLP/SADALP/UADALP, CNT and REV64/REV32/REV16
build "$here/vector/vector12.S" "$tmp/vector12"
set +e; "$runner" "$tmp/vector12"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "vector12 failed: exit=$rc" >&2; exit 1; }
echo "ok vector12: exit=$rc"

# vector13: structured loads/stores LD1/ST1/LD2/ST2
build "$here/vector/vector13.S" "$tmp/vector13"
set +e; "$runner" "$tmp/vector13"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "vector13 failed: exit=$rc" >&2; exit 1; }
echo "ok vector13: exit=$rc"

# vector14: LD3/ST3/LD4/ST4 and LD1R/LD2R/LD3R/LD4R
build "$here/vector/vector14.S" "$tmp/vector14"
set +e; "$runner" "$tmp/vector14"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "vector14 failed: exit=$rc" >&2; exit 1; }
echo "ok vector14: exit=$rc"

# lse: LSE atomic SWP/LDADD/LDCLR/LDEOR/LDSET/LDSMAX/LDSMIN/LDUMAX/LDUMIN and CAS variants
build_arch armv8.1-a+lse "$here/atomics/lse.S" "$tmp/lse"
set +e; "$runner" "$tmp/lse"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "lse failed: exit=$rc" >&2; exit 1; }
echo "ok lse: exit=$rc"

# sve1: initial SVE state and basic SVE instructions
build_arch armv8.1-a+sve "$here/sve/sve1.S" "$tmp/sve1"
set +e; "$runner" "$tmp/sve1"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve1 failed: exit=$rc" >&2; exit 1; }
echo "ok sve1: exit=$rc"

# excl: byte/half exclusive and acquire/release atomics
build "$here/atomics/excl.S" "$tmp/excl"
set +e; "$runner" "$tmp/excl"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "excl failed: exit=$rc" >&2; exit 1; }
echo "ok excl: exit=$rc"

# lor: FEAT_LOR LDLAR/STLLR limited-ordering loads/stores
build "$here/atomics/lor.S" "$tmp/lor"
set +e; "$runner" "$tmp/lor"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "lor failed: exit=$rc" >&2; exit 1; }
echo "ok lor: exit=$rc"

# sve2: SVE immediate offsets, PTEST, WHILELT/LE/LO/LS, INDEX
build_arch armv8.1-a+sve "$here/sve/sve2.S" "$tmp/sve2"
set +e; "$runner" "$tmp/sve2"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve2 failed: exit=$rc" >&2; exit 1; }
echo "ok sve2: exit=$rc"

# sve3: variable VL=256, wide predicates, predicated /M arithmetic and immediate arithmetic
build_arch armv8.1-a+sve "$here/sve/sve3.S" "$tmp/sve3"
set +e; "$runner" --vl 256 "$tmp/sve3"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve3 failed: exit=$rc" >&2; exit 1; }
echo "ok sve3: exit=$rc"

# sve4: variable VL=1024 (128 bytes), predicate bits above 64
build_arch armv8.1-a+sve "$here/sve/sve4.S" "$tmp/sve4"
set +e; "$runner" --vl 1024 "$tmp/sve4"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve4 failed: exit=$rc" >&2; exit 1; }
echo "ok sve4: exit=$rc"

# sve5: SVE predicate logical instructions and UADDV/SADDV reductions
build_arch armv8.1-a+sve "$here/sve/sve5.S" "$tmp/sve5"
set +e; "$runner" "$tmp/sve5"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve5 failed: exit=$rc" >&2; exit 1; }
echo "ok sve5: exit=$rc"

# sve6: SVE shifts, MUL, FP arithmetic, compare predicates and integer divide
build_arch armv8.5-a+sve2 "$here/sve/sve6.S" "$tmp/sve6"
set +e; "$runner" "$tmp/sve6"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve6 failed: exit=$rc" >&2; exit 1; }
echo "ok sve6: exit=$rc"

# sve7: SVE2 DUP lane, MLA/MLS, SMULH/UMULH, EXT, EOR3 and predicated min/max
build_arch armv8.5-a+sve2 "$here/sve/sve7.S" "$tmp/sve7"
set +e; "$runner" "$tmp/sve7"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve7 failed: exit=$rc" >&2; exit 1; }
echo "ok sve7: exit=$rc"

# sve8: SVE/SVE2 permute, SEL/CNTP, RDVL/ADDVL, saturating arithmetic and widening unpack
build_arch armv8.5-a+sve2 "$here/sve/sve8.S" "$tmp/sve8"
set +e; "$runner" "$tmp/sve8"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve8 failed: exit=$rc" >&2; exit 1; }
echo "ok sve8: exit=$rc"

# sve9: SVE scalar+scalar contiguous loads/stores, FP FMA family and FP compares
build_arch armv8.5-a+sve2 "$here/sve/sve9.S" "$tmp/sve9"
set +e; "$runner" "$tmp/sve9"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve9 failed: exit=$rc" >&2; exit 1; }
echo "ok sve9: exit=$rc"

# sve10: SVE2 BSL/BSL1N/BSL2N/NBSL/BCAX bitwise select
build_arch armv8.5-a+sve2 "$here/sve/sve10.S" "$tmp/sve10"
set +e; "$runner" "$tmp/sve10"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve10 failed: exit=$rc" >&2; exit 1; }
echo "ok sve10: exit=$rc"

# sve11: SVE LD1RB/H/W/D replicate loads and PFALSE
build_arch armv8.5-a+sve2 "$here/sve/sve11.S" "$tmp/sve11"
set +e; "$runner" "$tmp/sve11"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve11 failed: exit=$rc" >&2; exit 1; }
echo "ok sve11: exit=$rc"

# sve12: SVE MOVPRFX predicated zeroing/merging copy
build_arch armv8.5-a+sve2 "$here/sve/sve12.S" "$tmp/sve12"
set +e; "$runner" "$tmp/sve12"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve12 failed: exit=$rc" >&2; exit 1; }
echo "ok sve12: exit=$rc"

# sve13: SVE predicated FP FDIV/FMAX/FMIN/FMAXNM/FMINNM
build_arch armv8.5-a+sve2 "$here/sve/sve13.S" "$tmp/sve13"
set +e; "$runner" "$tmp/sve13"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve13 failed: exit=$rc" >&2; exit 1; }
echo "ok sve13: exit=$rc"

# sve14: SVE MOV immediate and SMAX/SMIN/UMAX/UMIN immediate forms
build_arch armv8.5-a+sve2 "$here/sve/sve14.S" "$tmp/sve14"
set +e; "$runner" "$tmp/sve14"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve14 failed: exit=$rc" >&2; exit 1; }
echo "ok sve14: exit=$rc"

# sve15: SVE2 DUPM with 32/64-bit logical bitmask immediates
build_arch armv8.5-a+sve2 "$here/sve/sve15.S" "$tmp/sve15"
set +e; "$runner" "$tmp/sve15"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve15 failed: exit=$rc" >&2; exit 1; }
echo "ok sve15: exit=$rc"

# sve16: SVE predicated integer unary ABS/NEG/NOT/CNT/CLS/CLZ/RBIT
build_arch armv8.5-a+sve2 "$here/sve/sve16.S" "$tmp/sve16"
set +e; "$runner" "$tmp/sve16"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve16 failed: exit=$rc" >&2; exit 1; }
echo "ok sve16: exit=$rc"

# sve17: SVE predicated FP unary FABS/FNEG/FSQRT
build_arch armv8.5-a+sve2 "$here/sve/sve17.S" "$tmp/sve17"
set +e; "$runner" "$tmp/sve17"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve17 failed: exit=$rc" >&2; exit 1; }
echo "ok sve17: exit=$rc"

# sve18: SVE predicated FP rounding and conversion
build_arch armv8.5-a+sve2 "$here/sve/sve18.S" "$tmp/sve18"
set +e; "$runner" "$tmp/sve18"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve18 failed: exit=$rc" >&2; exit 1; }
echo "ok sve18: exit=$rc"

# sve19: SVE predicated cross-size FP conversions
build_arch armv8.5-a+sve2 "$here/sve/sve19.S" "$tmp/sve19"
set +e; "$runner" "$tmp/sve19"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve19 failed: exit=$rc" >&2; exit 1; }
echo "ok sve19: exit=$rc"

# sve20: SVE predicated variable shifts LSL/LSR/ASR
build_arch armv8.5-a+sve2 "$here/sve/sve20.S" "$tmp/sve20"
set +e; "$runner" "$tmp/sve20"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve20 failed: exit=$rc" >&2; exit 1; }
echo "ok sve20: exit=$rc"

# sve21: SVE2 SABD/UABD and PMUL
build_arch armv8.5-a+sve2 "$here/sve/sve21.S" "$tmp/sve21"
set +e; "$runner" "$tmp/sve21"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve21 failed: exit=$rc" >&2; exit 1; }
echo "ok sve21: exit=$rc"

# sve22: SVE TBL one/two-register table lookup
build_arch armv8.5-a+sve2 "$here/sve/sve22.S" "$tmp/sve22"
set +e; "$runner" "$tmp/sve22"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve22 failed: exit=$rc" >&2; exit 1; }
echo "ok sve22: exit=$rc"

# sve23: SVE FP reductions FADDV/FMAXV/FMINV/FMAXNMV/FMINNMV
build_arch armv8.5-a+sve2 "$here/sve/sve23.S" "$tmp/sve23"
set +e; "$runner" "$tmp/sve23"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve23 failed: exit=$rc" >&2; exit 1; }
echo "ok sve23: exit=$rc"

# sve24: SVE integer reductions SMAXV/SMINV/UMAXV/UMINV
build_arch armv8.5-a+sve2 "$here/sve/sve24.S" "$tmp/sve24"
set +e; "$runner" "$tmp/sve24"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve24 failed: exit=$rc" >&2; exit 1; }
echo "ok sve24: exit=$rc"

# sve25: SVE bitwise reductions ANDV/ORV/EORV
build_arch armv8.5-a+sve2 "$here/sve/sve25.S" "$tmp/sve25"
set +e; "$runner" "$tmp/sve25"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve25 failed: exit=$rc" >&2; exit 1; }
echo "ok sve25: exit=$rc"

# sve26: SVE2 rounding variable shifts SRSHL/URSHL
build_arch armv8.5-a+sve2 "$here/sve/sve26.S" "$tmp/sve26"
set +e; "$runner" "$tmp/sve26"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve26 failed: exit=$rc" >&2; exit 1; }
echo "ok sve26: exit=$rc"

# sve27: SVE LASTA/LASTB predicate edge cases
build_arch armv8.5-a+sve2 "$here/sve/sve27.S" "$tmp/sve27"
set +e; "$runner" "$tmp/sve27"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve27 failed: exit=$rc" >&2; exit 1; }
echo "ok sve27: exit=$rc"

# sve28: SVE SETFFR/RDFFR/WRFFR
build_arch armv8.5-a+sve2 "$here/sve/sve28.S" "$tmp/sve28"
set +e; "$runner" "$tmp/sve28"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve28 failed: exit=$rc" >&2; exit 1; }
echo "ok sve28: exit=$rc"

# sve29: SVE FADDA floating-point accumulating reduction
build_arch armv8.5-a+sve2 "$here/sve/sve29.S" "$tmp/sve29"
set +e; "$runner" "$tmp/sve29"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve29 failed: exit=$rc" >&2; exit 1; }
echo "ok sve29: exit=$rc"

# sve30: SVE gather loads and scatter stores
build_arch armv8.5-a+sve2 "$here/sve/sve30.S" "$tmp/sve30"
set +e; "$runner" "$tmp/sve30"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve30 failed: exit=$rc" >&2; exit 1; }
echo "ok sve30: exit=$rc"

# sve31: Predicated SVE MOV/CPY immediate and GPR
build_arch armv8.5-a+sve2 "$here/sve/sve31.S" "$tmp/sve31"
set +e; "$runner" "$tmp/sve31"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve31 failed: exit=$rc" >&2; exit 1; }
echo "ok sve31: exit=$rc"

# sve32: SVE2 rounding shift right SRSHR/URSHR
build_arch armv8.5-a+sve2 "$here/sve/sve32.S" "$tmp/sve32"
set +e; "$runner" "$tmp/sve32"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve32 failed: exit=$rc" >&2; exit 1; }
echo "ok sve32: exit=$rc"

# sve33: SVE2 SDOT/UDOT byte dot-product accumulate
build_arch armv8.5-a+sve2 "$here/sve/sve33.S" "$tmp/sve33"
set +e; "$runner" "$tmp/sve33"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve33 failed: exit=$rc" >&2; exit 1; }
echo "ok sve33: exit=$rc"

# sve34: SVE2 MATCH/NMATCH byte equality predicates
build_arch armv8.5-a+sve2 "$here/sve/sve34.S" "$tmp/sve34"
set +e; "$runner" "$tmp/sve34"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve34 failed: exit=$rc" >&2; exit 1; }
echo "ok sve34: exit=$rc"

# sve35: SVE2 narrowing shifts SHRNB/SHRNT/RSHRNB/RSHRNT
build_arch armv8.5-a+sve2 "$here/sve/sve35.S" "$tmp/sve35"
set +e; "$runner" "$tmp/sve35"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve35 failed: exit=$rc" >&2; exit 1; }
echo "ok sve35: exit=$rc"

# sve36: SVE2 saturating extract narrow SQXTNB/SQXTNT/UQXTNB/UQXTNT/SQXTUNB/SQXTUNT
build_arch armv8.5-a+sve2 "$here/sve/sve36.S" "$tmp/sve36"
set +e; "$runner" "$tmp/sve36"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve36 failed: exit=$rc" >&2; exit 1; }
echo "ok sve36: exit=$rc"

# sve37: SVE2 narrowing add high ADDHNB/ADDHNT/RADDHNB/RADDHNT
build_arch armv8.5-a+sve2 "$here/sve/sve37.S" "$tmp/sve37"
set +e; "$runner" "$tmp/sve37"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve37 failed: exit=$rc" >&2; exit 1; }
echo "ok sve37: exit=$rc"

# sve38: SVE2 narrowing subtract high SUBHNB/SUBHNT/RSUBHNB/RSUBHNT
build_arch armv8.5-a+sve2 "$here/sve/sve38.S" "$tmp/sve38"
set +e; "$runner" "$tmp/sve38"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve38 failed: exit=$rc" >&2; exit 1; }
echo "ok sve38: exit=$rc"

# sve39: SVE2 saturating accumulate SUQADD/USQADD
build_arch armv8.5-a+sve2 "$here/sve/sve39.S" "$tmp/sve39"
set +e; "$runner" "$tmp/sve39"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve39 failed: exit=$rc" >&2; exit 1; }
echo "ok sve39: exit=$rc"

# sve40: SVE2 saturating absolute/negate SQABS/SQNEG
build_arch armv8.5-a+sve2 "$here/sve/sve40.S" "$tmp/sve40"
set +e; "$runner" "$tmp/sve40"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve40 failed: exit=$rc" >&2; exit 1; }
echo "ok sve40: exit=$rc"

# sve41: SVE2 halving add SHADD/UHADD/SRHADD/URHADD
build_arch armv8.5-a+sve2 "$here/sve/sve41.S" "$tmp/sve41"
set +e; "$runner" "$tmp/sve41"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve41 failed: exit=$rc" >&2; exit 1; }
echo "ok sve41: exit=$rc"

# sve42: SVE2 halving subtract SHSUB/UHSUB/SHSUBR/UHSUBR
build_arch armv8.5-a+sve2 "$here/sve/sve42.S" "$tmp/sve42"
set +e; "$runner" "$tmp/sve42"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve42 failed: exit=$rc" >&2; exit 1; }
echo "ok sve42: exit=$rc"

# sve43: SVE2 pairwise add/min/max ADDP/SMAXP/SMINP/UMAXP/UMINP
build_arch armv8.5-a+sve2 "$here/sve/sve43.S" "$tmp/sve43"
set +e; "$runner" "$tmp/sve43"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve43 failed: exit=$rc" >&2; exit 1; }
echo "ok sve43: exit=$rc"

# sve44: SVE2 widen-and-accumulate long pairwise SADALP/UADALP
build_arch armv8.5-a+sve2 "$here/sve/sve44.S" "$tmp/sve44"
set +e; "$runner" "$tmp/sve44"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve44 failed: exit=$rc" >&2; exit 1; }
echo "ok sve44: exit=$rc"

# sve45: SVE2 polynomial multiply long bottom/top PMULLB/PMULLT
build_arch armv8.5-a+sve2 "$here/sve/sve45.S" "$tmp/sve45"
set +e; "$runner" "$tmp/sve45"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve45 failed: exit=$rc" >&2; exit 1; }
echo "ok sve45: exit=$rc"

# sve46: SVE2 absolute-difference accumulate SABA/UABA and long SABALB/SABALT/UABALB/UABALT
build_arch armv8.5-a+sve2 "$here/sve/sve46.S" "$tmp/sve46"
set +e; "$runner" "$tmp/sve46"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve46 failed: exit=$rc" >&2; exit 1; }
echo "ok sve46: exit=$rc"

# sve47: saturating doubling multiply high SQDMULH/SQRDMULH and accumulate SQRDMLAH/SQRDMLSH
build_arch armv8.5-a+sve2 "$here/sve/sve47.S" "$tmp/sve47"
set +e; "$runner" "$tmp/sve47"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve47 failed: exit=$rc" >&2; exit 1; }
echo "ok sve47: exit=$rc"

# sve48: SVE2 long multiply accumulate/subtract SMLAL*/SMLSL*/UMLAL*/UMLSL*
build_arch armv8.5-a+sve2 "$here/sve/sve48.S" "$tmp/sve48"
set +e; "$runner" "$tmp/sve48"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve48 failed: exit=$rc" >&2; exit 1; }
echo "ok sve48: exit=$rc"

# sve49: SVE2 widening multiply SMULLB/SMULLT/UMULLB/UMULLT
build_arch armv8.5-a+sve2 "$here/sve/sve49.S" "$tmp/sve49"
set +e; "$runner" "$tmp/sve49"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve49 failed: exit=$rc" >&2; exit 1; }
echo "ok sve49: exit=$rc"

# sve50: SVE2 saturating doubling multiply-add/subtract long SQDMLAL*/SQDMLSL*
build_arch armv8.5-a+sve2 "$here/sve/sve50.S" "$tmp/sve50"
set +e; "$runner" "$tmp/sve50"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve50 failed: exit=$rc" >&2; exit 1; }
echo "ok sve50: exit=$rc"

# sve51: SVE2 signed saturating doubling multiply long SQDMULLB/SQDMULLT
build_arch armv8.5-a+sve2 "$here/sve/sve51.S" "$tmp/sve51"
set +e; "$runner" "$tmp/sve51"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve51 failed: exit=$rc" >&2; exit 1; }
echo "ok sve51: exit=$rc"

# sve52: SVE non-temporal contiguous loads/stores LDNT1*/STNT1*
build_arch armv8.5-a+sve2 "$here/sve/sve52.S" "$tmp/sve52"
set +e; "$runner" "$tmp/sve52"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve52 failed: exit=$rc" >&2; exit 1; }
echo "ok sve52: exit=$rc"

# sve53: SVE2 table lookup extend TBX
build_arch armv8.5-a+sve2 "$here/sve/sve53.S" "$tmp/sve53"
set +e; "$runner" "$tmp/sve53"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve53 failed: exit=$rc" >&2; exit 1; }
echo "ok sve53: exit=$rc"

# sve54: SVE2 sign/zero extend SXTB/SXTH/SXTW/UXTB/UXTH/UXTW
build_arch armv8.5-a+sve2 "$here/sve/sve54.S" "$tmp/sve54"
set +e; "$runner" "$tmp/sve54"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve54 failed: exit=$rc" >&2; exit 1; }
echo "ok sve54: exit=$rc"

# sve55: SVE predicate break BRKA/BRKB
build_arch armv8.5-a+sve2 "$here/sve/sve55.S" "$tmp/sve55"
set +e; "$runner" "$tmp/sve55"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve55 failed: exit=$rc" >&2; exit 1; }
echo "ok sve55: exit=$rc"

# sve56: SVE2 predicated immediate shifts LSL/LSR/ASR and saturating SQSHL/UQSHL/SQSHLU
build_arch armv8.5-a+sve2 "$here/sve/sve56.S" "$tmp/sve56"
set +e; "$runner" "$tmp/sve56"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve56 failed: exit=$rc" >&2; exit 1; }
echo "ok sve56: exit=$rc"

# sve57: SVE2 predicated variable saturating shifts SQSHL/UQSHL
build_arch armv8.5-a+sve2 "$here/sve/sve57.S" "$tmp/sve57"
set +e; "$runner" "$tmp/sve57"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve57 failed: exit=$rc" >&2; exit 1; }
echo "ok sve57: exit=$rc"

# sve58: SVE2 predicated variable rounding saturating shifts SQRSHL/UQRSHL
build_arch armv8.5-a+sve2 "$here/sve/sve58.S" "$tmp/sve58"
set +e; "$runner" "$tmp/sve58"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve58 failed: exit=$rc" >&2; exit 1; }
echo "ok sve58: exit=$rc"

# sve59: SVE2 saturating narrow right shifts SQSHRN*/SQRSHRN*/UQSHRN*/UQRSHRN*
build_arch armv8.5-a+sve2 "$here/sve/sve59.S" "$tmp/sve59"
set +e; "$runner" "$tmp/sve59"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve59 failed: exit=$rc" >&2; exit 1; }
echo "ok sve59: exit=$rc"

# sve60: SVE2 non-saturating narrowing shifts SHRNB/T and RSHRNB/T for H<-S
build_arch armv8.5-a+sve2 "$here/sve/sve60.S" "$tmp/sve60"
set +e; "$runner" "$tmp/sve60"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve60 failed: exit=$rc" >&2; exit 1; }
echo "ok sve60: exit=$rc"

# sve61: SVE2 signed-to-unsigned saturating narrow right shifts SQSHRUN*/SQRSHRUN*
build_arch armv8.5-a+sve2 "$here/sve/sve61.S" "$tmp/sve61"
set +e; "$runner" "$tmp/sve61"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve61 failed: exit=$rc" >&2; exit 1; }
echo "ok sve61: exit=$rc"

# sve62: SVE predicate permutation ZIP1/2, UZP1/2, TRN1/2 and REV
build_arch armv8.5-a+sve2 "$here/sve/sve62.S" "$tmp/sve62"
set +e; "$runner" "$tmp/sve62"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve62 failed: exit=$rc" >&2; exit 1; }
echo "ok sve62: exit=$rc"

# sve63: SVE2 EORBT/EORTB cross-element XOR with destination merge
build_arch armv8.5-a+sve2 "$here/sve/sve63.S" "$tmp/sve63"
set +e; "$runner" "$tmp/sve63"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve63 failed: exit=$rc" >&2; exit 1; }
echo "ok sve63: exit=$rc"

# sve64: SVE2 widening absolute difference SABDLB/T and UABDLB/T
build_arch armv8.5-a+sve2 "$here/sve/sve64.S" "$tmp/sve64"
set +e; "$runner" "$tmp/sve64"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve64 failed: exit=$rc" >&2; exit 1; }
echo "ok sve64: exit=$rc"

# sve65: SVE2 widening add/sub long bottom/top and bottom-to-top variants
build_arch armv8.5-a+sve2 "$here/sve/sve65.S" "$tmp/sve65"
set +e; "$runner" "$tmp/sve65"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve65 failed: exit=$rc" >&2; exit 1; }
echo "ok sve65: exit=$rc"

# sve66: SVE2 HISTCNT (S/D predicate-prefix) and HISTSEG (16-byte segments)
build_arch armv8.5-a+sve2 "$here/sve/sve66.S" "$tmp/sve66"
set +e; "$runner" "$tmp/sve66"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve66 failed: exit=$rc" >&2; exit 1; }
echo "ok sve66: exit=$rc"

# sve67: SVE2 HISTCNT/HISTSEG at VL=256 with two 16-byte segments
build_arch armv8.5-a+sve2 "$here/sve/sve67.S" "$tmp/sve67"
set +e; "$runner" --vl 256 "$tmp/sve67"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve67 failed: exit=$rc" >&2; exit 1; }
echo "ok sve67: exit=$rc"

# sve68: SVE2 SRSRA/URSRA rounding-shift accumulate and SLI/SRI shift insert
build_arch armv8.5-a+sve2 "$here/sve/sve68.S" "$tmp/sve68"
set +e; "$runner" "$tmp/sve68"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve68 failed: exit=$rc" >&2; exit 1; }
echo "ok sve68: exit=$rc"

# sve69: SVE2 COMPACT/SPLICE and CLASTA/CLASTB predicate-driven selection
build_arch armv8.5-a+sve2 "$here/sve/sve69.S" "$tmp/sve69"
set +e; "$runner" "$tmp/sve69"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve69 failed: exit=$rc" >&2; exit 1; }
echo "ok sve69: exit=$rc"

# sve70: SVE INCP/DECP scalar increment/decrement by predicate active count
build_arch armv8.5-a+sve2 "$here/sve/sve70.S" "$tmp/sve70"
set +e; "$runner" "$tmp/sve70"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve70 failed: exit=$rc" >&2; exit 1; }
echo "ok sve70: exit=$rc"

# sve71: SVE FEXPA floating-point exponential accelerator S/D table lookup
build_arch armv8.5-a+sve2 "$here/sve/sve71.S" "$tmp/sve71"
set +e; "$runner" "$tmp/sve71"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve71 failed: exit=$rc" >&2; exit 1; }
echo "ok sve71: exit=$rc"

# sve72: SVE AES round/mix instructions AESE/AESD/AESMC/AESIMC
build_arch armv8.5-a+sve2 "$here/sve/sve72.S" "$tmp/sve72"
set +e; "$runner" "$tmp/sve72"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve72 failed: exit=$rc" >&2; exit 1; }
echo "ok sve72: exit=$rc"

# sve73: SVE AES on VL=256 two independent 128-bit blocks
build_arch armv8.5-a+sve2 "$here/sve/sve73.S" "$tmp/sve73"
set +e; "$runner" --vl 256 "$tmp/sve73"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve73 failed: exit=$rc" >&2; exit 1; }
echo "ok sve73: exit=$rc"

# sve74: SVE SM4E/SM4EKEY four-round transforms
build_arch armv8.5-a+sve2 "$here/sve/sve74.S" "$tmp/sve74"
set +e; "$runner" "$tmp/sve74"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve74 failed: exit=$rc" >&2; exit 1; }
echo "ok sve74: exit=$rc"

# sve75: SVE SM4E/SM4EKEY on VL=256 two independent 128-bit blocks
build_arch armv8.5-a+sve2 "$here/sve/sve75.S" "$tmp/sve75"
set +e; "$runner" --vl 256 "$tmp/sve75"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve75 failed: exit=$rc" >&2; exit 1; }
echo "ok sve75: exit=$rc"

# sve76: SVE2 SHA3 RAX1 rotate-and-XOR for 64-bit lanes
build_arch armv8.5-a+sve2 "$here/sve/sve76.S" "$tmp/sve76"
set +e; "$runner" "$tmp/sve76"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve76 failed: exit=$rc" >&2; exit 1; }
echo "ok sve76: exit=$rc"

# sve77: SVE2 i8mm SMMLA/UMMLA/USMMLA matrix multiply-accumulate
build_arch armv8.5-a+sve2 "$here/sve/sve77.S" "$tmp/sve77"
set +e; "$runner" "$tmp/sve77"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve77 failed: exit=$rc" >&2; exit 1; }
echo "ok sve77: exit=$rc"

# sve78: SVE2 i8mm matrix multiply-accumulate on VL=256 two blocks
build_arch armv8.5-a+sve2 "$here/sve/sve78.S" "$tmp/sve78"
set +e; "$runner" --vl 256 "$tmp/sve78"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve78 failed: exit=$rc" >&2; exit 1; }
echo "ok sve78: exit=$rc"

# sve79: SVE2 bitperm BEXT/BDEP/BGRP across B/H/S/D elements
build_arch armv8.5-a+sve2 "$here/sve/sve79.S" "$tmp/sve79"
set +e; "$runner" "$tmp/sve79"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve79 failed: exit=$rc" >&2; exit 1; }
echo "ok sve79: exit=$rc"

# sve80: SVE2 complex add CADD/SQCADD across B/H/S/D at VL=128
build_arch armv8.5-a+sve2 "$here/sve/sve80.S" "$tmp/sve80"
set +e; "$runner" "$tmp/sve80"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve80 failed: exit=$rc" >&2; exit 1; }
echo "ok sve80: exit=$rc"

# sve81: SVE2 complex add CADD/SQCADD across B/H/S/D at VL=256
build_arch armv8.5-a+sve2 "$here/sve/sve81.S" "$tmp/sve81"
set +e; "$runner" --vl 256 "$tmp/sve81"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve81 failed: exit=$rc" >&2; exit 1; }
echo "ok sve81: exit=$rc"

# sve82: SVE2 FP16/BF16 widening multiply-add FMLALB/FMLALT/BFMLALB/BFMLALT at VL=128
build_arch armv8.5-a+sve2 "$here/sve/sve82.S" "$tmp/sve82"
set +e; "$runner" "$tmp/sve82"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve82 failed: exit=$rc" >&2; exit 1; }
echo "ok sve82: exit=$rc"

# sve83: SVE2 FP16/BF16 widening multiply-add across both 128-bit blocks at VL=256
build_arch armv8.5-a+sve2 "$here/sve/sve83.S" "$tmp/sve83"
set +e; "$runner" --vl 256 "$tmp/sve83"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve83 failed: exit=$rc" >&2; exit 1; }
echo "ok sve83: exit=$rc"

# sve84: SVE2 BF16 dot product BFDOT and matrix multiply-accumulate BFMMLA at VL=128
build_arch armv8.5-a+sve2 "$here/sve/sve84.S" "$tmp/sve84"
set +e; "$runner" "$tmp/sve84"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve84 failed: exit=$rc" >&2; exit 1; }
echo "ok sve84: exit=$rc"

# sve85: SVE2 BF16 dot/matrix multiply-accumulate across two 128-bit blocks at VL=256
build_arch armv8.5-a+sve2 "$here/sve/sve85.S" "$tmp/sve85"
set +e; "$runner" --vl 256 "$tmp/sve85"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve85 failed: exit=$rc" >&2; exit 1; }
echo "ok sve85: exit=$rc"

# sve86: SVE2 BFCVT/BFCVTNT FP32-to-BF16 conversion and merge predicates at VL=128
build_arch armv8.5-a+sve2 "$here/sve/sve86.S" "$tmp/sve86"
set +e; "$runner" "$tmp/sve86"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve86 failed: exit=$rc" >&2; exit 1; }
echo "ok sve86: exit=$rc"

# sve87: SVE2 BFCVT/BFCVTNT FP32-to-BF16 conversion across VL=256
build_arch armv8.5-a+sve2 "$here/sve/sve87.S" "$tmp/sve87"
set +e; "$runner" --vl 256 "$tmp/sve87"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve87 failed: exit=$rc" >&2; exit 1; }
echo "ok sve87: exit=$rc"

# sve88: SVE2 complex multiply-add CMLA/SQRDCMLAH across B/H/S/D and rotations at VL=128
build_arch armv8.5-a+sve2 "$here/sve/sve88.S" "$tmp/sve88"
set +e; "$runner" "$tmp/sve88"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve88 failed: exit=$rc" >&2; exit 1; }
echo "ok sve88: exit=$rc"

# sve89: SVE2 complex multiply-add CMLA/SQRDCMLAH across B/H/S/D and rotations at VL=256
build_arch armv8.5-a+sve2 "$here/sve/sve89.S" "$tmp/sve89"
set +e; "$runner" --vl 256 "$tmp/sve89"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve89 failed: exit=$rc" >&2; exit 1; }
echo "ok sve89: exit=$rc"

# sve90: SVE2p1/SME2 widening multiply-subtract FMLSLB/FMLSLT/BFMLSLB/BFMLSLT at VL=128
build_arch armv8.5-a+sve2 "$here/sve/sve90.S" "$tmp/sve90"
set +e; "$runner" "$tmp/sve90"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve90 failed: exit=$rc" >&2; exit 1; }
echo "ok sve90: exit=$rc"

# sve91: SVE2p1/SME2 widening multiply-subtract across two 128-bit blocks at VL=256
build_arch armv8.5-a+sve2 "$here/sve/sve91.S" "$tmp/sve91"
set +e; "$runner" --vl 256 "$tmp/sve91"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve91 failed: exit=$rc" >&2; exit 1; }
echo "ok sve91: exit=$rc"

# sve92: SVE2 LD1RQB/H/W/D quadword load-and-replicate with predicates/addressing at VL=128
build_arch armv8.5-a+sve2 "$here/sve/sve92.S" "$tmp/sve92"
set +e; "$runner" "$tmp/sve92"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve92 failed: exit=$rc" >&2; exit 1; }
echo "ok sve92: exit=$rc"

# sve93: SVE2 LD1RQB/H/W/D quadword load-and-replicate replicated across VL=256
build_arch armv8.5-a+sve2 "$here/sve/sve93.S" "$tmp/sve93"
set +e; "$runner" --vl 256 "$tmp/sve93"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve93 failed: exit=$rc" >&2; exit 1; }
echo "ok sve93: exit=$rc"

# sve94: SVE extending contiguous loads LD1B/H/W/SB/SH/SW at VL=128
build_arch armv8.5-a+sve2 "$here/sve/sve94.S" "$tmp/sve94"
set +e; "$runner" "$tmp/sve94"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve94 failed: exit=$rc" >&2; exit 1; }
echo "ok sve94: exit=$rc"

# sve95: SVE extending contiguous loads across VL=256
build_arch armv8.5-a+sve2 "$here/sve/sve95.S" "$tmp/sve95"
set +e; "$runner" --vl 256 "$tmp/sve95"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve95 failed: exit=$rc" >&2; exit 1; }
echo "ok sve95: exit=$rc"

# sve96: SVE narrowing contiguous stores ST1B/ST1H/ST1W at VL=128
build_arch armv8.5-a+sve2 "$here/sve/sve96.S" "$tmp/sve96"
set +e; "$runner" "$tmp/sve96"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve96 failed: exit=$rc" >&2; exit 1; }
echo "ok sve96: exit=$rc"

# sve97: SVE narrowing contiguous stores across VL=256
build_arch armv8.5-a+sve2 "$here/sve/sve97.S" "$tmp/sve97"
set +e; "$runner" --vl 256 "$tmp/sve97"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve97 failed: exit=$rc" >&2; exit 1; }
echo "ok sve97: exit=$rc"

# sve98: SVE floating-point complex add FCADD H/S/D rotations at VL=128
build_arch armv9-a+sve2 "$here/sve/sve98.S" "$tmp/sve98"
set +e; "$runner" "$tmp/sve98"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve98 failed: exit=$rc" >&2; exit 1; }
echo "ok sve98: exit=$rc"

# sve99: SVE floating-point complex add FCADD H/S/D rotations at VL=256
build_arch armv9-a+sve2 "$here/sve/sve99.S" "$tmp/sve99"
set +e; "$runner" --vl 256 "$tmp/sve99"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve99 failed: exit=$rc" >&2; exit 1; }
echo "ok sve99: exit=$rc"

# sve100: SVE F64MM LD1ROB/H/W/D 256-bit load-and-replicate at VL=256
build_arch armv9-a+sve2+f64mm "$here/sve/sve100.S" "$tmp/sve100"
set +e; "$runner" --vl 256 "$tmp/sve100"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve100 failed: exit=$rc" >&2; exit 1; }
echo "ok sve100: exit=$rc"

# sve101: SVE F64MM LD1ROB/H/W/D with VL=384 zeroing tail beyond 256-bit block
build_arch armv9-a+sve2+f64mm "$here/sve/sve101.S" "$tmp/sve101"
set +e; "$runner" --vl 384 "$tmp/sve101"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve101 failed: exit=$rc" >&2; exit 1; }
echo "ok sve101: exit=$rc"

# sve102: SVE F64MM LD1ROB/H/W/D replicated across VL=512
build_arch armv9-a+sve2+f64mm "$here/sve/sve102.S" "$tmp/sve102"
set +e; "$runner" --vl 512 "$tmp/sve102"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve102 failed: exit=$rc" >&2; exit 1; }
echo "ok sve102: exit=$rc"

# sve103: SVE2 ADCLB/ADCLT/SBCLB/SBCLT 32/64-bit carry-long arithmetic at VL=128
build_arch armv8.5-a+sve2 "$here/sve/sve103.S" "$tmp/sve103"
set +e; "$runner" "$tmp/sve103"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve103 failed: exit=$rc" >&2; exit 1; }
echo "ok sve103: exit=$rc"

# sve104: SVE2 ADCLB/ADCLT/SBCLB/SBCLT 32/64-bit carry-long arithmetic at VL=256
build_arch armv8.5-a+sve2 "$here/sve/sve104.S" "$tmp/sve104"
set +e; "$runner" --vl 256 "$tmp/sve104"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve104 failed: exit=$rc" >&2; exit 1; }
echo "ok sve104: exit=$rc"

# sve105: SVE FCPY/FDUP floating-point immediate at VL=128
build_arch armv8.5-a+sve2 "$here/sve/sve105.S" "$tmp/sve105"
set +e; "$runner" "$tmp/sve105"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve105 failed: exit=$rc" >&2; exit 1; }
echo "ok sve105: exit=$rc"

# sve106: SVE FCPY/FDUP floating-point immediate at VL=256
build_arch armv8.5-a+sve2 "$here/sve/sve106.S" "$tmp/sve106"
set +e; "$runner" --vl 256 "$tmp/sve106"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve106 failed: exit=$rc" >&2; exit 1; }
echo "ok sve106: exit=$rc"

# sve107: SVE structured LD2/3/4 loads with offsets, predicates and wrapping groups at VL=128
build_arch armv8.5-a+sve2 "$here/sve/sve107.S" "$tmp/sve107"
set +e; "$runner" "$tmp/sve107"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve107 failed: exit=$rc" >&2; exit 1; }
echo "ok sve107: exit=$rc"

# sve108: SVE structured ST2/3/4 stores with offsets, predicates and wrapping groups at VL=256
build_arch armv8.5-a+sve2 "$here/sve/sve108.S" "$tmp/sve108"
set +e; "$runner" --vl 256 "$tmp/sve108"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve108 failed: exit=$rc" >&2; exit 1; }
echo "ok sve108: exit=$rc"

# sve109: SVE F32MM/F64MM FMMLA matrix multiply-accumulate at VL=128
build_arch armv9-a+sve2+f32mm+f64mm "$here/sve/sve109.S" "$tmp/sve109"
set +e; "$runner" "$tmp/sve109"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve109 failed: exit=$rc" >&2; exit 1; }
echo "ok sve109: exit=$rc"

# sve110: SVE F32MM/F64MM FMMLA matrix multiply-accumulate at VL=256
build_arch armv9-a+sve2+f32mm+f64mm "$here/sve/sve110.S" "$tmp/sve110"
set +e; "$runner" --vl 256 "$tmp/sve110"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve110 failed: exit=$rc" >&2; exit 1; }
echo "ok sve110: exit=$rc"

# sve111: SVE integer compare immediate signed/unsigned at VL=128
build_arch armv8.5-a+sve2 "$here/sve/sve111.S" "$tmp/sve111"
set +e; "$runner" "$tmp/sve111"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve111 failed: exit=$rc" >&2; exit 1; }
echo "ok sve111: exit=$rc"

# sve112: SVE integer compare immediate signed/unsigned at VL=256
build_arch armv8.5-a+sve2 "$here/sve/sve112.S" "$tmp/sve112"
set +e; "$runner" --vl 256 "$tmp/sve112"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve112 failed: exit=$rc" >&2; exit 1; }
echo "ok sve112: exit=$rc"

# sve113: SVE integer compare with wide elements at VL=128
build_arch armv8.5-a+sve2 "$here/sve/sve113.S" "$tmp/sve113"
set +e; "$runner" "$tmp/sve113"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve113 failed: exit=$rc" >&2; exit 1; }
echo "ok sve113: exit=$rc"

# sve114: SVE integer compare with wide elements at VL=256
build_arch armv8.5-a+sve2 "$here/sve/sve114.S" "$tmp/sve114"
set +e; "$runner" --vl 256 "$tmp/sve114"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve114 failed: exit=$rc" >&2; exit 1; }
echo "ok sve114: exit=$rc"

# sve115: SVE floating-point compare with zero immediate at VL=128
build_arch armv8.5-a+sve2 "$here/sve/sve115.S" "$tmp/sve115"
set +e; "$runner" "$tmp/sve115"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve115 failed: exit=$rc" >&2; exit 1; }
echo "ok sve115: exit=$rc"

# sve116: SVE floating-point compare with zero immediate at VL=256
build_arch armv8.5-a+sve2 "$here/sve/sve116.S" "$tmp/sve116"
set +e; "$runner" --vl 256 "$tmp/sve116"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve116 failed: exit=$rc" >&2; exit 1; }
echo "ok sve116: exit=$rc"

# sve117: SVE INSR and FABD instructions at VL=128
build_arch armv8.5-a+sve2 "$here/sve/sve117.S" "$tmp/sve117"
set +e; "$runner" "$tmp/sve117"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve117 failed: exit=$rc" >&2; exit 1; }
echo "ok sve117: exit=$rc"

# sve118: SVE INSR and FABD instructions at VL=256
build_arch armv8.5-a+sve2 "$here/sve/sve118.S" "$tmp/sve118"
set +e; "$runner" --vl 256 "$tmp/sve118"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve118 failed: exit=$rc" >&2; exit 1; }
echo "ok sve118: exit=$rc"

# sve119: SVE2 XAR XOR-and-rotate at VL=128
build_arch armv8.5-a+sve2 "$here/sve/sve119.S" "$tmp/sve119"
set +e; "$runner" "$tmp/sve119"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve119 failed: exit=$rc" >&2; exit 1; }
echo "ok sve119: exit=$rc"

# sve120: SVE2 XAR XOR-and-rotate at VL=256
build_arch armv8.5-a+sve2 "$here/sve/sve120.S" "$tmp/sve120"
set +e; "$runner" --vl 256 "$tmp/sve120"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve120 failed: exit=$rc" >&2; exit 1; }
echo "ok sve120: exit=$rc"

# sve121: SVE FMULX floating-point multiply at VL=128
build_arch armv8.5-a+sve2 "$here/sve/sve121.S" "$tmp/sve121"
set +e; "$runner" "$tmp/sve121"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve121 failed: exit=$rc" >&2; exit 1; }
echo "ok sve121: exit=$rc"

# sve122: SVE FMULX floating-point multiply at VL=256
build_arch armv8.5-a+sve2 "$here/sve/sve122.S" "$tmp/sve122"
set +e; "$runner" --vl 256 "$tmp/sve122"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve122 failed: exit=$rc" >&2; exit 1; }
echo "ok sve122: exit=$rc"

# sve123: SVE FDIVR floating-point reverse divide at VL=128
build_arch armv8.5-a+sve2 "$here/sve/sve123.S" "$tmp/sve123"
set +e; "$runner" "$tmp/sve123"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve123 failed: exit=$rc" >&2; exit 1; }
echo "ok sve123: exit=$rc"

# sve124: SVE FDIVR floating-point reverse divide at VL=256
build_arch armv8.5-a+sve2 "$here/sve/sve124.S" "$tmp/sve124"
set +e; "$runner" --vl 256 "$tmp/sve124"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve124 failed: exit=$rc" >&2; exit 1; }
echo "ok sve124: exit=$rc"

# sve125: SVE mixed-width/sign-extending LD1R replicate loads at VL=128
build_arch armv8.5-a+sve2 "$here/sve/sve125.S" "$tmp/sve125"
set +e; "$runner" "$tmp/sve125"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve125 failed: exit=$rc" >&2; exit 1; }
echo "ok sve125: exit=$rc"

# sve126: SVE mixed-width/sign-extending LD1R replicate loads at VL=256
build_arch armv8.5-a+sve2 "$here/sve/sve126.S" "$tmp/sve126"
set +e; "$runner" --vl 256 "$tmp/sve126"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve126 failed: exit=$rc" >&2; exit 1; }
echo "ok sve126: exit=$rc"

# sve127: SVE FP16 FABS/FNEG/FSQRT full and partial predicates at VL=128
build_arch armv8.5-a+sve2 "$here/sve/sve127.S" "$tmp/sve127"
set +e; "$runner" "$tmp/sve127"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve127 failed: exit=$rc" >&2; exit 1; }
echo "ok sve127: exit=$rc"

# sve128: SVE FP16 FABS/FNEG/FSQRT full and partial predicates at VL=256
build_arch armv8.5-a+sve2 "$here/sve/sve128.S" "$tmp/sve128"
set +e; "$runner" --vl 256 "$tmp/sve128"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve128 failed: exit=$rc" >&2; exit 1; }
echo "ok sve128: exit=$rc"

# sve129: SVE FP16 FRINTN/P/M/Z/A/X/I full and partial predicates at VL=128
build_arch armv8.5-a+sve2 "$here/sve/sve129.S" "$tmp/sve129"
set +e; "$runner" "$tmp/sve129"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve129 failed: exit=$rc" >&2; exit 1; }
echo "ok sve129: exit=$rc"

# sve130: SVE FP16 FRINTN/P/M/Z/A/X/I full and partial predicates at VL=256
build_arch armv8.5-a+sve2 "$here/sve/sve130.S" "$tmp/sve130"
set +e; "$runner" --vl 256 "$tmp/sve130"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve130 failed: exit=$rc" >&2; exit 1; }
echo "ok sve130: exit=$rc"

# sve131: SVE FP16 SCVTF/UCVTF/FCVTZS/FCVTZU full and partial predicates at VL=128
build_arch armv8.5-a+sve2 "$here/sve/sve131.S" "$tmp/sve131"
set +e; "$runner" "$tmp/sve131"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve131 failed: exit=$rc" >&2; exit 1; }
echo "ok sve131: exit=$rc"

# sve132: SVE FP16 SCVTF/UCVTF/FCVTZS/FCVTZU full and partial predicates at VL=256
build_arch armv8.5-a+sve2 "$here/sve/sve132.S" "$tmp/sve132"
set +e; "$runner" --vl 256 "$tmp/sve132"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve132 failed: exit=$rc" >&2; exit 1; }
echo "ok sve132: exit=$rc"

# sve133: SVE FP16 binary FADD/FSUB/FMUL/FDIV/FMAX/FMIN/FMAXNM/FMINNM at VL=128
build_arch armv8.5-a+sve2 "$here/sve/sve133.S" "$tmp/sve133"
set +e; "$runner" "$tmp/sve133"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve133 failed: exit=$rc" >&2; exit 1; }
echo "ok sve133: exit=$rc"

# sve134: SVE FP16 binary FADD/FSUB/FMUL/FDIV/FMAX/FMIN/FMAXNM/FMINNM at VL=256
build_arch armv8.5-a+sve2 "$here/sve/sve134.S" "$tmp/sve134"
set +e; "$runner" --vl 256 "$tmp/sve134"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve134 failed: exit=$rc" >&2; exit 1; }
echo "ok sve134: exit=$rc"

# sve135: SVE FP16 FMLA/FMLS/FMAD/FMSB full and partial predicates at VL=128
build_arch armv8.5-a+sve2 "$here/sve/sve135.S" "$tmp/sve135"
set +e; "$runner" "$tmp/sve135"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve135 failed: exit=$rc" >&2; exit 1; }
echo "ok sve135: exit=$rc"

# sve136: SVE FP16 FMLA/FMLS/FMAD/FMSB full and partial predicates at VL=256
build_arch armv8.5-a+sve2 "$here/sve/sve136.S" "$tmp/sve136"
set +e; "$runner" --vl 256 "$tmp/sve136"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve136 failed: exit=$rc" >&2; exit 1; }
echo "ok sve136: exit=$rc"

# sve137: SVE FP16 FNMLA/FNMLS/FNMAD/FNMSB full and partial predicates at VL=128
build_arch armv8.5-a+sve2 "$here/sve/sve137.S" "$tmp/sve137"
set +e; "$runner" "$tmp/sve137"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve137 failed: exit=$rc" >&2; exit 1; }
echo "ok sve137: exit=$rc"

# sve138: SVE FP16 FNMLA/FNMLS/FNMAD/FNMSB full and partial predicates at VL=256
build_arch armv8.5-a+sve2 "$here/sve/sve138.S" "$tmp/sve138"
set +e; "$runner" --vl 256 "$tmp/sve138"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve138 failed: exit=$rc" >&2; exit 1; }
echo "ok sve138: exit=$rc"

# sve139: SVE FP16 reductions FADDV/FADDA/FMAXV/FMINV/FMAXNMV/FMINNMV and scalar H FMOV at VL=128
build_arch armv8.5-a+sve2 "$here/sve/sve139.S" "$tmp/sve139"
set +e; "$runner" "$tmp/sve139"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve139 failed: exit=$rc" >&2; exit 1; }
echo "ok sve139: exit=$rc"

# sve140: SVE FP16 reductions FADDV/FADDA/FMAXV/FMINV/FMAXNMV/FMINNMV and scalar H FMOV at VL=256
build_arch armv8.5-a+sve2 "$here/sve/sve140.S" "$tmp/sve140"
set +e; "$runner" --vl 256 "$tmp/sve140"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve140 failed: exit=$rc" >&2; exit 1; }
echo "ok sve140: exit=$rc"

# sve141: SVE FP16 pairwise FADDP/FMAXP/FMINP/FMAXNMP/FMINNMP at VL=128
build_arch armv8.5-a+sve2 "$here/sve/sve141.S" "$tmp/sve141"
set +e; "$runner" "$tmp/sve141"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve141 failed: exit=$rc" >&2; exit 1; }
echo "ok sve141: exit=$rc"

# sve142: SVE FP16 pairwise FADDP/FMAXP/FMINP/FMAXNMP/FMINNMP at VL=256
build_arch armv8.5-a+sve2 "$here/sve/sve142.S" "$tmp/sve142"
set +e; "$runner" --vl 256 "$tmp/sve142"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve142 failed: exit=$rc" >&2; exit 1; }
echo "ok sve142: exit=$rc"

# sve145: SVE2 FCVTNT/FCVTLT/FCVTX narrowing/widening FP conversions at VL=128
build_arch armv8.5-a+sve2 "$here/sve/sve145.S" "$tmp/sve145"
set +e; "$runner" "$tmp/sve145"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve145 failed: exit=$rc" >&2; exit 1; }
echo "ok sve145: exit=$rc"

# sve146: SVE2 FCVTNT/FCVTLT/FCVTX narrowing/widening FP conversions at VL=256
build_arch armv8.5-a+sve2 "$here/sve/sve146.S" "$tmp/sve146"
set +e; "$runner" --vl 256 "$tmp/sve146"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve146 failed: exit=$rc" >&2; exit 1; }
echo "ok sve146: exit=$rc"

# sve147: SVE2 FRECPX reciprocal exponent at VL=128
build_arch armv8.5-a+sve2 "$here/sve/sve147.S" "$tmp/sve147"
set +e; "$runner" "$tmp/sve147"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve147 failed: exit=$rc" >&2; exit 1; }
echo "ok sve147: exit=$rc"

# sve148: SVE2 FRECPX reciprocal exponent at VL=256
build_arch armv8.5-a+sve2 "$here/sve/sve148.S" "$tmp/sve148"
set +e; "$runner" --vl 256 "$tmp/sve148"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve148 failed: exit=$rc" >&2; exit 1; }
echo "ok sve148: exit=$rc"

# sve149: SVE prefetch PRFB/PRFH/PRFW/PRFD hints at VL=128
build_arch armv8.5-a+sve2 "$here/sve/sve149.S" "$tmp/sve149"
set +e; "$runner" "$tmp/sve149"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve149 failed: exit=$rc" >&2; exit 1; }
echo "ok sve149: exit=$rc"

# sve150: SVE prefetch PRFB/PRFH/PRFW/PRFD hints at VL=256
build_arch armv8.5-a+sve2 "$here/sve/sve150.S" "$tmp/sve150"
set +e; "$runner" --vl 256 "$tmp/sve150"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve150 failed: exit=$rc" >&2; exit 1; }
echo "ok sve150: exit=$rc"

# sve151: SVE unpredicated MOVPRFX whole-register copy at VL=128
build_arch armv8.5-a+sve2 "$here/sve/sve151.S" "$tmp/sve151"
set +e; "$runner" "$tmp/sve151"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve151 failed: exit=$rc" >&2; exit 1; }
echo "ok sve151: exit=$rc"

# sve152: SVE unpredicated MOVPRFX whole-register copy at VL=256
build_arch armv8.5-a+sve2 "$here/sve/sve152.S" "$tmp/sve152"
set +e; "$runner" --vl 256 "$tmp/sve152"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve152 failed: exit=$rc" >&2; exit 1; }
echo "ok sve152: exit=$rc"

# sve153: full SVE PTRUE pattern semantics at VL=128
build_arch armv8.5-a+sve2 "$here/sve/sve153.S" "$tmp/sve153"
set +e; "$runner" "$tmp/sve153"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve153 failed: exit=$rc" >&2; exit 1; }
echo "ok sve153: exit=$rc"

# sve154: full SVE PTRUE pattern semantics at VL=256
build_arch armv8.5-a+sve2 "$here/sve/sve154.S" "$tmp/sve154"
set +e; "$runner" --vl 256 "$tmp/sve154"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve154 failed: exit=$rc" >&2; exit 1; }
echo "ok sve154: exit=$rc"

# sve155: SVE first-fault LDFF1 and non-fault LDNF1 contiguous loads at VL=128
build_arch armv8.5-a+sve2 "$here/sve/sve155.S" "$tmp/sve155"
set +e; "$runner" "$tmp/sve155"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve155 failed: exit=$rc" >&2; exit 1; }
echo "ok sve155: exit=$rc"

# sve156: SVE first-fault LDFF1 and non-fault LDNF1 contiguous loads at VL=256
build_arch armv8.5-a+sve2 "$here/sve/sve156.S" "$tmp/sve156"
set +e; "$runner" --vl 256 "$tmp/sve156"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve156 failed: exit=$rc" >&2; exit 1; }
echo "ok sve156: exit=$rc"

# sve157: SVE2 FLOGB floating-point base-2 logarithm exponent at VL=128
build_arch armv8.5-a+sve2 "$here/sve/sve157.S" "$tmp/sve157"
set +e; "$runner" "$tmp/sve157"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve157 failed: exit=$rc" >&2; exit 1; }
echo "ok sve157: exit=$rc"

# sve158: SVE2 FLOGB floating-point base-2 logarithm exponent at VL=256
build_arch armv8.5-a+sve2 "$here/sve/sve158.S" "$tmp/sve158"
set +e; "$runner" --vl 256 "$tmp/sve158"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve158 failed: exit=$rc" >&2; exit 1; }
echo "ok sve158: exit=$rc"

# sve159: SVE2 FCMLA floating-point complex multiply-add at VL=128
build_arch armv8.5-a+sve2 "$here/sve/sve159.S" "$tmp/sve159"
set +e; "$runner" "$tmp/sve159"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve159 failed: exit=$rc" >&2; exit 1; }
echo "ok sve159: exit=$rc"

# sve160: SVE2 FCMLA floating-point complex multiply-add at VL=256
build_arch armv8.5-a+sve2 "$here/sve/sve160.S" "$tmp/sve160"
set +e; "$runner" --vl 256 "$tmp/sve160"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve160 failed: exit=$rc" >&2; exit 1; }
echo "ok sve160: exit=$rc"

# sve161: SVE FSCALE floating-point adjust exponent at VL=128
build_arch armv8.5-a+sve2 "$here/sve/sve161.S" "$tmp/sve161"
set +e; "$runner" "$tmp/sve161"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve161 failed: exit=$rc" >&2; exit 1; }
echo "ok sve161: exit=$rc"

# sve162: SVE FSCALE floating-point adjust exponent at VL=256
build_arch armv8.5-a+sve2 "$here/sve/sve162.S" "$tmp/sve162"
set +e; "$runner" --vl 256 "$tmp/sve162"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve162 failed: exit=$rc" >&2; exit 1; }
echo "ok sve162: exit=$rc"

# sve163: SVE MAD/MSB multiply-add/subtract to multiplicand at VL=128
build_arch armv8.5-a+sve2 "$here/sve/sve163.S" "$tmp/sve163"
set +e; "$runner" "$tmp/sve163"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve163 failed: exit=$rc" >&2; exit 1; }
echo "ok sve163: exit=$rc"

# sve164: SVE MAD/MSB multiply-add/subtract to multiplicand at VL=256
build_arch armv8.5-a+sve2 "$here/sve/sve164.S" "$tmp/sve164"
set +e; "$runner" --vl 256 "$tmp/sve164"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve164 failed: exit=$rc" >&2; exit 1; }
echo "ok sve164: exit=$rc"

# sve165: SVE trigonometric FTSMUL/FTSSEL/FTMAD at VL=128
build_arch armv8.5-a+sve2 "$here/sve/sve165.S" "$tmp/sve165"
set +e; "$runner" "$tmp/sve165"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve165 failed: exit=$rc" >&2; exit 1; }
echo "ok sve165: exit=$rc"

# sve166: SVE trigonometric FTSMUL/FTSSEL/FTMAD at VL=256
build_arch armv8.5-a+sve2 "$here/sve/sve166.S" "$tmp/sve166"
set +e; "$runner" --vl 256 "$tmp/sve166"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve166 failed: exit=$rc" >&2; exit 1; }
echo "ok sve166: exit=$rc"

# sve167: SVE2 BFSCALE bfloat16 exponent adjust at VL=128
build_arch armv8.5-a+sve2 "$here/sve/sve167.S" "$tmp/sve167"
set +e; "$runner" "$tmp/sve167"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve167 failed: exit=$rc" >&2; exit 1; }
echo "ok sve167: exit=$rc"

# sve168: SVE2 BFSCALE bfloat16 exponent adjust at VL=256
build_arch armv8.5-a+sve2 "$here/sve/sve168.S" "$tmp/sve168"
set +e; "$runner" --vl 256 "$tmp/sve168"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve168 failed: exit=$rc" >&2; exit 1; }
echo "ok sve168: exit=$rc"

# sve169: strict single-rounding fused SVE FMA/FTMAD edge cases at VL=128
build_arch armv8.5-a+sve2 "$here/sve/sve169.S" "$tmp/sve169"
set +e; "$runner" "$tmp/sve169"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve169 failed: exit=$rc" >&2; exit 1; }
echo "ok sve169: exit=$rc"

# sve170: strict single-rounding fused SVE FMA/FTMAD edge cases at VL=256
build_arch armv8.5-a+sve2 "$here/sve/sve170.S" "$tmp/sve170"
set +e; "$runner" --vl 256 "$tmp/sve170"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve170 failed: exit=$rc" >&2; exit 1; }
echo "ok sve170: exit=$rc"

# sve171: SVE LDFF1/LDNF1 real fault suppression and FFR clearing at VL=128
build_arch armv8.5-a+sve2 "$here/sve/sve171.S" "$tmp/sve171"
set +e; "$runner" "$tmp/sve171"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve171 failed: exit=$rc" >&2; exit 1; }
echo "ok sve171: exit=$rc"

# sve172: SVE LDFF1/LDNF1 real fault suppression and FFR clearing at VL=256
build_arch armv8.5-a+sve2 "$here/sve/sve172.S" "$tmp/sve172"
set +e; "$runner" --vl 256 "$tmp/sve172"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve172 failed: exit=$rc" >&2; exit 1; }
echo "ok sve172: exit=$rc"

# sve173: SVE2 FP16/BF16 widening fused FMA/FMS edge cases at VL=128
build_arch armv8.6-a+sve2+bf16 "$here/sve/sve173.S" "$tmp/sve173"
set +e; "$runner" "$tmp/sve173"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve173 failed: exit=$rc" >&2; exit 1; }
echo "ok sve173: exit=$rc"

# sve174: SVE2 FMMLA widening FP16 to FP32 at VL=128
build_arch armv8.5-a+sve2 "$here/sve/sve174.S" "$tmp/sve174"
set +e; "$runner" "$tmp/sve174"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve174 failed: exit=$rc" >&2; exit 1; }
echo "ok sve174: exit=$rc"

# sve175: SVE2 FMMLA widening FP16 to FP32 at VL=256
build_arch armv8.5-a+sve2 "$here/sve/sve175.S" "$tmp/sve175"
set +e; "$runner" --vl 256 "$tmp/sve175"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve175 failed: exit=$rc" >&2; exit 1; }
echo "ok sve175: exit=$rc"

# sve176: SVE2 BFDOT/BFMMLA non-IEEE BF16 round-to-odd and flush edges at VL=128
build_arch armv8.6-a+sve2+bf16 "$here/sve/sve176.S" "$tmp/sve176"
set +e; "$runner" "$tmp/sve176"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve176 failed: exit=$rc" >&2; exit 1; }
echo "ok sve176: exit=$rc"

# sve177: SVE2 BFDOT/BFMMLA non-IEEE BF16 round-to-odd and flush edges at VL=256
build_arch armv8.6-a+sve2+bf16 "$here/sve/sve177.S" "$tmp/sve177"
set +e; "$runner" --vl 256 "$tmp/sve177"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve177 failed: exit=$rc" >&2; exit 1; }
echo "ok sve177: exit=$rc"

# sve178: SVE2 BFDOT indexed element at VL=128
build_arch armv8.6-a+sve2+bf16 "$here/sve/sve178.S" "$tmp/sve178"
set +e; "$runner" "$tmp/sve178"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve178 failed: exit=$rc" >&2; exit 1; }
echo "ok sve178: exit=$rc"

# sve179: SVE2 BFDOT indexed element at VL=256
build_arch armv8.6-a+sve2+bf16 "$here/sve/sve179.S" "$tmp/sve179"
set +e; "$runner" --vl 256 "$tmp/sve179"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve179 failed: exit=$rc" >&2; exit 1; }
echo "ok sve179: exit=$rc"

# sve180: SVE unpredicated FRECPE/FRSQRTE H/S/D at VL=128
build_arch armv8.5-a+sve "$here/sve/sve180.S" "$tmp/sve180"
set +e; "$runner" "$tmp/sve180"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve180 failed: exit=$rc" >&2; exit 1; }
echo "ok sve180: exit=$rc"

# sve181: SVE unpredicated FRECPE/FRSQRTE H/S/D at VL=256
build_arch armv8.5-a+sve "$here/sve/sve181.S" "$tmp/sve181"
set +e; "$runner" --vl 256 "$tmp/sve181"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve181 failed: exit=$rc" >&2; exit 1; }
echo "ok sve181: exit=$rc"

# sve143: SVE2 saturating predicate-count SQINCP/UQINCP/SQDECP/UQDECP at VL=128
build_arch armv8.5-a+sve2 "$here/sve/sve143.S" "$tmp/sve143"
set +e; "$runner" "$tmp/sve143"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve143 failed: exit=$rc" >&2; exit 1; }
echo "ok sve143: exit=$rc"

# sve144: SVE2 saturating predicate-count SQINCP/UQINCP/SQDECP/UQDECP at VL=256
build_arch armv8.5-a+sve2 "$here/sve/sve144.S" "$tmp/sve144"
set +e; "$runner" --vl 256 "$tmp/sve144"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sve144 failed: exit=$rc" >&2; exit 1; }
echo "ok sve144: exit=$rc"

# sme1: SME SMSTART/SMSTOP control and ZERO {ZA}
build_arch armv9-a+sme "$here/sve/sme1.S" "$tmp/sme1"
set +e; "$runner" "$tmp/sme1"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sme1 failed: exit=$rc" >&2; exit 1; }
echo "ok sme1: exit=$rc"

# sme2: SME ZA tile MOVA and LD1W/ST1W ZA load/store horizontal/vertical slices
build_arch armv9-a+sme "$here/sve/sme2.S" "$tmp/sme2"
set +e; "$runner" "$tmp/sme2"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sme2 failed: exit=$rc" >&2; exit 1; }
echo "ok sme2: exit=$rc"

# sme3: SME2 MOVAZ and ZT0 LDR/STR
build_arch armv9-a+sme "$here/sve/sme3.S" "$tmp/sme3"
set +e; "$runner" "$tmp/sme3"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sme3 failed: exit=$rc" >&2; exit 1; }
echo "ok sme3: exit=$rc"

# sme4: SME ADDHA/ADDVA vector-to-ZA-tile accumulation
build_arch armv9-a+sme "$here/sve/sme4.S" "$tmp/sme4"
set +e; "$runner" "$tmp/sme4"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sme4 failed: exit=$rc" >&2; exit 1; }
echo "ok sme4: exit=$rc"

# sme5: SME SMOPA/UMOPA/SUMOPA/USMOPA outer-product accumulate
build_arch armv9-a+sme "$here/sve/sme5.S" "$tmp/sme5"
set +e; "$runner" "$tmp/sme5"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sme5 failed: exit=$rc" >&2; exit 1; }
echo "ok sme5: exit=$rc"

# sme6: SME2 LUTI2/LUTI4 lookup-table expansion using ZT0
build_arch armv9-a+sme "$here/sve/sme6.S" "$tmp/sme6"
set +e; "$runner" "$tmp/sme6"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sme6 failed: exit=$rc" >&2; exit 1; }
echo "ok sme6: exit=$rc"

# sme7: SME FMOPA/FMOPS 32-bit floating-point outer-product accumulate
build_arch armv9-a+sme "$here/sve/sme7.S" "$tmp/sme7"
set +e; "$runner" "$tmp/sme7"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sme7 failed: exit=$rc" >&2; exit 1; }
echo "ok sme7: exit=$rc"

# sme8: SME BFMOPA/BFMOPS BF16-to-FP32 outer-product accumulate
build_arch armv9-a+sme "$here/sve/sme8.S" "$tmp/sme8"
set +e; "$runner" "$tmp/sme8"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sme8 failed: exit=$rc" >&2; exit 1; }
echo "ok sme8: exit=$rc"

# sme9: SME2 ZERO {ZT0}
build_arch armv9-a+sme "$here/sve/sme9.S" "$tmp/sme9"
set +e; "$runner" "$tmp/sme9"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sme9 failed: exit=$rc" >&2; exit 1; }
echo "ok sme9: exit=$rc"

# sme10: SME2 MOVT ZT0 vector/scalar table transfers at VL=128
build_arch armv9-a+sme "$here/sve/sme10.S" "$tmp/sme10"
set +e; "$runner" "$tmp/sme10"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sme10 failed: exit=$rc" >&2; exit 1; }
echo "ok sme10: exit=$rc"

# sme11: SME2 MOVT ZT0 vector/scalar table transfers at VL=256
build_arch armv9-a+sme "$here/sve/sme11.S" "$tmp/sme11"
set +e; "$runner" --vl 256 "$tmp/sme11"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sme11 failed: exit=$rc" >&2; exit 1; }
echo "ok sme11: exit=$rc"

# sme12: SME2 multi-vector SEL and PTRUE predicate-as-counter at VL=128
build_arch armv9-a+sme "$here/sve/sme12.S" "$tmp/sme12"
set +e; "$runner" "$tmp/sme12"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sme12 failed: exit=$rc" >&2; exit 1; }
echo "ok sme12: exit=$rc"

# sme13: SME2 multi-vector SEL and PTRUE predicate-as-counter at VL=256
build_arch armv9-a+sme "$here/sve/sme13.S" "$tmp/sme13"
set +e; "$runner" --vl 256 "$tmp/sme13"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sme13 failed: exit=$rc" >&2; exit 1; }
echo "ok sme13: exit=$rc"

# sme14: SVE2.1/SME2 predicate-as-counter CNTP/PEXT/WHILE at VL=128
build_arch armv9-a+sme "$here/sve/sme14.S" "$tmp/sme14"
set +e; "$runner" "$tmp/sme14"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sme14 failed: exit=$rc" >&2; exit 1; }
echo "ok sme14: exit=$rc"

# sme15: SVE2.1/SME2 predicate-as-counter CNTP/PEXT/WHILE at VL=256
build_arch armv9-a+sme "$here/sve/sme15.S" "$tmp/sme15"
set +e; "$runner" --vl 256 "$tmp/sme15"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sme15 failed: exit=$rc" >&2; exit 1; }
echo "ok sme15: exit=$rc"

# sme16: SME2 multi-vector MOVA and ZERO single-vector groups at VL=128
build_arch armv9-a+sme "$here/sve/sme16.S" "$tmp/sme16"
set +e; "$runner" "$tmp/sme16"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sme16 failed: exit=$rc" >&2; exit 1; }
echo "ok sme16: exit=$rc"

# sme17: SME2 four-register 64-bit MOVA and ZERO double/quad-vector groups at VL=256
build_arch armv9-a+sme "$here/sve/sme17.S" "$tmp/sme17"
set +e; "$runner" --vl 256 "$tmp/sme17"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sme17 failed: exit=$rc" >&2; exit 1; }
echo "ok sme17: exit=$rc"

# sme18: SME2 array-form MOVA two/four-register moves with Wv/offset selection
build_arch armv9-a+sme "$here/sve/sme18.S" "$tmp/sme18"
set +e; "$runner" "$tmp/sme18"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sme18 failed: exit=$rc" >&2; exit 1; }
echo "ok sme18: exit=$rc"

# signal_sve: SVE Z/P context save/restore across signal delivery (VL=256)
build_arch armv8.1-a+sve "$here/signals/signal_sve.S" "$tmp/signal_sve"
set +e; "$runner" --vl 256 "$tmp/signal_sve"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "signal_sve failed: exit=$rc" >&2; exit 1; }
echo "ok signal_sve: exit=$rc"

# kill_tkill: process-directed kill thread selection and tkill delivery
build "$here/threads/kill_tkill.S" "$tmp/kill_tkill"
set +e; "$runner" "$tmp/kill_tkill"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "kill_tkill failed: exit=$rc" >&2; exit 1; }
echo "ok kill_tkill: exit=$rc"

# group_signal: shared process pending signal, deferred all-blocked delivery, siginfo union
build "$here/threads/group_signal.S" "$tmp/group_signal"
set +e; "$runner" "$tmp/group_signal"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "group_signal failed: exit=$rc" >&2; exit 1; }
echo "ok group_signal: exit=$rc"

# rt_queue: real-time queued signals (rt_sigqueueinfo/rt_tgsigqueueinfo), FIFO and siginfo payload
build "$here/threads/rt_queue.S" "$tmp/rt_queue"
set +e; "$runner" "$tmp/rt_queue"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "rt_queue failed: exit=$rc" >&2; exit 1; }
echo "ok rt_queue: exit=$rc"

# signal_flags: SA_NODEFER, SA_RESETHAND and self-blocking handler mask
build "$here/signals/signal_flags.S" "$tmp/signal_flags"
set +e; "$runner" "$tmp/signal_flags"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "signal_flags failed: exit=$rc" >&2; exit 1; }
echo "ok signal_flags: exit=$rc"

# signal_action: real rt_sigaction/kill/rt_sigprocmask/rt_sigreturn delivery
build "$here/signals/signal_action.S" "$tmp/signal_action"
set +e; "$runner" "$tmp/signal_action"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "signal_action failed: exit=$rc" >&2; exit 1; }
echo "ok signal_action: exit=$rc"

# signal_frame: full GPR/SIMD signal frame restore and sigaltstack
build "$here/signals/signal_frame.S" "$tmp/signal_frame"
set +e; "$runner" "$tmp/signal_frame"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "signal_frame failed: exit=$rc" >&2; exit 1; }
echo "ok signal_frame: exit=$rc"

# fault_signal: synchronous SIGILL/SIGSEGV delivery with siginfo + esr_context.esr
build "$here/signals/fault_signal.S" "$tmp/fault_signal"
set +e; "$runner" "$tmp/fault_signal"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "fault_signal failed: exit=$rc" >&2; exit 1; }
echo "ok fault_signal: exit=$rc"

# at_el0: privileged AT instructions are UNDEFINED/SIGILL at EL0
build_arch armv8.7-a "$here/signals/at_el0.S" "$tmp/at_el0"
set +e; "$runner" "$tmp/at_el0"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "at_el0 failed: exit=$rc" >&2; exit 1; }
echo "ok at_el0: exit=$rc"

# dc_priv_el0: privileged tagged DC instructions are UNDEFINED/SIGILL at EL0
build_arch armv8.5-a+memtag "$here/signals/dc_priv_el0.S" "$tmp/dc_priv_el0"
set +e; "$runner" "$tmp/dc_priv_el0"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "dc_priv_el0 failed: exit=$rc" >&2; exit 1; }
echo "ok dc_priv_el0: exit=$rc"

# spsel_el0: EL0 MRS/MSR SPSel is UNDEFINED/SIGILL (EL1-only register)
build_arch armv8.5-a "$here/signals/spsel_el0.S" "$tmp/spsel_el0"
set +e; "$runner" "$tmp/spsel_el0"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "spsel_el0 failed: exit=$rc" >&2; exit 1; }
echo "ok spsel_el0: exit=$rc"

# msr_imm_el0: EL0 MSR DAIFSet/DAIFClr (UMA=0) and SPSel immediate are SIGILL
build_arch armv8.5-a "$here/signals/msr_imm_el0.S" "$tmp/msr_imm_el0"
set +e; "$runner" "$tmp/msr_imm_el0"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "msr_imm_el0 failed: exit=$rc" >&2; exit 1; }
echo "ok msr_imm_el0: exit=$rc"

# sysreg_el0_priv: EL0 CurrentEL/SP_EL0/DAIF accesses are UNDEFINED/SIGILL
build_arch armv8.5-a "$here/signals/sysreg_el0_priv.S" "$tmp/sysreg_el0_priv"
set +e; "$runner" "$tmp/sysreg_el0_priv"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "sysreg_el0_priv failed: exit=$rc" >&2; exit 1; }
echo "ok sysreg_el0_priv: exit=$rc"

# hlt_el0: HLT #imm16 is UNDEFINED/SIGILL when halting debug is disabled
build_arch armv8.5-a "$here/signals/hlt_el0.S" "$tmp/hlt_el0"
set +e; "$runner" "$tmp/hlt_el0"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "hlt_el0 failed: exit=$rc" >&2; exit 1; }
echo "ok hlt_el0: exit=$rc"

# thread_futex: clone threads + futex WAIT/WAKE + CLEAR_TID
build "$here/threads/thread_futex.S" "$tmp/thread_futex"
set +e; "$runner" "$tmp/thread_futex"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "thread_futex failed: exit=$rc" >&2; exit 1; }
echo "ok thread_futex: exit=$rc"

# tls: TPIDR_EL0/TPIDRRO_EL0 and clone CLONE_SETTLS / TLS inheritance
build "$here/threads/tls.S" "$tmp/tls"
set +e; "$runner" "$tmp/tls"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "tls failed: exit=$rc" >&2; exit 1; }
echo "ok tls: exit=$rc"

# tgkill_restart: thread-directed tgkill, SA_RESTART restart and EINTR semantics
build "$here/threads/tgkill_restart.S" "$tmp/tgkill_restart"
set +e; "$runner" "$tmp/tgkill_restart"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "tgkill_restart failed: exit=$rc" >&2; exit 1; }
echo "ok tgkill_restart: exit=$rc"

# fork_wait4: real fork (clone+SIGCHLD), blocking wait4, memory isolation, pgid/sid
build "$here/threads/fork_wait4.S" "$tmp/fork_wait4"
set +e; "$runner" "$tmp/fork_wait4"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "fork_wait4 failed: exit=$rc" >&2; exit 1; }
echo "ok fork_wait4: exit=$rc"

# fork_wait_group: wait4 negative-pid process-group filter and pid 0 same-group filter
build "$here/threads/fork_wait_group.S" "$tmp/fork_wait_group"
set +e; "$runner" "$tmp/fork_wait_group"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "fork_wait_group failed: exit=$rc" >&2; exit 1; }
echo "ok fork_wait_group: exit=$rc"

# fork_group_kill: broadcast kill(-pgid, sig) to a child process group
build "$here/threads/fork_group_kill.S" "$tmp/fork_group_kill"
set +e; "$runner" "$tmp/fork_group_kill"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "fork_group_kill failed: exit=$rc" >&2; exit 1; }
echo "ok fork_group_kill: exit=$rc"

# clone_vm_shared: CLONE_VM non-thread process shared memory and wait4
build "$here/threads/clone_vm_shared.S" "$tmp/clone_vm_shared"
set +e; "$runner" "$tmp/clone_vm_shared"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "clone_vm_shared failed: exit=$rc" >&2; exit 1; }
echo "ok clone_vm_shared: exit=$rc"

# wait4_restart: signal interruption of blocking wait4 (EINTR and SA_RESTART)
build "$here/threads/wait4_restart.S" "$tmp/wait4_restart"
set +e; "$runner" "$tmp/wait4_restart"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "wait4_restart failed: exit=$rc" >&2; exit 1; }
echo "ok wait4_restart: exit=$rc"

# waitid: idtype selection, WEXITED/WNOHANG/WNOWAIT, siginfo/rusage, EINTR/SA_RESTART
build "$here/threads/waitid.S" "$tmp/waitid"
set +e; "$runner" "$tmp/waitid"; rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "waitid failed: exit=$rc" >&2; exit 1; }
echo "ok waitid: exit=$rc"

# execve: failed execve preserves image; successful execve loads target with argv/envp
build "$here/threads/execve_target.S" "$tmp/execve_target"
build "$here/threads/execve_main.S" "$tmp/execve_main"
set +e
( cd "$tmp" && "$runner" ./execve_main )
rc=$?
set -e
[ "$rc" -eq 0 ] || { echo "execve_restart failed: exit=$rc" >&2; exit 1; }
echo "ok execve_restart: exit=$rc"

# clone3: clone_args validation, stack_size/TLS and CLONE_THREAD (QEMU self-skip)
build "$here/threads/clone3.S" "$tmp/clone3"
set +e; ( cd "$tmp" && "$runner" ./clone3 ); rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "clone3 failed: exit=$rc" >&2; exit 1; }
echo "ok clone3: exit=$rc"

# execveat: flags/empty-path/symlink validation and dirfd-relative exec
build "$here/syscalls/execveat.S" "$tmp/execveat"
mkdir -p "$tmp/exdir"
cp "$tmp/execve_target" "$tmp/exdir/execve_target"
set +e; ( cd "$tmp" && "$runner" ./execveat ); rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "execveat failed: exit=$rc" >&2; exit 1; }
echo "ok execveat: exit=$rc"

# pidfd: open/send_signal/getfd validation, CLOEXEC and EBADF/EINVAL/ESRCH
build "$here/syscalls/pidfd.S" "$tmp/pidfd"
set +e; ( cd "$tmp" && "$runner" ./pidfd ); rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "pidfd failed: exit=$rc" >&2; exit 1; }
echo "ok pidfd: exit=$rc"

# copy_file_range: implicit/explicit offsets, overwrite/append, errors
build "$here/syscalls/copy_file_range.S" "$tmp/copy_file_range"
set +e; ( cd "$tmp" && "$runner" ./copy_file_range ); rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "copy_file_range failed: exit=$rc" >&2; exit 1; }
echo "ok copy_file_range: exit=$rc"

# process_vm_readv/writev: self-memory iovec copies, truncation and errors
build "$here/syscalls/process_vm.S" "$tmp/process_vm"
set +e; ( cd "$tmp" && "$runner" ./process_vm ); rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "process_vm failed: exit=$rc" >&2; exit 1; }
echo "ok process_vm: exit=$rc"

# flock: shared/exclusive locks, dup conversion/unlock and EAGAIN/EINVAL/EBADF
build "$here/syscalls/flock.S" "$tmp/flock"
set +e; ( cd "$tmp" && "$runner" ./flock ); rc=$?; set -e
[ "$rc" -eq 0 ] || { echo "flock failed: exit=$rc" >&2; exit 1; }
echo "ok flock: exit=$rc"

# literal: print hi! and exit 0
build "$here/literal/literal.S" "$tmp/literal"
out=$("$runner" "$tmp/literal" 2>&1 || true)
[ "$out" = "hi!" ] || { echo "literal output mismatch: [$out]" >&2; exit 1; }
echo "ok literal: $out"
