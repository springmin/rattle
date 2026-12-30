// SPDX-License-Identifier: Apache-2.0
// FEAT_SPECRES/SPECRES2 prediction-restriction SYS aliases are no-ops and
// preserve register state.
.global _start
.text
_start:
    mov x0, #0x55
    mov x1, #0x66
    mov x2, #0x77
    mov x3, #0x88
    .inst 0xD50B7380          // cfprctx x0
    .inst 0xD50B73A1          // dvprctx x1
    .inst 0xD50B73E2          // cpprctx x2
    .inst 0xD50B73C3          // cosprctx x3
    cmp x0, #0x55
    b.ne fail
    cmp x1, #0x66
    b.ne fail
    cmp x2, #0x77
    b.ne fail
    cmp x3, #0x88
    b.ne fail
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #1
    mov x8, #94
    svc #0
