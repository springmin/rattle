// SPDX-License-Identifier: Apache-2.0
// FEAT_RPRFM range prefetch instructions are no-ops and preserve registers.
.global _start
.text
_start:
    mov x0, #0x11
    mov x1, #0x22
    mov x2, #0x33
    .inst 0xF8A04818          // rprfm #0, x0, [x0]
    .inst 0xF8A14859          // rprfm #1, x1, [x2]
    .inst 0xF8A1785F          // rprfm #31, x1, [x2]
    cmp x0, #0x11
    b.ne fail
    cmp x1, #0x22
    b.ne fail
    cmp x2, #0x33
    b.ne fail
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #1
    mov x8, #94
    svc #0
