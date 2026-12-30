// SPDX-License-Identifier: Apache-2.0
// MRS MPIDR_EL1 returns the emulated UP/MT reset value 0x80000000.
.global _start
.text
_start:
    mrs x1, mpidr_el1
    movz x2, #0x8000, lsl #16
    cmp x1, x2
    b.ne fail
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #1
    mov x8, #94
    svc #0
