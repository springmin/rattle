// SPDX-License-Identifier: Apache-2.0
// Reads GMID_EL1.BS and checks default 64-byte LDGM/STGM block behavior.
.global _start
.text
_start:
    mrs x0, gmid_el1
    cmp x0, #4
    b.ne fail

    sub sp, sp, #256
    mov x19, sp
    and x20, x19, #-256

    mov x1, #0x4321
    stgm x1, [x20]
    ldgm x2, [x20]
    cmp x2, x1
    b.ne fail

    mov sp, x19
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #1
    mov x8, #94
    svc #0
