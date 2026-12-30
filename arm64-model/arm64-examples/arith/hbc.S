// SPDX-License-Identifier: Apache-2.0
// FEAT_HBC BC.<cond> hinted conditional branches use bit 4 in the B.cond
// encoding; condition evaluation and target selection match B.<cond>.
.global _start
.text
_start:
    // BC.EQ #8 taken when Z=1: skip the following branch to fail.
    mov x9, #0
    cmp x9, #0
    .inst 0x54000050
    b fail

    // BC.NE #8 taken when Z=0: skip the following branch to fail.
    mov x9, #0
    cmp x9, #1
    .inst 0x54000051
    b fail

    // BC.HI #8 taken when C=1, Z=0 (2 > 1 unsigned).
    mov x1, #2
    cmp x1, #1
    .inst 0x54000058
    b fail

    // BC.EQ #8 not taken when Z=0: fall through, then skip taken target.
    mov x9, #0
    cmp x9, #1
    .inst 0x54000050
    b ok1
    b fail
ok1:
    // Plain B.EQ #8 still works and is decoded separately from BC.
    mov x9, #0
    cmp x9, #0
    .inst 0x54000040
    b fail

    // Again BC.EQ not taken continues after the instruction.
    mov x9, #0
    cmp x9, #1
    .inst 0x54000050
    b ok2
    b fail
ok2:
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #1
    mov x8, #94
    svc #0
