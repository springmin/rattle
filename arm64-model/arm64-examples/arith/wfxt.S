// SPDX-License-Identifier: Apache-2.0
// FEAT_WFxT WFET/WFIT timed wait instructions execute without modifying
// general registers or memory in the sequential user-mode runner.
.global _start
.text
_start:
    sub sp, sp, #64
    mov x20, sp
    mov x9, #0x1234
    str x9, [x20]

    mov x1, #1000
    mov x2, #2000
    wfet x1
    wfit x2
    wfet xzr
    wfit xzr

    cmp x1, #1000
    b.ne fail
    cmp x2, #2000
    b.ne fail
    ldr x3, [x20]
    cmp x3, x9
    b.ne fail

    mov sp, x20
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #1
    mov x8, #94
    svc #0
