// SPDX-License-Identifier: Apache-2.0
// Linux real-time queued signals: rt_sigqueueinfo / rt_tgsigqueueinfo,
// FIFO per-signal delivery, and full 128-byte siginfo payload propagation.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
_start:
    sub sp, sp, #64
    // Capture caller pid/uid expected by rt_sigqueueinfo.
    mov x8, #172
    svc #0
    mov x19, x0
    mov x8, #174
    svc #0
    mov x20, x0
    mov x8, #178
    svc #0
    mov x21, x0
    // Install handlers for SIGRTMIN (32) and SIGRTMIN+1 (33).
    ADDR x1, handler32
    str x1, [sp, #0]
    str xzr, [sp, #8]
    ADDR x1, restorer_stub
    str x1, [sp, #16]
    str xzr, [sp, #24]
    mov x0, #32
    mov x1, sp
    mov x2, #0
    mov x3, #8
    mov x8, #134
    svc #0
    cbnz x0, fail
    ADDR x1, handler33
    str x1, [sp, #0]
    str xzr, [sp, #8]
    ADDR x1, restorer_stub
    str x1, [sp, #16]
    str xzr, [sp, #24]
    mov x0, #33
    mov x1, sp
    mov x2, #0
    mov x3, #8
    mov x8, #134
    svc #0
    cbnz x0, fail

    // Block signals 32 and 33 so queued entries accumulate.
    mov x1, #0x780000000
    str x1, [sp]
    mov x0, #0
    mov x1, sp
    mov x2, #0
    mov x3, #8
    mov x8, #135
    svc #0
    cbnz x0, fail

    // Prepare siginfo: si_signo=32, si_code=SI_QUEUE(-1), caller pid/uid, si_value.
    ADDR x2, si_buf
    mov w1, #32
    str w1, [x2, #0]
    mov w1, #-1
    str w1, [x2, #8]
    str w19, [x2, #16]
    str w20, [x2, #20]
    mov x1, #0x1111
    str x1, [x2, #24]
    mov x0, x19
    mov x1, #32
    mov x2, x2
    mov x8, #138
    svc #0
    cbnz x0, fail
    ADDR x2, si_buf
    mov x1, #0x2222
    str x1, [x2, #24]
    mov x0, x19
    mov x1, #32
    mov x2, x2
    mov x8, #138
    svc #0
    cbnz x0, fail
    ADDR x2, si_buf
    mov x1, #0x3333
    str x1, [x2, #24]
    mov x0, x19
    mov x1, #32
    mov x2, x2
    mov x8, #138
    svc #0
    cbnz x0, fail

    // Thread-directed queued signal 33 with distinct payload.
    ADDR x3, si_buf
    mov w1, #33
    str w1, [x3, #0]
    mov w1, #-1
    str w1, [x3, #8]
    str w19, [x3, #16]
    str w20, [x3, #20]
    mov x1, #0x4444
    str x1, [x3, #24]
    mov x0, x19
    mov x1, x21
    mov x2, #33
    mov x3, x3
    mov x8, #240
    svc #0
    cbnz x0, fail

    // While blocked no handler may have run.
    ADDR x9, count32
    ldr w1, [x9]
    cbnz w1, fail
    ADDR x9, count33
    ldr w1, [x9]
    cbnz w1, fail

    // Unblock both; queued entries must deliver FIFO: three times 32, then 33.
    mov x1, #0x780000000
    str x1, [sp]
    mov x0, #1
    mov x1, sp
    mov x2, #0
    mov x3, #8
    mov x8, #135
    svc #0
    cbnz x0, fail
wait_done:
    ADDR x9, count32
    ldr w1, [x9]
    ADDR x9, count33
    ldr w2, [x9]
    cmp w1, #3
    b.ne wait_done
    cmp w2, #1
    b.ne wait_done

    // Verify FIFO payload values and thread-directed payload.
    ADDR x9, vals32
    ldr x1, [x9, #0]
    mov x2, #0x1111
    cmp x1, x2
    b.ne fail
    ldr x1, [x9, #8]
    mov x2, #0x2222
    cmp x1, x2
    b.ne fail
    ldr x1, [x9, #16]
    mov x2, #0x3333
    cmp x1, x2
    b.ne fail
    ADDR x9, val33
    ldr x1, [x9]
    mov x2, #0x4444
    cmp x1, x2
    b.ne fail

    mov x0, #0
    mov x8, #94
    svc #0

handler32:
    ADDR x9, count32
    ldr w10, [x9]
    ldr w11, [x1]
    cmp w11, #32
    b.ne fail
    ldr w11, [x1, #8]
    cmn w11, #1
    b.ne fail
    ldr w11, [x1, #16]
    cmp w11, w19
    b.ne fail
    ldr w11, [x1, #20]
    cmp w11, w20
    b.ne fail
    ldr x11, [x1, #24]
    ADDR x12, vals32
    add x12, x12, x10, lsl #3
    str x11, [x12]
    add w10, w10, #1
    str w10, [x9]
    ret

handler33:
    ADDR x9, count33
    ldr w10, [x9]
    ldr w11, [x1]
    cmp w11, #33
    b.ne fail
    ldr w11, [x1, #8]
    cmn w11, #1
    b.ne fail
    ldr w11, [x1, #16]
    cmp w11, w19
    b.ne fail
    ldr w11, [x1, #20]
    cmp w11, w20
    b.ne fail
    ldr x11, [x1, #24]
    ADDR x12, val33
    str x11, [x12]
    add w10, w10, #1
    str w10, [x9]
    ret

restorer_stub:
    mov x8, #139
    svc #0

fail:
    mov x0, #63
    mov x8, #94
    svc #0

.section .data
.balign 8
count32: .word 0
count33: .word 0
.balign 8
vals32: .quad 0,0,0,0
val33: .quad 0
.balign 16
si_buf:
    .space 128
