// SPDX-License-Identifier: Apache-2.0
// SVE LDFF1/LDNF1 real memory fault suppression, FFR clearing and first-fault SIGSEGV.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
_start:
    sub sp, sp, #4096
    ptrue p0.b
    ptrue p1.b

    // Install SIGSEGV handler for the LDFF1 first-active fault check.
    ADDR x1, segv_handler
    str x1, [sp, #0]
    str xzr, [sp, #8]
    ADDR x1, restorer_stub
    str x1, [sp, #16]
    str xzr, [sp, #24]
    mov x0, #11
    mov x1, sp
    mov x2, #0
    mov x3, #8
    mov x8, #134
    svc #0
    cbnz x0, fail

    // Base = end of initial stack mapping - 4 bytes.
    movz x9, #1, lsl #16
    add x9, x9, #0x1000
    add x8, sp, x9
    sub x8, x8, #4
    movz w10, #0xC3D4
    movk w10, #0xA1B2, lsl #16
    str w10, [x8]

    // LDFF1B: lanes 0..3 readable, lane 4 crosses into unmapped page.
    setffr
    ldff1b {z0.b}, p1/z, [x8]
    rdffr p2.b
    cntp x0, p0, p2.b
    cmp x0, #4
    b.ne fail
    add x9, sp, #64
    st1b {z0.b}, p0, [x9]
    ldrb w10, [x9, #0]
    cmp w10, #0xD4
    b.ne fail
    ldrb w10, [x9, #1]
    cmp w10, #0xC3
    b.ne fail
    ldrb w10, [x9, #2]
    cmp w10, #0xB2
    b.ne fail
    ldrb w10, [x9, #3]
    cmp w10, #0xA1
    b.ne fail
    ldrb w10, [x9, #4]
    cbnz w10, fail

    // LDNF1B on same partial mapping: suppress fault, same FFR clearing.
    setffr
    ldnf1b {z0.b}, p1/z, [x8]
    rdffr p2.b
    cntp x0, p0, p2.b
    cmp x0, #4
    b.ne fail
    add x9, sp, #96
    st1b {z0.b}, p0, [x9]
    ldrb w10, [x9, #0]
    cmp w10, #0xD4
    b.ne fail
    ldrb w10, [x9, #3]
    cmp w10, #0xA1
    b.ne fail
    ldrb w10, [x9, #4]
    cbnz w10, fail

    // Fully readable LDFF1/LDNF1 must not modify FFR.
    ADDR x8, validdata
    setffr
    ldff1b {z0.b}, p1/z, [x8]
    rdffr p2.b
    cntb x2
    cntp x0, p0, p2.b
    cmp x0, x2
    b.ne fail
    setffr
    ldnf1b {z0.b}, p1/z, [x8]
    rdffr p2.b
    cntp x0, p0, p2.b
    cmp x0, x2
    b.ne fail

    // LDNF1B from fully unmapped address: no SIGSEGV, FFR clears, result zero.
    ADDR x9, unmapped_addr
    ldr x8, [x9]
    setffr
    ldnf1b {z0.b}, p1/z, [x8]
    rdffr p2.b
    cntp x0, p0, p2.b
    cbnz x0, fail
    add x9, sp, #128
    st1b {z0.b}, p0, [x9]
    ldr x10, [x9]
    cbnz x10, fail
    ldr x10, [x9, #8]
    cbnz x10, fail
    ADDR x9, segv_count
    ldr w10, [x9]
    cbnz w10, fail

    // LDFF1B first active element fault: must deliver a real SIGSEGV.
    ADDR x9, unmapped_addr
    ldr x8, [x9]
    ldff1b {z0.b}, p1/z, [x8]
    ADDR x9, segv_count
    ldr w10, [x9]
    cmp w10, #1
    b.ne fail

    mov x0, #0
    mov x8, #94
    svc #0

segv_handler:
    ldr w9, [x1]
    cmp w9, #11
    b.ne fail
    ldr w10, [x1, #8]
    cmp w10, #1
    b.ne fail
    ldr x11, [x1, #16]
    ADDR x12, unmapped_addr
    ldr x12, [x12]
    cmp x11, x12
    b.ne fail
    ADDR x9, segv_count
    ldr w10, [x9]
    add w10, w10, #1
    str w10, [x9]
    ldr x11, [x2, #440]
    add x11, x11, #4
    str x11, [x2, #440]
    ret

restorer_stub:
    mov x8, #139
    svc #0

fail:
    mov x0, #64
    mov x8, #94
    svc #0

.section .data
.balign 16
validdata:
    .byte 0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15
    .byte 16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31
.balign 8
segv_count: .word 0
.balign 8
unmapped_addr: .quad 0x12345000
