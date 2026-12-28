// SPDX-License-Identifier: Apache-2.0
// Exercises LSM user API core: lsm_list_modules(461), lsm_get_self_attr(459)
// and lsm_set_self_attr(460) contexts, size queries, validation and metadata
// transitions; self-skips on QEMU user mode ENOSYS.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
.macro LISTSELF ids, size, flags
    ADDR x0, \ids
    ADDR x1, \size
    mov x2, #\flags
    mov x8, #461
    svc #0
.endm
.macro GETSELF attr, ctx, size, flags
    mov x0, #\attr
    ADDR x1, \ctx
    ADDR x2, \size
    mov x3, #\flags
    mov x8, #459
    svc #0
.endm
.macro SETSELF attr, ctx, size, flags
    mov x0, #\attr
    ADDR x1, \ctx
    mov x2, #\size
    mov x3, #\flags
    mov x8, #460
    svc #0
.endm

_start:
    // ENOSYS self-skip on QEMU: list_modules(NULL, &sizelist, 0) -> EFAULT.
    mov x0, #0
    ADDR x1, sizelist
    mov x2, #0
    mov x8, #461
    svc #0
    cmn x0, #38
    b.eq skip
    cmn x0, #14
    b.ne fail

    // lsm_list_modules success, size query and errors.
    LISTSELF ids, sizelist, 0
    cbnz x0, fail
    ADDR x9, ids
    ldr x1, [x9]
    cmp x1, #100
    b.ne fail
    ldr x1, [x9, #8]
    cmp x1, #110
    b.ne fail
    ADDR x9, sizelist
    ldr x1, [x9]
    cmp x1, #16
    b.ne fail
    LISTSELF ids, sizesmall, 0
    cmn x0, #34
    b.ne fail
    ADDR x9, sizesmall
    ldr x1, [x9]
    cmp x1, #16
    b.ne fail
    LISTSELF ids, sizelist, 1
    cmn x0, #22
    b.ne fail
    mov x0, #0
    ADDR x1, sizelist
    mov x2, #0
    mov x8, #461
    svc #0
    cmn x0, #14
    b.ne fail
    ADDR x0, ids
    mov x1, #0
    mov x2, #0
    mov x8, #461
    svc #0
    cmn x0, #14
    b.ne fail

    // lsm_get_self_attr current contexts: total 96, capability + landlock.
    GETSELF 100, ctxout, sizeget, 0
    cbnz x0, fail
    ADDR x9, sizeget
    ldr x1, [x9]
    cmp x1, #96
    b.ne fail
    ADDR x9, ctxout
    ldr x1, [x9]
    cmp x1, #100
    b.ne fail
    ldr x1, [x9, #8]
    cbnz x1, fail
    ldr x1, [x9, #16]
    cmp x1, #48
    b.ne fail
    ldr x1, [x9, #24]
    cmp x1, #11
    b.ne fail
    ldrb w1, [x9, #32]
    cmp w1, #'c'
    b.ne fail
    ldrb w1, [x9, #41]
    cmp w1, #'y'
    b.ne fail
    ldrb w1, [x9, #42]
    cbnz w1, fail
    ldrb w1, [x9, #43]
    cbnz w1, fail
    ldr x1, [x9, #48]
    cmp x1, #110
    b.ne fail
    ldr x1, [x9, #64]
    cmp x1, #48
    b.ne fail
    ldr x1, [x9, #72]
    cmp x1, #9
    b.ne fail
    ldrb w1, [x9, #80]
    cmp w1, #'l'
    b.ne fail
    ldrb w1, [x9, #88]
    cbnz w1, fail

    // Single-context flag: total 48 and only capability context.
    GETSELF 100, ctxout, sizesingle, 1
    cbnz x0, fail
    ADDR x9, sizesingle
    ldr x1, [x9]
    cmp x1, #48
    b.ne fail
    ADDR x9, ctxout
    ldr x1, [x9]
    cmp x1, #100
    b.ne fail

    // Size query with NULL ctx -> ERANGE and required size written.
    mov x0, #100
    mov x1, #0
    ADDR x2, sizequery
    mov x3, #0
    mov x8, #459
    svc #0
    cmn x0, #34
    b.ne fail
    ADDR x9, sizequery
    ldr x1, [x9]
    cmp x1, #96
    b.ne fail

    // get_self_attr validation and unsupported-attr empty contexts.
    mov x0, #100
    mov x1, #0
    ADDR x2, sizeget
    mov x3, #0
    mov x8, #459
    svc #0
    cmn x0, #14
    b.ne fail
    mov x0, #100
    ADDR x1, ctxout
    mov x2, #0
    mov x3, #0
    mov x8, #459
    svc #0
    cmn x0, #14
    b.ne fail
    GETSELF 99, ctxout, sizeget, 0
    cmn x0, #22
    b.ne fail
    GETSELF 100, ctxout, sizeget, 2
    cmn x0, #22
    b.ne fail
    GETSELF 101, ctxout, sizeexec, 0
    cbnz x0, fail
    ADDR x9, sizeexec
    ldr x1, [x9]
    cbnz x1, fail

    // lsm_set_self_attr success for capability and landlock contexts.
    SETSELF 100, ctx_cap, 48, 0
    cbnz x0, fail
    SETSELF 101, ctx_landlock, 48, 0
    cbnz x0, fail

    // set_self_attr validation errors.
    SETSELF 100, ctx_cap, 48, 1
    cmn x0, #22
    b.ne fail
    SETSELF 99, ctx_cap, 48, 0
    cmn x0, #22
    b.ne fail
    mov x0, #100
    mov x1, #0
    mov x2, #48
    mov x3, #0
    mov x8, #460
    svc #0
    cmn x0, #14
    b.ne fail
    SETSELF 100, ctx_cap, 31, 0
    cmn x0, #22
    b.ne fail
    SETSELF 100, ctx_badflags, 48, 0
    cmn x0, #22
    b.ne fail
    SETSELF 100, ctx_badid, 48, 0
    cmn x0, #22
    b.ne fail
    SETSELF 100, ctx_smalllen, 48, 0
    cmn x0, #22
    b.ne fail
    SETSELF 100, ctx_lenbig, 48, 0
    cmn x0, #22
    b.ne fail
    SETSELF 100, ctx_badctxlen, 48, 0
    cmn x0, #22
    b.ne fail
    SETSELF 100, ctx_huge, 5000, 0
    cmn x0, #22
    b.ne fail

    mov x0, #0
    mov x8, #94
    svc #0
skip:
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #1
    mov x8, #94
    svc #0

.section .data
.balign 8
sizelist: .quad 16
sizesmall: .quad 0
sizeget: .quad 96
sizesingle: .quad 48
sizequery: .quad 0
sizeexec: .quad 0
.balign 8
ids: .space 16
ctxout: .space 128
.balign 8
ctx_cap:
    .quad 100, 0, 48, 11
    .asciz "capability"
    .balign 8
ctx_landlock:
    .quad 110, 0, 48, 9
    .asciz "landlock"
    .balign 8
ctx_badflags:
    .quad 100, 1, 48, 11
    .space 16
ctx_badid:
    .quad 99, 0, 48, 11
    .space 16
ctx_smalllen:
    .quad 100, 0, 31, 1
    .space 16
ctx_lenbig:
    .quad 100, 0, 64, 11
    .space 16
ctx_badctxlen:
    .quad 100, 0, 48, 17
    .space 16
ctx_huge:
    .quad 100, 0, 4128, 4097
    .space 16
