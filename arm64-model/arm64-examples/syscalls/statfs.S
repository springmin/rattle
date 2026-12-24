// SPDX-License-Identifier: Apache-2.0
// Exercises statfs(43) and fstatfs(44): 120-byte AArch64 struct statfs layout,
// path/fd validation, EFAULT/ENOENT/EBADF and canary protection.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
_start:
    ADDR x19, buf
    ADDR x20, path_root
    ADDR x21, path_missing
    ADDR x22, path_empty

    // statfs("/", buf) succeeds.
    mov x0, x20
    mov x1, x19
    mov x8, #43
    svc #0
    cbnz x0, fail
    ldr x2, [x19, #8]
    cbz x2, fail
    ldr x2, [x19, #16]
    cbz x2, fail
    ldr x2, [x19, #64]
    cbz x2, fail
    ldr x2, [x19, #72]
    cbz x2, fail

    // Canaries before and after the 120-byte buffer stay intact.
    ldrb w2, [x19, #-1]
    cmp w2, #0x5A
    b.ne fail
    ldrb w2, [x19, #120]
    cmp w2, #0xA5
    b.ne fail
    ldrb w2, [x19, #135]
    cmp w2, #0xA5
    b.ne fail

    // EFAULT on null path or null buffer.
    mov x0, #0
    mov x1, x19
    mov x8, #43
    svc #0
    cmn x0, #14
    b.ne fail
    mov x0, x20
    mov x1, #0
    mov x8, #43
    svc #0
    cmn x0, #14
    b.ne fail

    // Missing and empty paths give ENOENT.
    mov x0, x21
    mov x1, x19
    mov x8, #43
    svc #0
    cmn x0, #2
    b.ne fail
    mov x0, x22
    mov x1, x19
    mov x8, #43
    svc #0
    cmn x0, #2
    b.ne fail

    // fstatfs(1, buf) succeeds; invalid fd -> EBADF; null buf -> EFAULT.
    mov x0, #1
    mov x1, x19
    mov x8, #44
    svc #0
    cbnz x0, fail
    ldr x2, [x19, #8]
    cbz x2, fail
    ldrb w2, [x19, #-1]
    cmp w2, #0x5A
    b.ne fail
    ldrb w2, [x19, #120]
    cmp w2, #0xA5
    b.ne fail

    mov x0, #1
    mov x1, #0
    mov x8, #44
    svc #0
    cmn x0, #14
    b.ne fail
    movz x0, #1, lsl #16
    mov x1, x19
    mov x8, #44
    svc #0
    cmn x0, #9
    b.ne fail
    movz x0, #1, lsl #16
    mov x1, #0
    mov x8, #44
    svc #0
    cmn x0, #9
    b.ne fail

    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #79
    mov x8, #94
    svc #0
.data
.balign 16
pre_canary:
    .byte 0x5A,0x5A,0x5A,0x5A,0x5A,0x5A,0x5A,0x5A,0x5A,0x5A,0x5A,0x5A,0x5A,0x5A,0x5A,0x5A
buf:
    .space 120
post_canary:
    .byte 0xA5,0xA5,0xA5,0xA5,0xA5,0xA5,0xA5,0xA5,0xA5,0xA5,0xA5,0xA5,0xA5,0xA5,0xA5,0xA5
path_root:
    .asciz "/"
path_missing:
    .asciz "/no-such-statfs-path-xyz"
path_empty:
    .asciz ""
