// SPDX-License-Identifier: Apache-2.0
// Exercises inotify_init1(26)/inotify_add_watch(27)/inotify_rm_watch(28):
// watch validation, directory create/modify/close/move/attrib/delete events,
// event record layout, IN_IGNORED on rm_watch, name-less file watch events,
// small-buffer EINVAL and nonblocking empty EAGAIN.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
.macro CHECK_EVENT_WD off
    ADDR x9, evbuf
    ldr w1, [x9, #\off]
    cmp w1, w19
    b.ne fail
.endm
.macro CHECK_EVENT_MASK off, lo, hi
    ADDR x9, evbuf
    ldr w1, [x9, #(\off + 4)]
    movz w2, #\lo
    movk w2, #\hi, lsl #16
    cmp w1, w2
    b.ne fail
.endm
.macro CHECK_EVENT_NAME1 off, c
    ADDR x9, evbuf
    ldr w1, [x9, #(\off + 12)]
    cmp w1, #16
    b.ne fail
    ldrb w1, [x9, #(\off + 16)]
    cmp w1, #\c
    b.ne fail
    ldrb w1, [x9, #(\off + 17)]
    cbnz w1, fail
.endm

_start:
    // inotify_init1 with NONBLOCK|CLOEXEC -> fd 3; bad flags -> EINVAL.
    movz x0, #0x0800
    movk x0, #0x0008, lsl #16
    mov x8, #26
    svc #0
    cmp x0, #3
    b.ne fail
    mov x20, x0
    mov x0, #1
    mov x8, #26
    svc #0
    cmn x0, #22
    b.ne fail

    // Prepare watch directory and an existing file.
    mov x0, #-100
    ADDR x1, path_wdir
    movz x2, #0x01ED
    mov x8, #34
    svc #0
    cbnz x0, fail
    mov x0, #-100
    ADDR x1, path_a
    mov x2, #0x42
    movz x3, #420
    mov x8, #56
    svc #0
    cmp x0, #4
    b.ne fail
    mov x21, x0
    mov x0, x21
    mov x8, #57
    svc #0
    cbnz x0, fail

    // add_watch validation errors.
    mov x0, #999
    ADDR x1, path_wdir
    mov x2, #0x100
    mov x8, #27
    svc #0
    cmn x0, #9
    b.ne fail
    mov x0, x20
    ADDR x1, path_missing
    mov x2, #0x100
    mov x8, #27
    svc #0
    cmn x0, #2
    b.ne fail
    mov x0, x20
    ADDR x1, path_empty
    mov x2, #0x100
    mov x8, #27
    svc #0
    cmn x0, #2
    b.ne fail
    mov x0, x20
    ADDR x1, path_wdir
    mov x2, #0x1000
    mov x8, #27
    svc #0
    cmn x0, #22
    b.ne fail
    mov x0, x20
    ADDR x1, path_a
    movz x2, #0x0100
    movk x2, #0x0100, lsl #16
    mov x8, #27
    svc #0
    cmn x0, #20
    b.ne fail
    mov x0, x20
    mov x1, #99
    mov x8, #28
    svc #0
    cmn x0, #22
    b.ne fail

    // Watch wdir for create/modify/close/attrib/move/delete.
    mov x0, x20
    ADDR x1, path_wdir
    movz x2, #0x03CE
    mov x8, #27
    svc #0
    cmp x0, #0
    b.le fail
    mov x19, x0
    // IN_MASK_CREATE on existing watch -> EEXIST; IN_MASK_ADD returns same wd.
    mov x0, x20
    ADDR x1, path_wdir
    movz x2, #0x03CE
    movk x2, #0x1000, lsl #16
    mov x8, #27
    svc #0
    cmn x0, #17
    b.ne fail
    mov x0, x20
    ADDR x1, path_wdir
    movz x2, #0x03CE
    movk x2, #0x2000, lsl #16
    mov x8, #27
    svc #0
    cmp x0, x19
    b.ne fail

    // Create/write/close wdir/f: CREATE, MODIFY, CLOSE_WRITE.
    mov x0, #-100
    ADDR x1, path_f
    mov x2, #0x42
    movz x3, #420
    mov x8, #56
    svc #0
    cmp x0, #4
    b.ne fail
    mov x21, x0
    mov x0, x21
    ADDR x1, data_hi
    mov x2, #2
    mov x8, #64
    svc #0
    cmp x0, #2
    b.ne fail
    mov x0, x21
    mov x8, #57
    svc #0
    cbnz x0, fail
    mov x0, x20
    ADDR x1, evbuf
    mov x2, #256
    mov x8, #63
    svc #0
    cmp x0, #96
    b.ne fail
    CHECK_EVENT_WD 0
    CHECK_EVENT_MASK 0, 0x0100, 0
    CHECK_EVENT_NAME1 0, 0x66
    CHECK_EVENT_WD 32
    CHECK_EVENT_MASK 32, 0x0002, 0
    CHECK_EVENT_NAME1 32, 0x66
    CHECK_EVENT_WD 64
    CHECK_EVENT_MASK 64, 0x0008, 0
    CHECK_EVENT_NAME1 64, 0x66

    // Rename f -> g: MOVED_FROM + MOVED_TO with equal nonzero cookie.
    mov x0, #-100
    ADDR x1, path_f
    mov x2, #-100
    ADDR x3, path_g
    mov x8, #38
    svc #0
    cbnz x0, fail
    mov x0, x20
    ADDR x1, evbuf
    mov x2, #256
    mov x8, #63
    svc #0
    cmp x0, #64
    b.ne fail
    CHECK_EVENT_WD 0
    CHECK_EVENT_MASK 0, 0x0040, 0
    CHECK_EVENT_NAME1 0, 0x66
    CHECK_EVENT_WD 32
    CHECK_EVENT_MASK 32, 0x0080, 0
    CHECK_EVENT_NAME1 32, 0x67
    ADDR x9, evbuf
    ldr w1, [x9, #8]
    cbnz w1, 1f
    b fail
1:  ldr w2, [x9, #40]
    cmp w1, w2
    b.ne fail

    // chmod emits ATTRIB.
    mov x0, #-100
    ADDR x1, path_g
    movz x2, #384
    mov x8, #53
    svc #0
    cbnz x0, fail
    mov x0, x20
    ADDR x1, evbuf
    mov x2, #256
    mov x8, #63
    svc #0
    cmp x0, #32
    b.ne fail
    CHECK_EVENT_WD 0
    CHECK_EVENT_MASK 0, 0x0004, 0
    CHECK_EVENT_NAME1 0, 0x67

    // unlink emits DELETE.
    mov x0, #-100
    ADDR x1, path_g
    mov x2, #0
    mov x8, #35
    svc #0
    cbnz x0, fail
    mov x0, x20
    ADDR x1, evbuf
    mov x2, #256
    mov x8, #63
    svc #0
    cmp x0, #32
    b.ne fail
    CHECK_EVENT_WD 0
    CHECK_EVENT_MASK 0, 0x0200, 0
    CHECK_EVENT_NAME1 0, 0x67

    // mkdir/rmdir emit CREATE|ISDIR / DELETE|ISDIR; small read is EINVAL.
    mov x0, #-100
    ADDR x1, path_sub
    movz x2, #0x01ED
    mov x8, #34
    svc #0
    cbnz x0, fail
    mov x0, x20
    ADDR x1, evbuf
    mov x2, #8
    mov x8, #63
    svc #0
    cmn x0, #22
    b.ne fail
    mov x0, x20
    ADDR x1, evbuf
    mov x2, #256
    mov x8, #63
    svc #0
    cmp x0, #32
    b.ne fail
    CHECK_EVENT_WD 0
    CHECK_EVENT_MASK 0, 0x0100, 0x4000
    ADDR x9, evbuf
    ldr w1, [x9, #12]
    cmp w1, #16
    b.ne fail
    ldrb w1, [x9, #16]
    cmp w1, #0x73
    b.ne fail
    ldrb w1, [x9, #17]
    cmp w1, #0x75
    b.ne fail
    ldrb w1, [x9, #18]
    cmp w1, #0x62
    b.ne fail
    ldrb w1, [x9, #19]
    cbnz w1, fail
    mov x0, #-100
    ADDR x1, path_sub
    mov x2, #0x200
    mov x8, #35
    svc #0
    cbnz x0, fail
    mov x0, x20
    ADDR x1, evbuf
    mov x2, #256
    mov x8, #63
    svc #0
    cmp x0, #32
    b.ne fail
    CHECK_EVENT_WD 0
    CHECK_EVENT_MASK 0, 0x0200, 0x4000
    ADDR x9, evbuf
    ldr w1, [x9, #12]
    cmp w1, #16
    b.ne fail
    ldrb w1, [x9, #16]
    cmp w1, #0x73
    b.ne fail
    ldrb w1, [x9, #17]
    cmp w1, #0x75
    b.ne fail
    ldrb w1, [x9, #18]
    cmp w1, #0x62
    b.ne fail
    ldrb w1, [x9, #19]
    cbnz w1, fail

    // Empty nonblocking read -> EAGAIN.
    mov x0, x20
    ADDR x1, evbuf
    mov x2, #64
    mov x8, #63
    svc #0
    cmn x0, #11
    b.ne fail

    // rm_watch queues IN_IGNORED with zero length.
    mov x0, x20
    mov x1, x19
    mov x8, #28
    svc #0
    cbnz x0, fail
    mov x0, x20
    ADDR x1, evbuf
    mov x2, #256
    mov x8, #63
    svc #0
    cmp x0, #16
    b.ne fail
    CHECK_EVENT_WD 0
    CHECK_EVENT_MASK 0, 0x8000, 0
    ADDR x9, evbuf
    ldr w1, [x9, #12]
    cbnz w1, fail

    // Direct file watch receives name-less MODIFY and ATTRIB events.
    mov x0, #-100
    ADDR x1, path_h
    mov x2, #0x42
    movz x3, #420
    mov x8, #56
    svc #0
    cmp x0, #4
    b.ne fail
    mov x21, x0
    mov x0, x20
    ADDR x1, path_h
    mov x2, #0x6
    mov x8, #27
    svc #0
    cmp x0, #0
    b.le fail
    mov x22, x0
    mov x0, x21
    ADDR x1, data_x
    mov x2, #1
    mov x8, #64
    svc #0
    cmp x0, #1
    b.ne fail
    mov x0, x20
    ADDR x1, evbuf
    mov x2, #256
    mov x8, #63
    svc #0
    cmp x0, #16
    b.ne fail
    ADDR x9, evbuf
    ldr w1, [x9]
    cmp w1, w22
    b.ne fail
    ldr w1, [x9, #4]
    cmp w1, #2
    b.ne fail
    ldr w1, [x9, #12]
    cbnz w1, fail
    mov x0, #-100
    ADDR x1, path_h
    movz x2, #416
    mov x8, #53
    svc #0
    cbnz x0, fail
    mov x0, x20
    ADDR x1, evbuf
    mov x2, #256
    mov x8, #63
    svc #0
    cmp x0, #16
    b.ne fail
    ADDR x9, evbuf
    ldr w1, [x9]
    cmp w1, w22
    b.ne fail
    ldr w1, [x9, #4]
    cmp w1, #4
    b.ne fail
    ldr w1, [x9, #12]
    cbnz w1, fail
    mov x0, x21
    mov x8, #57
    svc #0

    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #70
    mov x8, #94
    svc #0

.section .data
.balign 8
path_wdir: .asciz "wdir"
path_a: .asciz "wdir/a.txt"
path_f: .asciz "wdir/f"
path_g: .asciz "wdir/g"
path_sub: .asciz "wdir/sub"
path_h: .asciz "wdir/h"
path_missing: .asciz "wdir/nope"
path_empty: .asciz ""
data_hi: .ascii "hi"
data_x: .ascii "x"
.balign 16
evbuf: .space 256
