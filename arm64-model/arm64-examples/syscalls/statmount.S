// SPDX-License-Identifier: Apache-2.0
// Exercises statmount(457) and listmount(458) core subset: mnt_id_req
// validation, statmount fixed fields/mask-filtered strings/limits, listmount
// root enumeration/reverse/pagination and error paths; self-skips on QEMU
// user mode ENOSYS.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
.macro STATMOUNT req, buf, size, flags
    ADDR x0, \req
    ADDR x1, \buf
    mov x2, #\size
    mov x3, #\flags
    mov x8, #457
    svc #0
.endm
.macro LISTMOUNT req, ids, count, flags
    ADDR x0, \req
    ADDR x1, \ids
    mov x2, #\count
    mov x3, #\flags
    mov x8, #458
    svc #0
.endm

_start:
    // ENOSYS self-skip on QEMU: NULL req/buf -> EFAULT.
    mov x0, #0
    mov x1, #0
    mov x2, #0
    mov x3, #0
    mov x8, #457
    svc #0
    cmn x0, #38
    b.eq skip
    cmn x0, #14
    b.ne fail

    // Create a tmpfs mount and attach it at root: fds 3,4; then open_tree fd5.
    ADDR x0, fs_name
    mov x1, #0
    mov x8, #430
    svc #0
    cmp x0, #3
    b.ne fail
    mov x0, #3
    mov x1, #6
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x8, #431
    svc #0
    cbnz x0, fail
    mov x0, #3
    mov x1, #0
    mov x2, #4
    mov x8, #432
    svc #0
    cmp x0, #4
    b.ne fail
    mov x0, #4
    ADDR x1, path_empty
    mov x2, #-100
    ADDR x3, path_root
    mov x4, #4
    mov x8, #429
    svc #0
    cbnz x0, fail

    // statmount full mask: total 522 bytes, fields and strings.
    STATMOUNT req_all, statbuf, 1024, 0
    cbnz x0, fail
    ADDR x9, statbuf
    ldr w1, [x9]
    cmp w1, #522
    b.ne fail
    ldr x1, [x9, #8]
    cmp x1, #63
    b.ne fail
    ldr w1, [x9, #16]
    cbnz w1, fail
    ldr w1, [x9, #20]
    cmp w1, #1
    b.ne fail
    ldr x1, [x9, #24]
    movz w2, #0x1994
    movk w2, #0x0102, lsl #16
    cmp w1, w2
    b.ne fail
    ldr w1, [x9, #36]
    cbnz w1, fail
    ldr x1, [x9, #40]
    cmp x1, #1
    b.ne fail
    ldr x1, [x9, #48]
    cbnz x1, fail
    ldr w1, [x9, #56]
    cmp w1, #1
    b.ne fail
    ldr w1, [x9, #60]
    cbnz w1, fail
    ldr x1, [x9, #64]
    cmp x1, #4
    b.ne fail
    ldr x1, [x9, #96]
    cbnz x1, fail
    ldr w1, [x9, #104]
    cmp w1, #6
    b.ne fail
    ldr w1, [x9, #108]
    cmp w1, #8
    b.ne fail
    ldrb w1, [x9, #512]
    cmp w1, #'t'
    b.ne fail
    ldrb w1, [x9, #516]
    cmp w1, #'s'
    b.ne fail
    ldrb w1, [x9, #517]
    cbnz w1, fail
    ldrb w1, [x9, #518]
    cmp w1, #'/'
    b.ne fail
    ldrb w1, [x9, #519]
    cbnz w1, fail
    ldrb w1, [x9, #520]
    cmp w1, #'.'
    b.ne fail
    ldrb w1, [x9, #521]
    cbnz w1, fail

    // Basic-only mask: total 512, no strings.
    STATMOUNT req_basic, statbuf, 1024, 0
    cbnz x0, fail
    ADDR x9, statbuf
    ldr w1, [x9]
    cmp w1, #512
    b.ne fail
    ldr x1, [x9, #8]
    cmp x1, #2
    b.ne fail
    ldr x1, [x9, #40]
    cmp x1, #1
    b.ne fail
    ldr x1, [x9, #64]
    cmp x1, #4
    b.ne fail

    // Root-only mask: total 514, string at offset 0.
    STATMOUNT req_root_only, statbuf, 1024, 0
    cbnz x0, fail
    ADDR x9, statbuf
    ldr w1, [x9]
    cmp w1, #514
    b.ne fail
    ldr x1, [x9, #8]
    cmp x1, #8
    b.ne fail
    ldr w1, [x9, #104]
    cbnz w1, fail
    ldrb w1, [x9, #512]
    cmp w1, #'/'
    b.ne fail
    ldrb w1, [x9, #513]
    cbnz w1, fail

    // LSMT_ROOT maps to mount 1.
    STATMOUNT req_lsmt, statbuf, 1024, 0
    cbnz x0, fail
    ADDR x9, statbuf
    ldr x1, [x9, #40]
    cmp x1, #1
    b.ne fail

    // statmount validation errors.
    STATMOUNT req_bad_spare, statbuf, 1024, 0
    cmn x0, #22
    b.ne fail
    STATMOUNT req_small, statbuf, 1024, 0
    cmn x0, #22
    b.ne fail
    STATMOUNT req_bad_mask, statbuf, 1024, 0
    cmn x0, #22
    b.ne fail
    STATMOUNT req_missing, statbuf, 1024, 0
    cmn x0, #2
    b.ne fail
    STATMOUNT req_all, statbuf, 521, 0
    cmn x0, #75
    b.ne fail
    STATMOUNT req_all, statbuf, 1024, 1
    cmn x0, #22
    b.ne fail
    mov x0, #0
    ADDR x1, statbuf
    mov x2, #1024
    mov x3, #0
    mov x8, #457
    svc #0
    cmn x0, #14
    b.ne fail
    ADDR x0, req_all
    mov x1, #0
    mov x2, #1024
    mov x3, #0
    mov x8, #457
    svc #0
    cmn x0, #14
    b.ne fail

    // listmount with one mount -> count 1, id 1.
    LISTMOUNT req_list_root, listbuf, 4, 0
    cmp x0, #1
    b.ne fail
    ADDR x9, listbuf
    ldr x1, [x9]
    cmp x1, #1
    b.ne fail

    // Add second mount with open_tree("/") -> fd 5, then list both.
    mov x0, #-100
    ADDR x1, path_root
    mov x2, #0
    mov x8, #428
    svc #0
    cmp x0, #5
    b.ne fail
    LISTMOUNT req_list_root, listbuf, 4, 0
    cmp x0, #2
    b.ne fail
    ADDR x9, listbuf
    ldr x1, [x9]
    cmp x1, #1
    b.ne fail
    ldr x1, [x9, #8]
    cmp x1, #2
    b.ne fail

    // Reverse ordering, count limit and last-id pagination.
    LISTMOUNT req_list_root, listbuf, 4, 1
    cmp x0, #2
    b.ne fail
    ADDR x9, listbuf
    ldr x1, [x9]
    cmp x1, #2
    b.ne fail
    ldr x1, [x9, #8]
    cmp x1, #1
    b.ne fail
    LISTMOUNT req_list_root, listbuf, 1, 0
    cmp x0, #1
    b.ne fail
    ADDR x9, listbuf
    ldr x1, [x9]
    cmp x1, #1
    b.ne fail
    LISTMOUNT req_list_after1, listbuf, 4, 0
    cmp x0, #1
    b.ne fail
    ADDR x9, listbuf
    ldr x1, [x9]
    cmp x1, #2
    b.ne fail
    LISTMOUNT req_list_parent1, listbuf, 4, 0
    cbnz x0, fail

    // listmount validation errors.
    LISTMOUNT req_list_missing, listbuf, 4, 0
    cmn x0, #2
    b.ne fail
    LISTMOUNT req_list_bad_spare, listbuf, 4, 0
    cmn x0, #22
    b.ne fail
    LISTMOUNT req_list_small, listbuf, 4, 0
    cmn x0, #22
    b.ne fail
    LISTMOUNT req_list_root, listbuf, 4, 2
    cmn x0, #22
    b.ne fail
    mov x0, #0
    ADDR x1, listbuf
    mov x2, #4
    mov x3, #0
    mov x8, #458
    svc #0
    cmn x0, #14
    b.ne fail
    ADDR x0, req_list_root
    mov x1, #0
    mov x2, #4
    mov x3, #0
    mov x8, #458
    svc #0
    cmn x0, #14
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
fs_name: .asciz "tmpfs"
path_empty: .asciz ""
path_root: .asciz "/"
.balign 8
req_all: .word 24, 0
    .quad 1, 63
req_basic: .word 24, 0
    .quad 1, 2
req_root_only: .word 24, 0
    .quad 1, 8
req_bad_spare: .word 24, 1
    .quad 1, 63
req_small: .word 23, 0
    .quad 1, 63
req_bad_mask: .word 24, 0
    .quad 1, 64
req_missing: .word 24, 0
    .quad 99, 63
req_lsmt: .word 24, 0
    .quad 0xffffffffffffffff, 63
req_list_root: .word 24, 0
    .quad 0xffffffffffffffff, 0
req_list_after1: .word 24, 0
    .quad 0xffffffffffffffff, 1
req_list_parent1: .word 24, 0
    .quad 1, 0
req_list_missing: .word 24, 0
    .quad 99, 0
req_list_bad_spare: .word 24, 1
    .quad 0xffffffffffffffff, 0
req_list_small: .word 23, 0
    .quad 0xffffffffffffffff, 0
.balign 8
statbuf: .space 1024
listbuf: .space 32
