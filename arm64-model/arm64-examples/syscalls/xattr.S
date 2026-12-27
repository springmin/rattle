// SPDX-License-Identifier: Apache-2.0
// Exercises extended attributes: setxattr/lsetxattr/fsetxattr,
// getxattr/lgetxattr/fgetxattr, listxattr/llistxattr/flistxattr and
// removexattr/lremovexattr/fremovexattr with size queries and error paths.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm

_start:
    // Create "xattr.txt".
    mov x0, #-100
    ADDR x1, path_file
    mov x2, #0x242
    mov x3, #0644
    mov x8, #56
    svc #0
    cmp x0, #3
    b.ne fail
    mov x19, x0

    // setxattr(user.a="hello").
    ADDR x0, path_file
    ADDR x1, name_a
    ADDR x2, val_hello
    mov x3, #5
    mov x4, #0
    mov x8, #5
    svc #0
    cbnz x0, fail

    // getxattr size query, full read, ERANGE, NULL/EFAULT and missing ENODATA.
    ADDR x0, path_file
    ADDR x1, name_a
    mov x2, #0
    mov x3, #0
    mov x8, #8
    svc #0
    cmp x0, #5
    b.ne fail
    ADDR x0, path_file
    ADDR x1, name_a
    ADDR x2, buf
    mov x3, #5
    mov x8, #8
    svc #0
    cmp x0, #5
    b.ne fail
    ADDR x9, buf
    ldrb w1, [x9, #0]
    cmp w1, #'h'
    b.ne fail
    ldrb w1, [x9, #4]
    cmp w1, #'o'
    b.ne fail
    ADDR x0, path_file
    ADDR x1, name_a
    ADDR x2, buf
    mov x3, #3
    mov x8, #8
    svc #0
    cmn x0, #34
    b.ne fail
    ADDR x0, path_file
    ADDR x1, name_a
    mov x2, #0
    mov x3, #5
    mov x8, #8
    svc #0
    cmn x0, #14
    b.ne fail
    ADDR x0, path_file
    ADDR x1, name_missing
    mov x2, #0
    mov x3, #0
    mov x8, #8
    svc #0
    cmn x0, #61
    b.ne fail

    // Flags validation and NULL/missing-path errors.
    ADDR x0, path_file
    ADDR x1, name_a
    ADDR x2, val_hello
    mov x3, #5
    mov x4, #1
    mov x8, #5
    svc #0
    cmn x0, #17
    b.ne fail
    ADDR x0, path_file
    ADDR x1, name_missing
    ADDR x2, val_hello
    mov x3, #5
    mov x4, #2
    mov x8, #5
    svc #0
    cmn x0, #61
    b.ne fail
    ADDR x0, path_file
    ADDR x1, name_a
    ADDR x2, val_hello
    mov x3, #5
    mov x4, #4
    mov x8, #5
    svc #0
    cmn x0, #22
    b.ne fail
    ADDR x0, path_file
    ADDR x1, name_a
    mov x2, #0
    mov x3, #5
    mov x4, #0
    mov x8, #5
    svc #0
    cmn x0, #14
    b.ne fail
    ADDR x0, path_missing
    ADDR x1, name_a
    ADDR x2, val_hello
    mov x3, #5
    mov x4, #0
    mov x8, #5
    svc #0
    cmn x0, #2
    b.ne fail
    ADDR x0, path_file
    ADDR x1, name_empty
    ADDR x2, val_hello
    mov x3, #5
    mov x4, #0
    mov x8, #5
    svc #0
    cmn x0, #34
    b.ne fail

    // Second attribute and listxattr size/query/content.
    ADDR x0, path_file
    ADDR x1, name_b
    ADDR x2, val_xy
    mov x3, #2
    mov x4, #0
    mov x8, #5
    svc #0
    cbnz x0, fail
    ADDR x0, path_file
    mov x1, #0
    mov x2, #0
    mov x8, #11
    svc #0
    cmp x0, #14
    b.ne fail
    ADDR x0, path_file
    ADDR x1, listbuf
    mov x2, #14
    mov x8, #11
    svc #0
    cmp x0, #14
    b.ne fail
    ADDR x9, listbuf
    ldrb w1, [x9]
    cmp w1, #'u'
    b.ne fail
    ADDR x0, path_file
    ADDR x1, listbuf
    mov x2, #10
    mov x8, #11
    svc #0
    cmn x0, #34
    b.ne fail
    ADDR x0, path_file
    mov x1, #0
    mov x2, #14
    mov x8, #11
    svc #0
    cmn x0, #14
    b.ne fail

    // fgetxattr/fsetxattr/flistxattr/fremovexattr.
    mov x0, x19
    ADDR x1, name_a
    ADDR x2, buf
    mov x3, #5
    mov x8, #10
    svc #0
    cmp x0, #5
    b.ne fail
    mov x0, x19
    ADDR x1, name_f
    ADDR x2, val_abc
    mov x3, #3
    mov x4, #0
    mov x8, #7
    svc #0
    cbnz x0, fail
    mov x0, x19
    mov x1, #0
    mov x2, #0
    mov x8, #13
    svc #0
    cmp x0, #21
    b.ne fail
    mov x0, x19
    ADDR x1, name_f
    mov x8, #16
    svc #0
    cbnz x0, fail
    mov x0, x19
    ADDR x1, name_f
    ADDR x2, buf
    mov x3, #3
    mov x8, #10
    svc #0
    cmn x0, #61
    b.ne fail
    mov x0, #99
    ADDR x1, name_a
    ADDR x2, buf
    mov x3, #5
    mov x8, #10
    svc #0
    cmn x0, #9
    b.ne fail

    // Path removexattr and l* no-follow variants on the regular file.
    ADDR x0, path_file
    ADDR x1, name_a
    mov x8, #14
    svc #0
    cbnz x0, fail
    ADDR x0, path_file
    ADDR x1, name_a
    mov x8, #14
    svc #0
    cmn x0, #61
    b.ne fail
    ADDR x0, path_file
    ADDR x1, name_b
    ADDR x2, buf
    mov x3, #8
    mov x8, #9
    svc #0
    cmp x0, #2
    b.ne fail
    ADDR x0, path_file
    mov x1, #0
    mov x2, #0
    mov x8, #12
    svc #0
    cmp x0, #7
    b.ne fail
    ADDR x0, path_file
    ADDR x1, name_b
    mov x8, #15
    svc #0
    cbnz x0, fail

    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #66
    mov x8, #94
    svc #0

.section .data
.balign 8
path_file: .asciz "xattr.txt"
path_missing: .asciz "missing.txt"
name_a: .asciz "user.a"
name_b: .asciz "user.b"
name_missing: .asciz "user.missing"
name_f: .asciz "user.f"
name_empty: .asciz ""
val_hello: .ascii "hello"
val_xy: .ascii "xy"
val_abc: .ascii "abc"
.balign 8
buf: .space 16
listbuf: .space 32
