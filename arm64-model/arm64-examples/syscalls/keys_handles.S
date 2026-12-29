// SPDX-License-Identifier: Apache-2.0
// Exercises key management and file handles: add_key(217), request_key(218),
// keyctl(219), name_to_handle_at(264), open_by_handle_at(265) and adjtimex(171).
// Self-skips on QEMU when not root or when key syscalls are unavailable.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
.macro ADDKEY type, desc, payload, len, ring
    ADDR x0, \type
    ADDR x1, \desc
    ADDR x2, \payload
    mov x3, #\len
    mov x4, #\ring
    mov x5, #0
    mov x8, #217
    svc #0
.endm
.macro REQUESTKEY type, desc, callout, ring
    ADDR x0, \type
    ADDR x1, \desc
    ADDR x2, \callout
    mov x3, #\ring
    mov x4, #0
    mov x5, #0
    mov x8, #218
    svc #0
.endm
.macro KEYCTL op, a1, a2, a3
    mov x0, #\op
    mov x1, #\a1
    mov x2, #\a2
    mov x3, #\a3
    mov x4, #0
    mov x5, #0
    mov x8, #219
    svc #0
.endm
.macro NAMETOHANDLE path, hbuf, mptr, flags
    mov x0, x21
    ADDR x1, \path
    ADDR x2, \hbuf
    ADDR x3, \mptr
    mov x4, #\flags
    mov x5, #0
    mov x8, #264
    svc #0
.endm

_start:
    mov x8, #174
    svc #0
    cbnz x0, skip
    ADDR x9, at_fdcwd_val
    ldr x21, [x9]

    // add_key creation; skip when key syscalls are absent.
    ADDKEY user_typ, my_desc, payload_abc, 3, 5
    cmn x0, #38
    b.eq skip
    cmp x0, #0
    b.le fail
    mov x19, x0

    // Duplicate add_key updates the payload and returns the same key serial.
    ADDKEY user_typ, my_desc, payload_xy, 2, 5
    cmp x0, x19
    b.ne fail

    // request_key finds the key and reports missing/error paths.
    REQUESTKEY user_typ, my_desc, null_buf, 5
    cmp x0, x19
    b.ne fail
    REQUESTKEY user_typ, missing_desc, null_buf, 5
    cmn x0, #126
    b.ne fail
    mov x0, #0
    ADDR x1, my_desc
    ADDR x2, payload_abc
    mov x3, #3
    mov x4, #5
    mov x5, #0
    mov x8, #218
    svc #0
    cmn x0, #14
    b.ne fail

    // Second key in keyring 6 for clear testing.
    ADDKEY user_typ, other_desc, payload_xy, 2, 6
    cmp x0, #0
    b.le fail
    mov x20, x0
    cmp x20, x19
    b.eq fail

    // keyctl UPDATE / READ length / READ data / short-buffer ERANGE.
    mov x0, #2
    mov x1, x19
    ADDR x2, payload_xy
    mov x3, #2
    mov x4, #0
    mov x5, #0
    mov x8, #219
    svc #0
    cbnz x0, fail
    // keyctl READ length uses key id in x1, so load the saved id.
    mov x0, #11
    mov x1, x19
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
    mov x8, #219
    svc #0
    cmp x0, #2
    b.ne fail
    mov x0, #11
    mov x1, x19
    ADDR x2, read_buf
    mov x3, #16
    mov x4, #0
    mov x5, #0
    mov x8, #219
    svc #0
    cmp x0, #2
    b.ne fail
    ADDR x9, read_buf
    ldrb w1, [x9]
    cmp w1, #120
    b.ne fail
    ldrb w1, [x9, #1]
    cmp w1, #121
    b.ne fail
    mov x0, #11
    mov x1, x19
    ADDR x2, read_buf
    mov x3, #1
    mov x4, #0
    mov x5, #0
    mov x8, #219
    svc #0
    cmn x0, #34
    b.ne fail

    // keyctl LINK / UNLINK validation and update.
    mov x0, #8
    mov x1, x19
    mov x2, #7
    mov x3, #0
    mov x4, #0
    mov x5, #0
    mov x8, #219
    svc #0
    cbnz x0, fail
    mov x0, #9
    mov x1, x19
    mov x2, #6
    mov x3, #0
    mov x4, #0
    mov x5, #0
    mov x8, #219
    svc #0
    cmn x0, #126
    b.ne fail
    mov x0, #9
    mov x1, x19
    mov x2, #7
    mov x3, #0
    mov x4, #0
    mov x5, #0
    mov x8, #219
    svc #0
    cbnz x0, fail

    // keyctl REVOKE / revoked errors and missing-key errors.
    mov x0, #3
    mov x1, x19
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
    mov x8, #219
    svc #0
    cbnz x0, fail
    mov x0, #11
    mov x1, x19
    ADDR x2, read_buf
    mov x3, #16
    mov x4, #0
    mov x5, #0
    mov x8, #219
    svc #0
    cmn x0, #128
    b.ne fail
    mov x0, #2
    mov x1, x19
    ADDR x2, payload_abc
    mov x3, #3
    mov x4, #0
    mov x5, #0
    mov x8, #219
    svc #0
    cmn x0, #128
    b.ne fail
    mov x0, #3
    mov x1, #99
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
    mov x8, #219
    svc #0
    cmn x0, #126
    b.ne fail

    // keyctl CLEAR ring 6 twice, and unknown operation.
    mov x0, #7
    mov x1, #6
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
    mov x8, #219
    svc #0
    cbnz x0, fail
    mov x0, #7
    mov x1, #6
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
    mov x8, #219
    svc #0
    cmn x0, #126
    b.ne fail
    mov x0, #99
    mov x1, #0
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
    mov x8, #219
    svc #0
    cmn x0, #95
    b.ne fail

    // add_key validation errors.
    mov x0, #0
    ADDR x1, my_desc
    ADDR x2, payload_abc
    mov x3, #3
    mov x4, #5
    mov x5, #0
    mov x8, #217
    svc #0
    cmn x0, #14
    b.ne fail
    ADDR x0, user_typ
    mov x1, #0
    ADDR x2, payload_abc
    mov x3, #3
    mov x4, #5
    mov x5, #0
    mov x8, #217
    svc #0
    cmn x0, #14
    b.ne fail
    ADDR x0, user_typ
    ADDR x1, my_desc
    ADDR x2, payload_abc
    mov x3, #40000
    mov x4, #5
    mov x5, #0
    mov x8, #217
    svc #0
    cmn x0, #22
    b.ne fail
    ADDR x0, user_typ
    ADDR x1, my_desc
    mov x2, #0
    mov x3, #3
    mov x4, #5
    mov x5, #0
    mov x8, #217
    svc #0
    cmn x0, #14
    b.ne fail

    // Create a file for handle tests.
    mov x0, x21
    ADDR x1, khfile
    mov x2, #33188
    mov x3, #0
    mov x8, #33
    svc #0
    cbnz x0, fail

    // name_to_handle_at overflow probe then success and repeat.
    NAMETOHANDLE khfile, handle_buf, mount_id, 0
    cmn x0, #75
    b.ne fail
    ADDR x9, handle_buf
    ldr w1, [x9]
    cmp w1, #8
    b.ne fail
    ADDR x9, mount_id
    ldr w1, [x9]
    cmp w1, #1
    b.ne fail
    NAMETOHANDLE khfile, handle_buf, mount_id, 0
    cbnz x0, fail
    ADDR x9, handle_buf
    ldr w1, [x9, #4]
    cmp w1, #1
    b.ne fail
    ldr x1, [x9, #8]
    cmp x1, #1
    b.ne fail
    NAMETOHANDLE khfile, handle_buf, mount_id, 0
    cbnz x0, fail
    ADDR x9, handle_buf
    ldr x1, [x9, #8]
    cmp x1, #1
    b.ne fail

    // name_to_handle_at validation errors.
    NAMETOHANDLE khfile, handle_buf, mount_id, 1
    cmn x0, #22
    b.ne fail
    NAMETOHANDLE absent_file, handle_buf, mount_id, 0
    cmn x0, #2
    b.ne fail
    mov x0, x21
    mov x1, #0
    ADDR x2, handle_buf
    ADDR x3, mount_id
    mov x4, #0
    mov x5, #0
    mov x8, #264
    svc #0
    cmn x0, #14
    b.ne fail
    NAMETOHANDLE khfile, handle_big, mount_id, 0
    cmn x0, #22
    b.ne fail

    // open_by_handle_at success, close, validation and stale handle.
    mov x0, x21
    ADDR x1, handle_buf
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
    mov x8, #265
    svc #0
    cmp x0, #3
    b.ne fail
    mov x22, x0
    mov x0, x22
    mov x8, #57
    svc #0
    cbnz x0, fail
    mov x0, #99
    ADDR x1, handle_buf
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
    mov x8, #265
    svc #0
    cmn x0, #9
    b.ne fail
    mov x0, x21
    mov x1, #0
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
    mov x8, #265
    svc #0
    cmn x0, #14
    b.ne fail
    ADDR x9, handle_buf
    mov x1, #99
    str x1, [x9, #8]
    mov x0, x21
    ADDR x1, handle_buf
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
    mov x8, #265
    svc #0
    cmn x0, #116
    b.ne fail

    // adjtimex alias query, set and errors.
    ADDR x0, timex_buf
    mov x1, #0
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
    mov x8, #171
    svc #0
    cbnz x0, fail
    ADDR x9, timex_buf
    ldr x1, [x9, #72]
    cbz x1, fail
    mov w1, #4113
    str w1, [x9]
    mov x1, #777
    str x1, [x9, #8]
    mov w1, #9
    str w1, [x9, #40]
    ADDR x0, timex_buf
    mov x1, #0
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
    mov x8, #171
    svc #0
    cbnz x0, fail
    ADDR x9, timex_buf
    ldr x1, [x9, #8]
    cmp x1, #777
    b.ne fail
    ldr w1, [x9, #40]
    cmp w1, #9
    b.ne fail
    mov x0, #0
    mov x1, #0
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
    mov x8, #171
    svc #0
    cmn x0, #14
    b.ne fail
    ADDR x9, timex_buf
    mov w1, #12288
    str w1, [x9]
    ADDR x0, timex_buf
    mov x1, #0
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
    mov x8, #171
    svc #0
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
at_fdcwd_val: .quad 0xFFFFFFFFFFFFFF9C
null_buf: .quad 0
user_typ: .asciz "user"
my_desc: .asciz "mykey"
other_desc: .asciz "other"
missing_desc: .asciz "missing"
payload_abc: .asciz "abc"
payload_xy: .asciz "xy"
khfile: .asciz "khfile"
absent_file: .asciz "khabsent"
.balign 8
read_buf: .space 16
mount_id: .space 16
handle_buf: .space 32
.balign 8
handle_big: .word 129
             .space 124
.balign 8
timex_buf: .space 208
