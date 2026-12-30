// SPDX-License-Identifier: Apache-2.0
// Exercises message queues (mq_open/unlink/timedsend/timedreceive/notify/getsetattr,
// time64 aliases), fanotify_init/mark, userfaultfd, bpf and perf_event_open core.
// Self-skips on QEMU when not root or when the core syscall is unavailable.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
.macro SYSCALL nr
    mov x8, #\nr
    svc #0
.endm
.macro ZR
    mov x1, #0
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
.endm

_start:
    mov x8, #174
    svc #0
    cbnz x0, skip

    // Create a file for fanotify_mark path validation.
    ADDR x9, at_fdcwd_val
    ldr x21, [x9]
    mov x0, x21
    ADDR x1, fpath
    mov x2, #33188
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 33
    cbnz x0, fail

    // mq_open with attributes and O_CREAT|O_EXCL.
    ADDR x1, mqname
    mov x2, #66          // O_RDWR(2)|O_CREAT(64)
    mov x3, #420
    ADDR x4, mqattr
    mov x0, x1
    mov x1, x2
    mov x2, #420
    mov x3, x4
    mov x4, #0
    mov x5, #0
    SYSCALL 180
    cmn x0, #38
    b.eq skip
    cmp x0, #0
    b.le fail
    mov x19, x0
    // mq_open existing name without O_CREAT returns another fd.
    ADDR x0, mqname
    mov x1, #2
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 180
    cmp x0, #0
    b.le fail
    mov x20, x0
    // mq_open missing without O_CREAT => ENOENT; duplicate with EXCL => EEXIST; bad flags.
    ADDR x0, missing_name
    mov x1, #2
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 180
    cmn x0, #2
    b.ne fail
    ADDR x0, mqname
    mov x1, #194
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 180
    cmn x0, #17
    b.ne fail
    ADDR x0, mqname
    mov x1, #0x100000
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 180
    cmn x0, #22
    b.ne fail

    // mq_timedsend, mq_timedreceive, prio and payload.
    mov x0, x19
    ADDR x1, msg_data
    mov x2, #5
    mov x3, #3
    mov x4, #0
    mov x5, #0
    SYSCALL 182
    cbnz x0, fail
    mov x0, x19
    ADDR x1, recv_buf
    mov x2, #16
    ADDR x3, prio_out
    mov x4, #0
    mov x5, #0
    SYSCALL 183
    cmp x0, #5
    b.ne fail
    ADDR x9, recv_buf
    ldrb w1, [x9]
    cmp w1, #104
    b.ne fail
    ldrb w1, [x9, #4]
    cmp w1, #111
    b.ne fail
    ADDR x9, prio_out
    ldr x1, [x9]
    cmp x1, #3
    b.ne fail
    // receive on empty => EAGAIN; too small buffer => EMSGSIZE and message kept.
    mov x0, x19
    ADDR x1, recv_buf
    mov x2, #16
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 183
    cmn x0, #11
    b.ne fail
    mov x0, x19
    ADDR x1, msg_data
    mov x2, #5
    mov x3, #2
    mov x4, #0
    mov x5, #0
    SYSCALL 182
    cbnz x0, fail
    mov x0, x19
    ADDR x1, recv_buf
    mov x2, #3
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 183
    cmn x0, #90
    b.ne fail
    mov x0, x19
    ADDR x1, recv_buf
    mov x2, #16
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 183
    cmp x0, #5
    b.ne fail
    // send validation errors.
    mov x0, x19
    mov x1, #0
    mov x2, #5
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 182
    cmn x0, #14
    b.ne fail
    mov x0, x19
    ADDR x1, msg_data
    mov x2, #9000
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 182
    cmn x0, #90
    b.ne fail
    mov x0, x19
    ADDR x1, msg_data
    mov x2, #5
    mov x3, #32768
    mov x4, #0
    mov x5, #0
    SYSCALL 182
    cmn x0, #22
    b.ne fail
    mov x0, #99
    ADDR x1, msg_data
    mov x2, #5
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 182
    cmn x0, #9
    b.ne fail
    mov x0, #0
    ADDR x1, msg_data
    mov x2, #5
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 182
    cmn x0, #22
    b.ne fail
    // queue full: maxmsg=2, send 3rd => EAGAIN.
    mov x0, x19
    ADDR x1, msg_data
    mov x2, #5
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 182
    cbnz x0, fail
    mov x0, x19
    ADDR x1, msg_data
    mov x2, #5
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 182
    cbnz x0, fail
    mov x0, x19
    ADDR x1, msg_data
    mov x2, #5
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 182
    cmn x0, #11
    b.ne fail
    // mq_notify and mq_getsetattr.
    mov x0, x19
    mov x1, #0
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 184
    cbnz x0, fail
    mov x0, x19
    ADDR x1, sevp_zero
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 184
    cbnz x0, fail
    mov x0, x19
    ADDR x1, sevp_bad
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 184
    cmn x0, #22
    b.ne fail
    mov x0, x19
    mov x1, #0
    ADDR x2, oldattr
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 185
    cbnz x0, fail
    ADDR x9, oldattr
    ldr x1, [x9, #8]
    cmp x1, #2
    b.ne fail
    ldr x1, [x9, #16]
    cmp x1, #512
    b.ne fail
    mov x0, x19
    ADDR x1, newattr
    ADDR x2, oldattr
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 185
    cbnz x0, fail
    ADDR x9, oldattr
    ldr x1, [x9, #8]
    cmp x1, #2
    b.ne fail
    ldr x1, [x9, #16]
    cmp x1, #512
    b.ne fail
    mov x0, x19
    mov x1, #0
    ADDR x2, oldattr
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 185
    cbnz x0, fail
    ADDR x9, oldattr
    ldr x1, [x9, #8]
    cmp x1, #4
    b.ne fail
    ldr x1, [x9, #16]
    cmp x1, #1024
    b.ne fail
    mov x0, x19
    ADDR x1, badattr
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 185
    cmn x0, #22
    b.ne fail
    // mq_timedreceive_time64 alias.
    mov x0, x19
    ADDR x1, recv_buf
    mov x2, #16
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 419
    cmp x0, #5
    b.ne fail
    // mq_unlink and errors.
    ADDR x0, mqname
    ZR
    SYSCALL 181
    cbnz x0, fail
    ADDR x0, mqname
    ZR
    SYSCALL 181
    cmn x0, #2
    b.ne fail
    mov x0, #0
    ZR
    SYSCALL 181
    cmn x0, #14
    b.ne fail
    ADDR x0, mqname
    mov x1, #2
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 180
    cmn x0, #2
    b.ne fail
    // existing fd remains usable after unlink.
    mov x0, x19
    ADDR x1, msg_data
    mov x2, #5
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 182
    cbnz x0, fail

    // fanotify_init / fanotify_mark.
    mov x0, #3
    mov x1, #0x80000
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 262
    cmp x0, #0
    b.le fail
    mov x22, x0
    mov x0, #0x100
    mov x1, #0
    ZR
    SYSCALL 262
    cmn x0, #22
    b.ne fail
    mov x0, #0
    mov x1, #0x40000
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 262
    cmn x0, #22
    b.ne fail
    mov x0, x22
    mov x1, #1          // FAN_MARK_ADD
    mov x2, #16
    mov x3, x21
    ADDR x4, fpath
    mov x5, #0
    SYSCALL 263
    cbnz x0, fail
    mov x0, x22
    mov x1, #2          // FAN_MARK_REMOVE
    mov x2, #16
    mov x3, x21
    ADDR x4, fpath
    mov x5, #0
    SYSCALL 263
    cbnz x0, fail
    mov x0, x22
    mov x1, #0x80       // FAN_MARK_FLUSH
    mov x2, #0
    mov x3, x21
    ADDR x4, fpath
    mov x5, #0
    SYSCALL 263
    cbnz x0, fail
    mov x0, x22
    mov x1, #1
    mov x2, #0
    mov x3, x21
    ADDR x4, fpath
    mov x5, #0
    SYSCALL 263
    cmn x0, #22
    b.ne fail
    mov x0, x22
    mov x1, #3
    mov x2, #16
    mov x3, x21
    ADDR x4, fpath
    mov x5, #0
    SYSCALL 263
    cmn x0, #22
    b.ne fail
    mov x0, x22
    mov x1, #0x200
    mov x2, #16
    mov x3, x21
    ADDR x4, fpath
    mov x5, #0
    SYSCALL 263
    cmn x0, #22
    b.ne fail
    mov x0, x22
    mov x1, #1
    mov x2, #16
    mov x3, x21
    mov x4, #0
    mov x5, #0
    SYSCALL 263
    cmn x0, #14
    b.ne fail
    mov x0, x22
    mov x1, #1
    mov x2, #16
    mov x3, x21
    ADDR x4, missing_name
    mov x5, #0
    SYSCALL 263
    cmn x0, #2
    b.ne fail
    mov x0, #0          // stdin is not fanotify
    mov x1, #1
    mov x2, #16
    mov x3, x21
    ADDR x4, fpath
    mov x5, #0
    SYSCALL 263
    cmn x0, #22
    b.ne fail
    mov x0, #99
    mov x1, #1
    mov x2, #16
    mov x3, x21
    ADDR x4, fpath
    mov x5, #0
    SYSCALL 263
    cmn x0, #9
    b.ne fail

    // userfaultfd flags / fd allocation.
    mov x0, #0
    ZR
    SYSCALL 282
    cmp x0, #0
    b.le fail
    ADDR x9, uffd_flags_val
    ldr x0, [x9]
    ZR
    SYSCALL 282
    cmp x0, #0
    b.le fail
    mov x0, #1
    ZR
    SYSCALL 282
    cmp x0, #0
    b.le fail
    mov x0, #2
    ZR
    SYSCALL 282
    cmn x0, #22
    b.ne fail

    // bpf map lifecycle and errors.
    mov x0, #0
    ADDR x1, bpf_create
    mov x2, #32
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 280
    cmp x0, #0
    b.le fail
    mov x23, x0
    ADDR x9, bpf_update
    str w23, [x9]
    ADDR x9, bpf_lookup
    str w23, [x9]
    ADDR x9, bpf_next
    str w23, [x9]
    ADDR x9, bpf_delete
    str w23, [x9]
    ADDR x9, bpf_freeze
    str w23, [x9]
    ADDR x9, bpf_update_noexist
    str w23, [x9]
    ADDR x9, bpf_update_missing
    str w23, [x9]
    mov x0, #2
    ADDR x1, bpf_update
    mov x2, #32
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 280
    cbnz x0, fail
    mov x0, #1
    ADDR x1, bpf_lookup
    mov x2, #32
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 280
    cbnz x0, fail
    ADDR x9, bpf_val_out
    ldr x1, [x9]
    cmp x1, #77
    b.ne fail
    // update with NOEXIST on existing key -> EEXIST.
    mov x0, #2
    ADDR x1, bpf_update_noexist
    mov x2, #32
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 280
    cmn x0, #17
    b.ne fail
    // update with EXIST on missing key -> ENOENT.
    mov x0, #2
    ADDR x1, bpf_update_missing
    mov x2, #32
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 280
    cmn x0, #2
    b.ne fail
    // get next key from NULL => first key (11).
    mov x0, #4
    ADDR x1, bpf_next
    mov x2, #32
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 280
    cbnz x0, fail
    ADDR x9, bpf_next_out
    ldr x1, [x9]
    cmp x1, #11
    b.ne fail
    // freeze then update/delete -> EPERM; then delete on a fresh map?
    mov x0, #22
    ADDR x1, bpf_freeze
    mov x2, #32
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 280
    cbnz x0, fail
    mov x0, #2
    ADDR x1, bpf_update
    mov x2, #32
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 280
    cmn x0, #1
    b.ne fail
    mov x0, #3
    ADDR x1, bpf_delete
    mov x2, #32
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 280
    cmn x0, #1
    b.ne fail
    // bpf errors: bad cmd/attr/size, bad fd, map create validation, prog load.
    mov x0, #99
    ADDR x1, bpf_create
    mov x2, #32
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 280
    cmn x0, #22
    b.ne fail
    mov x0, #0
    mov x1, #0
    mov x2, #32
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 280
    cmn x0, #14
    b.ne fail
    mov x0, #0
    ADDR x1, bpf_create
    mov x2, #16
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 280
    cmn x0, #22
    b.ne fail
    // lookup on closed fd: use bad map attr with fd99 -> EBADF.
    mov x0, #1
    ADDR x1, bpf_badfd
    mov x2, #32
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 280
    cmn x0, #9
    b.ne fail
    mov x0, #5
    ADDR x1, bpf_prog
    mov x2, #72
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 280
    cmp x0, #0
    b.le fail
    mov x0, #5
    ADDR x1, bpf_prog_bad
    mov x2, #72
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 280
    cmn x0, #22
    b.ne fail
    mov x0, #5
    ADDR x1, bpf_prog
    mov x2, #16
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 280
    cmn x0, #22
    b.ne fail

    // perf_event_open validation and fd allocation.
    ADDR x0, perf_attr
    mov x1, #0
    mov x2, #0
    ADDR x9, minus_one_val
    ldr x3, [x9]
    mov x4, #0
    mov x5, #0
    SYSCALL 241
    cmp x0, #0
    b.le fail
    mov x0, #0
    mov x1, #0
    mov x2, #0
    ldr x3, [x9]
    mov x4, #0
    mov x5, #0
    SYSCALL 241
    cmn x0, #14
    b.ne fail
    ADDR x0, perf_badsize
    mov x1, #0
    mov x2, #0
    ldr x3, [x9]
    mov x4, #0
    mov x5, #0
    SYSCALL 241
    cmn x0, #22
    b.ne fail
    ADDR x0, perf_badtype
    mov x1, #0
    mov x2, #0
    ldr x3, [x9]
    mov x4, #0
    mov x5, #0
    SYSCALL 241
    cmn x0, #22
    b.ne fail
    ADDR x0, perf_attr
    mov x1, #0
    mov x2, #0
    mov x3, #99
    mov x4, #0
    mov x5, #0
    SYSCALL 241
    cmn x0, #9
    b.ne fail
    ADDR x0, perf_attr
    mov x1, #0
    mov x2, #0
    ldr x3, [x9]
    mov x4, #0x100
    mov x5, #0
    SYSCALL 241
    cmn x0, #22
    b.ne fail
    ADDR x0, perf_attr
    mov x1, #0
    mov x2, #2000
    ldr x3, [x9]
    mov x4, #0
    mov x5, #0
    SYSCALL 241
    cmn x0, #22
    b.ne fail

    mov x0, #0
    SYSCALL 94
skip:
    mov x0, #0
    SYSCALL 94
fail:
    mov x0, #1
    SYSCALL 94

.section .data
.balign 8
at_fdcwd_val: .quad 0xFFFFFFFFFFFFFF9C
minus_one_val: .quad 0xFFFFFFFFFFFFFFFF
uffd_flags_val: .quad 0x80800
mqname: .asciz "/mqtest"
missing_name: .asciz "/mqmissing"
fpath: .asciz "s3file"
msg_data: .ascii "hello"
.balign 8
recv_buf: .space 32
prio_out: .space 8
mqattr: .quad 0, 2, 512, 0
newattr: .quad 0, 4, 1024, 0
oldattr: .space 32
badattr: .quad 0, 0, 512, 0
sevp_zero: .word 0, 0
sevp_bad: .word 2, 0
bpf_create: .word 1, 8, 8, 8, 0, 0, 0, 0
.balign 8
bpf_update: .word 0, 0
            .quad bpf_key
            .quad bpf_val
            .quad 0
bpf_lookup: .word 0, 0
            .quad bpf_key
            .quad bpf_val_out
            .quad 0
bpf_next: .word 0, 0
          .quad 0
          .quad bpf_next_out
          .quad 0
bpf_delete: .word 0, 0
            .quad bpf_key
            .quad 0
            .quad 0
bpf_freeze: .word 0, 0
            .quad 0
            .quad 0
.balign 8
bpf_update_noexist: .word 0, 0
            .quad bpf_key
            .quad bpf_val_alt
            .quad 1
bpf_update_missing: .word 0, 0
            .quad bpf_key_missing
            .quad bpf_val
            .quad 2
bpf_badfd: .word 99, 0
            .quad bpf_key
            .quad bpf_val_out
            .quad 0
bpf_prog: .word 1, 2
          .quad bpf_insn
          .quad 0
          .word 0, 0
          .quad 0
          .space 32
bpf_prog_bad: .word 0, 2
          .quad bpf_insn
          .quad 0
          .word 0, 0
          .quad 0
          .space 32
perf_attr: .word 1, 64
           .quad 123
           .space 48
perf_badsize: .word 1, 32
           .quad 123
           .space 48
perf_badtype: .word 99, 64
           .quad 123
           .space 48
.balign 8
bpf_key: .quad 11
bpf_key_missing: .quad 99
bpf_val: .quad 77
bpf_val_alt: .quad 88
bpf_val_out: .quad 0
bpf_next_out: .quad 0
bpf_insn: .quad 1
