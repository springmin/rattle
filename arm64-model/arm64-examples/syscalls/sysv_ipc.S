// SPDX-License-Identifier: Apache-2.0
// Exercises SysV IPC core: msgget/msgctl/msgrcv/msgsnd (186-189),
// semget/semctl/semtimedop/semop (190-193, 420) and
// shmget/shmctl/shmat/shmdt (194-197).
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
.macro ZERO_REGS
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
.endm

_start:
    mov x8, #174
    svc #0
    cbnz x0, skip
    mov x8, #172
    svc #0
    mov x25, x0

    // msgget: private, keyed, repeat, EXCL, missing, invalid flags.
    mov x0, #0
    mov x1, #0
    ZERO_REGS
    SYSCALL 186
    cmn x0, #38
    b.eq skip
    cmp x0, #1
    b.ne fail
    mov x19, x0
    mov x0, #0x1111
    mov x1, #896
    ZERO_REGS
    SYSCALL 186
    cmp x0, #2
    b.ne fail
    mov x20, x0
    mov x0, #0x1111
    mov x1, #0
    ZERO_REGS
    SYSCALL 186
    cmp x0, x20
    b.ne fail
    mov x0, #0x1111
    mov x1, #1536
    ZERO_REGS
    SYSCALL 186
    cmn x0, #17
    b.ne fail
    mov x0, #0x2222
    mov x1, #0
    ZERO_REGS
    SYSCALL 186
    cmn x0, #2
    b.ne fail
    mov x0, #0
    mov x1, #0x100000
    ZERO_REGS
    SYSCALL 186
    cmn x0, #22
    b.ne fail

    // msgsnd, msgrcv and msgctl on queue x19.
    mov x0, x19
    ADDR x1, msg_in
    mov x2, #5
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 189
    cbnz x0, fail
    mov x0, x19
    ADDR x1, msg_in2
    mov x2, #6
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 189
    cbnz x0, fail
    mov x0, x19
    mov x1, #2
    ADDR x2, stat_buf
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 187
    cbnz x0, fail
    ADDR x9, stat_buf
    ldr x1, [x9]
    cbnz x1, fail
    ldr x1, [x9, #16]
    cmp x1, #16384
    b.ne fail
    ldr x1, [x9, #24]
    cmp x1, #2
    b.ne fail
    mov x0, x19
    mov x1, #1
    ADDR x2, mode511_buf
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 187
    cbnz x0, fail
    mov x0, x19
    mov x1, #2
    ADDR x2, stat_buf
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 187
    cbnz x0, fail
    ADDR x9, stat_buf
    ldr x1, [x9, #8]
    cmp x1, #511
    b.ne fail
    mov x0, x19
    mov x1, #2
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 187
    cmn x0, #14
    b.ne fail
    mov x0, x19
    mov x1, #1
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 187
    cmn x0, #14
    b.ne fail
    mov x0, x19
    mov x1, #99
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 187
    cmn x0, #22
    b.ne fail

    // msgsnd validation and queue capacity on queue x20.
    mov x0, #99
    ADDR x1, msg_in
    mov x2, #5
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 189
    cmn x0, #22
    b.ne fail
    mov x0, x19
    mov x1, #0
    mov x2, #5
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 189
    cmn x0, #14
    b.ne fail
    mov x0, x19
    ADDR x1, msg_in
    mov x2, #9000
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 189
    cmn x0, #22
    b.ne fail
    mov x0, x19
    ADDR x1, msg_in
    mov x2, #5
    mov x3, #1
    mov x4, #0
    mov x5, #0
    SYSCALL 189
    cmn x0, #22
    b.ne fail
    mov x0, x19
    ADDR x1, msg_type0
    mov x2, #5
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 189
    cmn x0, #22
    b.ne fail
    mov x0, x20
    ADDR x1, msg_big
    mov x2, #8192
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 189
    cbnz x0, fail
    mov x0, x20
    ADDR x1, msg_big
    mov x2, #8192
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 189
    cbnz x0, fail
    mov x0, x20
    ADDR x1, msg_big
    mov x2, #8192
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 189
    cmn x0, #11
    b.ne fail

    // msgrcv type match, missing, truncation/E2BIG, NOERROR and validation.
    mov x0, x19
    ADDR x1, msg_out
    mov x2, #16
    mov x3, #10
    mov x4, #0
    mov x5, #0
    SYSCALL 188
    cmp x0, #5
    b.ne fail
    ADDR x9, msg_out
    ldr x1, [x9]
    cmp x1, #10
    b.ne fail
    ldrb w1, [x9, #8]
    cmp w1, #104
    b.ne fail
    mov x0, x19
    ADDR x1, msg_out
    mov x2, #16
    mov x3, #10
    mov x4, #0
    mov x5, #0
    SYSCALL 188
    cmn x0, #11
    b.ne fail
    mov x0, x19
    ADDR x1, msg_out
    mov x2, #3
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 188
    cmn x0, #7
    b.ne fail
    mov x0, x19
    ADDR x1, msg_out
    mov x2, #3
    mov x3, #0
    mov x4, #4096
    mov x5, #0
    SYSCALL 188
    cmp x0, #3
    b.ne fail
    ADDR x9, msg_out
    ldr x1, [x9]
    cmp x1, #20
    b.ne fail
    ldrb w1, [x9, #8]
    cmp w1, #97
    b.ne fail
    ldrb w1, [x9, #10]
    cmp w1, #99
    b.ne fail
    mov x0, x19
    ADDR x1, msg_out
    mov x2, #16
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 188
    cmn x0, #11
    b.ne fail
    mov x0, x19
    mov x1, #0
    mov x2, #16
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 188
    cmn x0, #14
    b.ne fail
    mov x0, x19
    ADDR x1, msg_out
    mov x2, #16
    mov x3, #0
    mov x4, #1
    mov x5, #0
    SYSCALL 188
    cmn x0, #22
    b.ne fail
    mov x0, #99
    ADDR x1, msg_out
    mov x2, #16
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 188
    cmn x0, #22
    b.ne fail
    // msgctl RMID x19 and error afterward.
    mov x0, x19
    mov x1, #0
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 187
    cbnz x0, fail
    mov x0, x19
    mov x1, #2
    ADDR x2, stat_buf
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 187
    cmn x0, #22
    b.ne fail

    // semget: private, keyed, repeat, EXCL, missing, invalid sizes/flags.
    mov x0, #0
    mov x1, #2
    mov x2, #896
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 190
    cmp x0, #1
    b.ne fail
    mov x19, x0
    mov x0, #0x3333
    mov x1, #2
    mov x2, #896
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 190
    cmp x0, #2
    b.ne fail
    mov x20, x0
    mov x0, #0x3333
    mov x1, #2
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 190
    cmp x0, x20
    b.ne fail
    mov x0, #0x3333
    mov x1, #2
    mov x2, #1536
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 190
    cmn x0, #17
    b.ne fail
    mov x0, #0x3333
    mov x1, #3
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 190
    cmn x0, #22
    b.ne fail
    mov x0, #0x4444
    mov x1, #2
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 190
    cmn x0, #2
    b.ne fail
    mov x0, #0
    mov x1, #0
    mov x2, #896
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 190
    cmn x0, #22
    b.ne fail
    mov x0, #0
    mov x1, #257
    mov x2, #896
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 190
    cmn x0, #22
    b.ne fail
    mov x0, #0
    mov x1, #2
    mov x2, #0x100000
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 190
    cmn x0, #22
    b.ne fail

    // semctl SETVAL/GETVAL/STAT/SET/SETALL/GETALL and errors.
    mov x0, x19
    mov x1, #0
    mov x2, #16
    mov x3, #5
    mov x4, #0
    mov x5, #0
    SYSCALL 191
    cbnz x0, fail
    mov x0, x19
    mov x1, #0
    mov x2, #12
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 191
    cmp x0, #5
    b.ne fail
    mov x0, x19
    mov x1, #1
    mov x2, #12
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 191
    cbnz x0, fail
    mov x0, x19
    mov x1, #9
    mov x2, #12
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 191
    cmn x0, #22
    b.ne fail
    mov x0, x19
    mov x1, #9
    mov x2, #16
    mov x3, #1
    mov x4, #0
    mov x5, #0
    SYSCALL 191
    cmn x0, #22
    b.ne fail
    mov x0, x19
    mov x1, #0
    mov x2, #16
    mov x3, #32768
    mov x4, #0
    mov x5, #0
    SYSCALL 191
    cmn x0, #34
    b.ne fail
    mov x0, x19
    mov x1, #0
    mov x2, #2
    ADDR x3, stat_buf
    mov x4, #0
    mov x5, #0
    SYSCALL 191
    cbnz x0, fail
    ADDR x9, stat_buf
    ldr x1, [x9, #16]
    cmp x1, #2
    b.ne fail
    mov x0, x19
    mov x1, #0
    mov x2, #1
    ADDR x3, mode511_buf
    mov x4, #0
    mov x5, #0
    SYSCALL 191
    cbnz x0, fail
    mov x0, x19
    mov x1, #0
    mov x2, #11
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 191
    cmp x0, x25
    b.ne fail
    mov x0, x19
    mov x1, #0
    mov x2, #17
    ADDR x3, sem_setall_buf
    mov x4, #0
    mov x5, #0
    SYSCALL 191
    cbnz x0, fail
    mov x0, x19
    mov x1, #0
    mov x2, #13
    ADDR x3, sem_getall_buf
    mov x4, #0
    mov x5, #0
    SYSCALL 191
    cbnz x0, fail
    ADDR x9, sem_getall_buf
    ldr w1, [x9]
    cmp w1, #7
    b.ne fail
    ldr w1, [x9, #4]
    cmp w1, #8
    b.ne fail
    mov x0, x19
    mov x1, #0
    mov x2, #17
    ADDR x3, sem_setall_bad
    mov x4, #0
    mov x5, #0
    SYSCALL 191
    cmn x0, #34
    b.ne fail
    mov x0, x19
    mov x1, #0
    mov x2, #17
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 191
    cmn x0, #14
    b.ne fail
    mov x0, x19
    mov x1, #0
    mov x2, #13
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 191
    cmn x0, #14
    b.ne fail
    mov x0, x19
    mov x1, #0
    mov x2, #99
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 191
    cmn x0, #22
    b.ne fail
    mov x0, #99
    mov x1, #0
    mov x2, #12
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 191
    cmn x0, #22
    b.ne fail

    // semop/semtimedop semantics and errors.
    mov x0, x19
    ADDR x1, sem_ops_good
    mov x2, #2
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 193
    cbnz x0, fail
    mov x0, x19
    mov x1, #0
    mov x2, #12
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 191
    cmp x0, #10
    b.ne fail
    mov x0, x19
    ADDR x1, sem_ops_atomic
    mov x2, #2
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 193
    cmn x0, #11
    b.ne fail
    mov x0, x19
    mov x1, #0
    mov x2, #12
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 191
    cmp x0, #10
    b.ne fail
    // Zero-wait requires value 0; set sem0=0 then op raw 0 succeeds.
    mov x0, x19
    mov x1, #0
    mov x2, #16
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 191
    cbnz x0, fail
    mov x0, x19
    ADDR x1, sem_ops_zero
    mov x2, #1
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 193
    cbnz x0, fail
    // Over-decrement sem0=2 by 8 gives EAGAIN and leaves state unchanged.
    mov x0, x19
    mov x1, #0
    mov x2, #16
    mov x3, #2
    mov x4, #0
    mov x5, #0
    SYSCALL 191
    cbnz x0, fail
    mov x0, x19
    ADDR x1, sem_ops_over
    mov x2, #1
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 193
    cmn x0, #11
    b.ne fail
    mov x0, x19
    mov x1, #0
    mov x2, #12
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 191
    cmp x0, #2
    b.ne fail
    mov x0, x19
    ADDR x1, sem_ops_badnum
    mov x2, #1
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 193
    cmn x0, #22
    b.ne fail
    mov x0, #99
    ADDR x1, sem_ops_good
    mov x2, #2
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 193
    cmn x0, #22
    b.ne fail
    mov x0, x19
    ADDR x1, sem_ops_good
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 193
    cmn x0, #22
    b.ne fail
    mov x0, x19
    ADDR x1, sem_ops_good
    mov x2, #501
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 193
    cmn x0, #7
    b.ne fail
    mov x0, x19
    mov x1, #0
    mov x2, #2
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 193
    cmn x0, #14
    b.ne fail
    mov x0, x19
    ADDR x1, sem_ops_plus1
    mov x2, #1
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 192
    cbnz x0, fail
    mov x0, x19
    ADDR x1, sem_ops_plus2
    mov x2, #1
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 420
    cbnz x0, fail
    mov x0, x19
    mov x1, #0
    mov x2, #12
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 191
    cmp x0, #3
    b.ne fail
    mov x0, x19
    mov x1, #1
    mov x2, #12
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 191
    cmp x0, #9
    b.ne fail
    mov x0, x19
    mov x1, #0
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 191
    cbnz x0, fail
    mov x0, x19
    mov x1, #0
    mov x2, #12
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 191
    cmn x0, #22
    b.ne fail

    // shmget, shmat/shmdt, shmctl.
    mov x0, #0
    mov x1, #4096
    mov x2, #896
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 194
    cmp x0, #1
    b.ne fail
    mov x19, x0
    mov x0, #0x5555
    mov x1, #8192
    mov x2, #896
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 194
    cmp x0, #2
    b.ne fail
    mov x20, x0
    mov x0, #0x5555
    mov x1, #8192
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 194
    cmp x0, x20
    b.ne fail
    mov x0, #0x5555
    mov x1, #8192
    mov x2, #1536
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 194
    cmn x0, #17
    b.ne fail
    mov x0, #0x6666
    mov x1, #4096
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 194
    cmn x0, #2
    b.ne fail
    mov x0, #0
    mov x1, #0
    mov x2, #896
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 194
    cmn x0, #22
    b.ne fail
    mov x0, #0
    ADDR x9, shm_huge
    ldr x1, [x9]
    mov x2, #896
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 194
    cmn x0, #22
    b.ne fail
    mov x0, #0
    mov x1, #4096
    mov x2, #0x100000
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 194
    cmn x0, #22
    b.ne fail
    // shmat id1 -> base+4096; detach; second detach EINVAL.
    mov x0, x19
    mov x1, #0
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 196
    ADDR x9, shm_base
    ldr x21, [x9]
    add x21, x21, #4096
    cmp x0, x21
    b.ne fail
    mov x0, x21
    ZERO_REGS
    SYSCALL 197
    cbnz x0, fail
    mov x0, x21
    ZERO_REGS
    SYSCALL 197
    cmn x0, #22
    b.ne fail
    // RDONLY shmat on id2 allowed, exec flag rejected.
    mov x0, x20
    mov x1, #0
    mov x2, #4096
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 196
    ADDR x9, shm_base
    ldr x22, [x9]
    add x22, x22, #8192
    cmp x0, x22
    b.ne fail
    mov x0, x20
    mov x1, #0
    mov x2, #32768
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 196
    cmn x0, #22
    b.ne fail
    mov x0, #99
    mov x1, #0
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 196
    cmn x0, #22
    b.ne fail
    mov x0, x22
    ZERO_REGS
    SYSCALL 197
    cbnz x0, fail
    // shmctl STAT/SET/errors/RMID.
    mov x0, x19
    mov x1, #2
    ADDR x2, stat_buf
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 195
    cbnz x0, fail
    ADDR x9, stat_buf
    ldr x1, [x9]
    cbnz x1, fail
    ldr x1, [x9, #8]
    cmp x1, #4096
    b.ne fail
    ldr x1, [x9, #16]
    cmp x1, #384
    b.ne fail
    mov x0, x19
    mov x1, #1
    ADDR x2, mode511_buf
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 195
    cbnz x0, fail
    mov x0, x19
    mov x1, #2
    ADDR x2, stat_buf
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 195
    cbnz x0, fail
    ADDR x9, stat_buf
    ldr x1, [x9, #16]
    cmp x1, #511
    b.ne fail
    mov x0, x19
    mov x1, #2
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 195
    cmn x0, #14
    b.ne fail
    mov x0, x19
    mov x1, #1
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 195
    cmn x0, #14
    b.ne fail
    mov x0, x19
    mov x1, #99
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 195
    cmn x0, #22
    b.ne fail
    mov x0, #99
    mov x1, #2
    ADDR x2, stat_buf
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 195
    cmn x0, #22
    b.ne fail
    // Attach then RMID removes attachments.
    mov x0, x19
    mov x1, #0
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 196
    cmp x0, x21
    b.ne fail
    mov x0, x19
    mov x1, #0
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 195
    cbnz x0, fail
    mov x0, x19
    mov x1, #2
    ADDR x2, stat_buf
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 195
    cmn x0, #22
    b.ne fail
    mov x0, x21
    ZERO_REGS
    SYSCALL 197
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
msg_in: .quad 10
        .ascii "hello"
        .space 3
msg_in2: .quad 20
         .ascii "abcdef"
         .space 2
msg_type0: .quad 0
.balign 8
msg_out: .space 32
msg_big: .quad 7
         .space 8192
mode511_buf: .quad 511
shm_base: .quad 1073741824
shm_huge: .quad 268435457
stat_buf: .space 64
sem_ops_good:
  .word 0, 3
  .word 1, 0xFFFFFFFF
sem_ops_badnum:
  .word 9, 1
sem_ops_over:
  .word 0, 0xFFFFFFF8
sem_ops_zero:
  .word 0, 0
sem_ops_atomic:
  .word 0, 1
  .word 1, 0xFFFFFF9C
sem_ops_plus1:
  .word 0, 1
sem_ops_plus2:
  .word 1, 2
sem_setall_buf:
  .word 7, 8
sem_setall_bad:
  .word 40000, 1
.balign 8
sem_getall_buf: .space 16
