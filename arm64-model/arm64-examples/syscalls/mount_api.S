// SPDX-License-Identifier: Apache-2.0
// Exercises new mount API core: open_tree/fspick path fds, fsopen/fsconfig
// context options and create/reconfigure, fsmount mount fd creation,
// move_mount attachment and mount_setattr validation/updates; self-skips on
// QEMU user mode ENOSYS.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
.macro FSOPEN name, flags
    ADDR x0, \name
    mov x1, #\flags
    mov x8, #430
    svc #0
.endm
.macro OPEN_TREE path, flags
    mov x0, #-100
    ADDR x1, \path
    mov x2, #\flags
    mov x8, #428
    svc #0
.endm
.macro FSCONFIG fd, cmd, key, value, aux
    mov x0, \fd
    mov x1, #\cmd
    ADDR x2, \key
    mov x3, \value
    mov x4, #\aux
    mov x8, #431
    svc #0
.endm
.macro FSCONFIG_VAL fd, cmd, key, value, aux
    mov x0, \fd
    mov x1, #\cmd
    ADDR x2, \key
    ADDR x3, \value
    mov x4, #\aux
    mov x8, #431
    svc #0
.endm
.macro FSCONFIG_KEYZERO fd, cmd, key, aux
    mov x0, \fd
    mov x1, #\cmd
    ADDR x2, \key
    mov x3, #0
    mov x4, #\aux
    mov x8, #431
    svc #0
.endm
.macro FSCONFIG_ZERO fd, cmd
    mov x0, \fd
    mov x1, #\cmd
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x8, #431
    svc #0
.endm
.macro FSMOUNT fd, flags, msflags
    mov x0, \fd
    mov x1, #\flags
    mov x2, #\msflags
    mov x8, #432
    svc #0
.endm
.macro FSPICK path, flags
    mov x0, #-100
    ADDR x1, \path
    mov x2, #\flags
    mov x8, #433
    svc #0
.endm
.macro MOVE_MOUNT fromfd, frompath, tofd, topath, flags
    mov x0, \fromfd
    ADDR x1, \frompath
    mov x2, \tofd
    ADDR x3, \topath
    mov x4, #\flags
    mov x8, #429
    svc #0
.endm
.macro MOUNT_SETATTR dirfd, path, flags, attr, size
    mov x0, \dirfd
    ADDR x1, \path
    mov x2, #\flags
    ADDR x3, \attr
    mov x4, #\size
    mov x8, #442
    svc #0
.endm

_start:
    mov x22, #-100
    mov x23, #99
    // Unsupported call / validation; ENOSYS self-skips on QEMU.
    FSOPEN fs_name, 2
    cmn x0, #38
    b.eq skip
    cmn x0, #22
    b.ne fail
    mov x0, #0
    mov x1, #0
    mov x8, #430
    svc #0
    cmn x0, #14
    b.ne fail
    FSOPEN path_empty, 0
    cmn x0, #22
    b.ne fail

    // open_tree -> fd 3; CLOEXEC -> fd 4 with FD_CLOEXEC.
    OPEN_TREE path_root, 0
    cmp x0, #3
    b.ne fail
    mov x19, x0
    OPEN_TREE path_root, 524288
    cmp x0, #4
    b.ne fail
    mov x0, x0
    mov x1, #1
    mov x8, #25
    svc #0
    cmp x0, #1
    b.ne fail
    OPEN_TREE path_root, 8
    cmn x0, #22
    b.ne fail
    mov x0, #-100
    mov x1, #0
    mov x2, #0
    mov x8, #428
    svc #0
    cmn x0, #14
    b.ne fail
    OPEN_TREE path_missing, 0
    cmn x0, #2
    b.ne fail

    // fsopen -> fd 5; fsmount before create fails.
    FSOPEN fs_name, 0
    cmp x0, #5
    b.ne fail
    mov x20, x0
    FSMOUNT x20, 0, 4
    cmn x0, #22
    b.ne fail

    // fsconfig option validation and success.
    FSCONFIG_KEYZERO x20, 0, key_size, 0
    cbnz x0, fail
    FSCONFIG_VAL x20, 1, key_size, val_1024, 0
    cbnz x0, fail
    mov x0, x20
    mov x1, #1
    ADDR x2, key_size
    mov x3, #0
    mov x4, #0
    mov x8, #431
    svc #0
    cmn x0, #14
    b.ne fail
    mov x0, x20
    mov x1, #1
    mov x2, #0
    ADDR x3, val_1024
    mov x4, #0
    mov x8, #431
    svc #0
    cmn x0, #22
    b.ne fail
    FSCONFIG_VAL x20, 1, key_size, val_1024, 1
    cmn x0, #22
    b.ne fail
    FSCONFIG_VAL x20, 2, key_size, val_1024, 4
    cbnz x0, fail
    FSCONFIG_VAL x20, 2, key_size, val_1024, 0
    cmn x0, #22
    b.ne fail
    FSCONFIG_VAL x20, 3, key_size, val_1024, 99
    cbnz x0, fail
    FSCONFIG_VAL x20, 4, key_size, val_1024, 0
    cbnz x0, fail
    mov x0, x20
    mov x1, #5
    ADDR x2, key_size
    mov x3, #0
    mov x4, x20
    mov x8, #431
    svc #0
    cbnz x0, fail
    mov x0, x20
    mov x1, #5
    ADDR x2, key_size
    mov x3, #0
    mov x4, #99
    mov x8, #431
    svc #0
    cmn x0, #9
    b.ne fail
    FSCONFIG_VAL x20, 5, key_size, val_1024, 5
    cmn x0, #22
    b.ne fail
    FSCONFIG_ZERO x20, 6
    cbnz x0, fail
    FSCONFIG_KEYZERO x20, 6, key_size, 0
    cmn x0, #22
    b.ne fail
    FSCONFIG_ZERO x20, 7
    cbnz x0, fail
    FSCONFIG_ZERO x20, 9
    cmn x0, #22
    b.ne fail
    mov x0, #0
    mov x1, #0
    ADDR x2, key_size
    mov x3, #0
    mov x4, #0
    mov x8, #431
    svc #0
    cmn x0, #9
    b.ne fail
    mov x0, #99
    mov x1, #0
    ADDR x2, key_size
    mov x3, #0
    mov x4, #0
    mov x8, #431
    svc #0
    cmn x0, #9
    b.ne fail

    // fsmount -> fd 6; validation errors.
    FSMOUNT x20, 0, 4
    cmp x0, #6
    b.ne fail
    mov x21, x0
    FSMOUNT x20, 2, 0
    cmn x0, #22
    b.ne fail
    FSMOUNT x20, 0, 1048576
    cmn x0, #22
    b.ne fail
    mov x0, #0
    mov x1, #0
    mov x2, #0
    mov x8, #432
    svc #0
    cmn x0, #9
    b.ne fail
    mov x0, #99
    mov x1, #0
    mov x2, #0
    mov x8, #432
    svc #0
    cmn x0, #9
    b.ne fail

    // fspick -> fd 7 and validation.
    FSPICK path_root, 0
    cmp x0, #7
    b.ne fail
    FSPICK path_root, 16
    cmn x0, #22
    b.ne fail
    mov x0, #-100
    mov x1, #0
    mov x2, #0
    mov x8, #433
    svc #0
    cmn x0, #14
    b.ne fail
    FSPICK path_missing, 0
    cmn x0, #2
    b.ne fail

    // move_mount attach fd 6 at root; validation and reattach.
    MOVE_MOUNT x21, path_empty, x22, path_root, 4
    cbnz x0, fail
    MOVE_MOUNT x21, path_empty, x22, path_root, 0
    cmn x0, #2
    b.ne fail
    MOVE_MOUNT x21, path_empty, x22, path_root, 4096
    cmn x0, #22
    b.ne fail
    MOVE_MOUNT x23, path_empty, x22, path_root, 4
    cmn x0, #9
    b.ne fail
    MOVE_MOUNT x20, path_empty, x22, path_root, 4
    cmn x0, #22
    b.ne fail
    MOVE_MOUNT x22, path_missing, x22, path_root, 0
    cmn x0, #22
    b.ne fail
    MOVE_MOUNT x21, path_empty, x22, path_missing, 4
    cmn x0, #2
    b.ne fail
    MOVE_MOUNT x22, path_root, x22, path_root, 0
    cbnz x0, fail
    MOVE_MOUNT x19, path_empty, x19, path_empty, 68
    cbnz x0, fail
    MOVE_MOUNT x21, path_empty, x21, path_empty, 68
    cbnz x0, fail
    MOVE_MOUNT x21, path_empty, x21, path_empty, 4
    cmn x0, #2
    b.ne fail

    // mount_setattr updates and validation.
    MOUNT_SETATTR x22, path_root, 0, attr_path, 32
    cbnz x0, fail
    MOUNT_SETATTR x22, path_root, 0, attr_clear, 32
    cbnz x0, fail
    MOUNT_SETATTR x22, path_root, 0, attr_prop, 32
    cbnz x0, fail
    MOUNT_SETATTR x22, path_root, 0, attr_noatime, 32
    cbnz x0, fail
    MOUNT_SETATTR x22, path_root, 0, attr_overlap, 32
    cmn x0, #22
    b.ne fail
    MOUNT_SETATTR x22, path_root, 0, attr_badbits, 32
    cmn x0, #22
    b.ne fail
    MOUNT_SETATTR x22, path_root, 0, attr_badatime, 32
    cmn x0, #22
    b.ne fail
    MOUNT_SETATTR x22, path_root, 0, attr_badprop, 32
    cmn x0, #22
    b.ne fail
    MOUNT_SETATTR x22, path_root, 0, attr_baduserns, 32
    cmn x0, #22
    b.ne fail
    MOUNT_SETATTR x22, path_root, 0, attr_path, 31
    cmn x0, #22
    b.ne fail
    mov x0, #-100
    ADDR x1, path_root
    mov x2, #0
    mov x3, #0
    mov x4, #32
    mov x8, #442
    svc #0
    cmn x0, #14
    b.ne fail
    MOUNT_SETATTR x22, path_root, 1, attr_path, 32
    cmn x0, #22
    b.ne fail
    MOUNT_SETATTR x22, path_missing, 0, attr_path, 32
    cmn x0, #22
    b.ne fail
    MOUNT_SETATTR x21, path_empty, 4096, attr_path, 32
    cbnz x0, fail
    MOUNT_SETATTR x21, path_empty, 0, attr_path, 32
    cmn x0, #2
    b.ne fail
    MOUNT_SETATTR x23, path_empty, 4096, attr_path, 32
    cmn x0, #9
    b.ne fail
    MOUNT_SETATTR x20, path_empty, 4096, attr_path, 32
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
path_root: .asciz "/"
path_missing: .asciz "/missing"
path_empty: .asciz ""
fs_name: .asciz "tmpfs"
key_size: .asciz "size"
val_1024: .asciz "1024"
.balign 8
attr_path: .quad 1, 4, 0, 0
attr_clear: .quad 0, 1, 0, 0
attr_overlap: .quad 1, 1, 0, 0
attr_badbits: .quad 1048576, 0, 0, 0
attr_badatime: .quad 64, 0, 0, 0
attr_badprop: .quad 0, 0, 1, 0
attr_baduserns: .quad 0, 0, 0, 5
attr_prop: .quad 0, 0, 1048576, 0
attr_noatime: .quad 16, 0, 0, 0
