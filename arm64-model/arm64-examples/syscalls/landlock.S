// SPDX-License-Identifier: Apache-2.0
// Exercises Landlock core: create_ruleset version/errata/attr validation,
// add_rule path_beneath and restrict_self with no_new_privs; self-skips on
// QEMU user mode ENOSYS.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
.macro LANDLOCK_CREATE attr, size, flags
    ADDR x0, \attr
    mov x1, #\size
    mov x2, #\flags
    mov x8, #444
    svc #0
.endm

_start:
    // Version/errata queries (SYS ENOSYS self-skips on QEMU).
    mov x0, #0
    mov x1, #0
    mov x2, #1
    mov x8, #444
    svc #0
    cmn x0, #38
    b.eq skip
    cmp x0, #1
    b.lt fail
    mov x0, #0
    mov x1, #0
    mov x2, #2
    mov x8, #444
    svc #0
    cmp x0, #0
    b.lt fail

    // Open a regular file as path_beneath parent fd 3.
    mov x0, #-100
    ADDR x1, path_file
    movz x2, #0x242
    movz x3, #420
    mov x8, #56
    svc #0
    cmp x0, #3
    b.ne fail

    // Version query with nonzero attr -> EINVAL.
    LANDLOCK_CREATE rsattr, 0, 1
    cmn x0, #22
    b.ne fail

    // Create ruleset -> fd 4.
    LANDLOCK_CREATE rsattr, 16, 0
    cmp x0, #4
    b.ne fail
    mov x19, x0

    // Version/errata flags with size nonzero -> EINVAL; empty handled -> ENOMSG.
    LANDLOCK_CREATE rsattr, 16, 1
    cmn x0, #22
    b.ne fail
    LANDLOCK_CREATE empty_attr, 8, 0
    cmn x0, #42
    b.ne fail
    LANDLOCK_CREATE badbits_attr, 8, 0
    cmn x0, #22
    b.ne fail

    // add_rule path_beneath(parent fd 3, allowed read file bit 2).
    mov x0, x19
    mov x1, #1
    ADDR x2, rule_attr
    mov x3, #0
    mov x8, #445
    svc #0
    cbnz x0, fail

    // add_rule validation: flags, type, null attr, missing/non-file parent.
    mov x0, x19
    mov x1, #1
    ADDR x2, rule_attr
    mov x3, #1
    mov x8, #445
    svc #0
    cmn x0, #22
    b.ne fail
    mov x0, x19
    mov x1, #2
    ADDR x2, rule_attr
    mov x3, #0
    mov x8, #445
    svc #0
    cmn x0, #22
    b.ne fail
    mov x0, x19
    mov x1, #1
    mov x2, #0
    mov x3, #0
    mov x8, #445
    svc #0
    cmn x0, #14
    b.ne fail
    mov x0, x19
    mov x1, #1
    ADDR x2, rule_badparent
    mov x3, #0
    mov x8, #445
    svc #0
    cmn x0, #9
    b.ne fail
    mov x0, x19
    mov x1, #1
    ADDR x2, rule_nonfile
    mov x3, #0
    mov x8, #445
    svc #0
    cmn x0, #77
    b.ne fail
    mov x0, #3
    mov x1, #1
    ADDR x2, rule_attr
    mov x3, #0
    mov x8, #445
    svc #0
    cmn x0, #77
    b.ne fail

    // restrict_self requires no_new_privs; PR_SET_NO_NEW_PRIVS then succeeds.
    mov x0, x19
    mov x1, #0
    mov x8, #446
    svc #0
    cmn x0, #1
    b.ne fail
    mov x0, #38
    mov x1, #1
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x8, #167
    svc #0
    cbnz x0, fail
    mov x0, x19
    mov x1, #0
    mov x8, #446
    svc #0
    cbnz x0, fail

    // restrict_self validation: bad flags, non-ruleset fd, missing fd.
    mov x0, x19
    mov x1, #1
    mov x8, #446
    svc #0
    cmn x0, #22
    b.ne fail
    mov x0, #3
    mov x1, #0
    mov x8, #446
    svc #0
    cmn x0, #77
    b.ne fail
    mov x0, #99
    mov x1, #0
    mov x8, #446
    svc #0
    cmn x0, #9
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
path_file: .asciz "landlock_test_file"
rsattr: .quad 0x7fff, 0
empty_attr: .quad 0, 0
badbits_attr: .quad 0x8000, 0
.balign 8
rule_attr:
    .quad 2
    .word 3
rule_badparent:
    .quad 2
    .word 99
rule_nonfile:
    .quad 2
    .word 0
