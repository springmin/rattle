// SPDX-License-Identifier: Apache-2.0
// FEAT_AMUv1 user-mode reads: ID_AA64PFR0.AMU, AMCFGR/AMCGCR config,
// AMUSERENR, fixed group-0 event types and zeroed counter/enable state.
.global _start
.text
_start:
    .inst 0xD5380400          // mrs x0, id_aa64pfr0_el1
    lsr x1, x0, #44
    and x1, x1, #0xF
    cmp x1, #2
    b.ne fail

    .inst 0xD53BD220          // mrs x0, amcfgr_el0
    movz x1, #0x3F13
    movk x1, #0x1100, lsl #16
    cmp x0, x1
    b.ne fail

    .inst 0xD53BD240          // mrs x0, amcgcr_el0
    movz x1, #0x1004
    cmp x0, x1
    b.ne fail

    .inst 0xD53BD2C0          // mrs x0, amcg1idr_el0
    movz x1, #0xFFFF
    movk x1, #0xFFFF, lsl #16
    cmp x0, x1
    b.ne fail

    .inst 0xD53BD260          // mrs x0, amuserenr_el0
    cmp x0, #1
    b.ne fail

    .inst 0xD53BD600          // mrs x0, amevtyper00_el0
    cmp x0, #0x11
    b.ne fail
    .inst 0xD53BD620          // mrs x0, amevtyper01_el0
    movz x1, #0x4004
    cmp x0, x1
    b.ne fail
    .inst 0xD53BD640          // mrs x0, amevtyper02_el0
    cmp x0, #8
    b.ne fail
    .inst 0xD53BD660          // mrs x0, amevtyper03_el0
    movz x1, #0x4005
    cmp x0, x1
    b.ne fail

    .inst 0xD53BD2A0          // mrs x0, amcntenset0_el0
    cmp x0, #0
    b.ne fail
    .inst 0xD53BD400          // mrs x0, amevcntr00_el0
    cmp x0, #0
    b.ne fail
    .inst 0xD53BDDE0          // mrs x0, amevcntr115_el0
    cmp x0, #0
    b.ne fail

    mov x0, #0
    mov x8, #94               // exit_group
    svc #0
fail:
    mov x0, #81
    mov x8, #94
    svc #0
