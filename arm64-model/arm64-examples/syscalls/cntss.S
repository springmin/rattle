// SPDX-License-Identifier: Apache-2.0
// FEAT_ECV self-synchronizing counter views CNTVCTSS_EL0/CNTPCTSS_EL0 match
// CNTVCT_EL0/CNTPCT_EL0, and CNTFRQ_EL0 is readable at EL0.
.global _start
.text
_start:
    .inst 0xD53BE000          // mrs x0, cntfrq_el0
    cbz x0, fail
    .inst 0xD53BE0C1          // mrs x1, cntvctss_el0
    .inst 0xD53BE042          // mrs x2, cntvct_el0
    cmp x1, x2
    b.ne fail
    .inst 0xD53BE0A3          // mrs x3, cntpctss_el0
    .inst 0xD53BE024          // mrs x4, cntpct_el0
    cmp x3, x4
    b.ne fail
    .inst 0xD53BE0C5          // mrs x5, cntvctss_el0
    cmp x5, x1
    b.ne fail
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #1
    mov x8, #94
    svc #0
