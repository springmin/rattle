// SPDX-License-Identifier: Apache-2.0
// Verifies MIDR_EL1 and ID_AA64PFR0/MMFR0/ISAR0 values exposed by
// arm64-run chip profiles (default Neoverse-N2 and --cpu cortex-a53).
.global _start
.text
_start:
    mrs x0, midr_el1
    lsr x9, x0, #24
    cmp x9, #0x41
    b.ne fail
    lsr x9, x0, #16
    and x9, x9, #0xF
    cmp x9, #0xF
    b.ne fail
    lsr x10, x0, #4
    and x10, x10, #0xFFF
    cmp x10, #0xD49
    b.eq check_n2
    cmp x10, #0xD03
    b.eq check_a53
    b fail

check_n2:
    mrs x1, id_aa64pfr0_el1
    movz x2, #0x1111
    movk x2, #0x0111, lsl #16
    movk x2, #0x2101, lsl #32
    movk x2, #0x0030, lsl #48
    cmp x1, x2
    b.ne fail
    mrs x1, id_aa64pfr1_el1
    movz x2, #256
    movk x2, #16, lsl #32
    cmp x1, x2
    b.ne fail
    mrs x1, id_aa64dfr0_el1
    movz x2, #6
    movk x2, #1, lsl #32
    movk x2, #0x10, lsl #48
    cmp x1, x2
    b.ne fail
    .inst 0xD5380521          // mrs x1, id_aa64dfr1_el1
    movz x2, #2, lsl #32
    cmp x1, x2
    b.ne fail
    .inst 0xD5380541          // mrs x1, id_aa64dfr2_el1
    movz x2, #0x11, lsl #16
    cmp x1, x2
    b.ne fail
    .inst 0xD5380581          // mrs x1, id_aa64afr0_el1
    cmp x1, #0
    b.ne fail
    .inst 0xD53805A1          // mrs x1, id_aa64afr1_el1
    cmp x1, #0
    b.ne fail
    .inst 0xD5380161          // mrs x1, id_afr0_el1
    cmp x1, #0
    b.ne fail
    .inst 0xD53804E1          // mrs x1, id_aa64fpfr0_el1
    movz x2, #3
    movk x2, #0xF000, lsl #16
    cmp x1, x2
    b.ne fail
    mrs x1, id_aa64isar1_el1
    movz x2, #4368
    movk x2, #272, lsl #16
    movk x2, #256, lsl #32
    movk x2, #16, lsl #48
    cmp x1, x2
    b.ne fail
    mrs x1, id_aa64isar2_el1
    movz x2, #4368
    movk x2, #0x11, lsl #16
    movk x2, #1, lsl #48
    cmp x1, x2
    b.ne fail
    .inst 0xD5380441          // mrs x1, id_aa64pfr2_el1
    movz x2, #0x110
    movk x2, #1, lsl #32
    cmp x1, x2
    b.ne fail
    .inst 0xD5380661          // mrs x1, id_aa64isar3_el1
    movz x2, #0x112
    cmp x1, x2
    b.ne fail
    .inst 0xD5380781          // mrs x1, id_aa64mmfr4_el1
    cmp x1, #0
    b.ne fail
    mrs x1, id_aa64mmfr1_el1
    movz x2, #4372
    movk x2, #1, lsl #16
    movk x2, #0x1000, lsl #32
    cmp x1, x2
    b.ne fail
    mrs x1, id_aa64mmfr2_el1
    movz x2, #4369
    movk x2, #529, lsl #16
    movk x2, #273, lsl #32
    cmp x1, x2
    b.ne fail
    mrs x1, id_aa64zfr0_el1
    movz x2, #4370
    movk x2, #17, lsl #16
    movk x2, #1, lsl #32
    movk x2, #16, lsl #48
    cmp x1, x2
    b.ne fail
    mrs x1, id_aa64smfr0_el1
    cmp x1, #0
    b.ne fail
    b done

check_a53:
    mrs x1, id_aa64pfr1_el1
    cmp x1, #0
    b.ne fail
    mrs x1, id_aa64dfr0_el1
    movz x2, #6
    cmp x1, x2
    b.ne fail
    .inst 0xD5380521          // mrs x1, id_aa64dfr1_el1
    cmp x1, #0
    b.ne fail
    .inst 0xD5380541          // mrs x1, id_aa64dfr2_el1
    cmp x1, #0
    b.ne fail
    .inst 0xD5380581          // mrs x1, id_aa64afr0_el1
    cmp x1, #0
    b.ne fail
    .inst 0xD53805A1          // mrs x1, id_aa64afr1_el1
    cmp x1, #0
    b.ne fail
    .inst 0xD5380161          // mrs x1, id_afr0_el1
    cmp x1, #0
    b.ne fail
    .inst 0xD53804E1          // mrs x1, id_aa64fpfr0_el1
    cmp x1, #0
    b.ne fail
    mrs x1, id_aa64isar1_el1
    cmp x1, #0
    b.ne fail
    mrs x1, id_aa64isar2_el1
    cmp x1, #0
    b.ne fail
    .inst 0xD5380441          // mrs x1, id_aa64pfr2_el1
    cmp x1, #0
    b.ne fail
    .inst 0xD5380661          // mrs x1, id_aa64isar3_el1
    cmp x1, #0
    b.ne fail
    .inst 0xD5380781          // mrs x1, id_aa64mmfr4_el1
    cmp x1, #0
    b.ne fail
    mrs x1, id_aa64mmfr1_el1
    movz x2, #4370
    movk x2, #1, lsl #16
    cmp x1, x2
    b.ne fail
    mrs x1, id_aa64mmfr2_el1
    movz x2, #4369
    movk x2, #529, lsl #16
    movk x2, #273, lsl #32
    cmp x1, x2
    b.ne fail
    mrs x1, id_aa64zfr0_el1
    cmp x1, #0
    b.ne fail
    mrs x1, id_aa64smfr0_el1
    cmp x1, #0
    b.ne fail
    b done

done:
    mov x0, #0
    mov x8, #93
    svc #0
fail:
    mov x0, #4
    mov x8, #93
    svc #0
