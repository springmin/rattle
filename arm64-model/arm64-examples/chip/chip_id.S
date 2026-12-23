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
    movk x2, #0x0001, lsl #32
    cmp x1, x2
    b.ne fail
    mrs x1, id_aa64mmfr0_el1
    cmp x1, #0x26
    b.ne fail
    mrs x1, id_aa64isar0_el1
    movz x2, #0x1110
    movk x2, #0x1011, lsl #16
    movk x2, #0x0111, lsl #32
    cmp x1, x2
    b.ne fail
    b done

check_a53:
    mrs x1, id_aa64pfr0_el1
    movz x2, #0x1111
    movk x2, #0x0111, lsl #16
    cmp x1, x2
    b.ne fail
    mrs x1, id_aa64mmfr0_el1
    cmp x1, #0x25
    b.ne fail
    mrs x1, id_aa64isar0_el1
    movz x2, #0x1110
    movk x2, #0x0001, lsl #16
    cmp x1, x2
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
