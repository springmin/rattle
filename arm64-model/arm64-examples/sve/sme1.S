// SPDX-License-Identifier: Apache-2.0
// Exercises SME SMSTART/SMSTOP control and ZERO {ZA} execution.
.global _start
.text
_start:
    smstart
    zero {za}
    smstart sm
    smstop sm
    smstart za
    smstop za
    smstop
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #49
    mov x8, #94
    svc #0
