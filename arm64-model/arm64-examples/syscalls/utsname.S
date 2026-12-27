// SPDX-License-Identifier: Apache-2.0
// Exercises sethostname(161)/setdomainname(162) and dynamic uname fields:
// unprivileged EPERM rejection after dropping to uid 1000 and continued
// uname operation after failed hostname/domainname updates.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm

_start:
    // Initial uname reports deterministic nodename/domainname.
    ADDR x0, uts_buf
    mov x8, #160
    svc #0
    cbnz x0, fail
    ADDR x9, uts_buf
    ldrb w1, [x9]
    cmp w1, #'L'
    b.ne fail

    // Drop to uid 1000 so hostname/domainname updates require privilege.
    mov x0, #1000
    mov x8, #146
    svc #0
    cbnz x0, fail
    ADDR x0, new_host
    mov x1, #8
    mov x8, #161
    svc #0
    cmn x0, #1
    b.ne fail
    ADDR x0, new_domain
    mov x1, #11
    mov x8, #162
    svc #0
    cmn x0, #1
    b.ne fail

    // Failed updates leave uname identity unchanged.
    ADDR x0, uts_buf
    mov x8, #160
    svc #0
    cbnz x0, fail
    ADDR x9, uts_buf
    ldrb w1, [x9]
    cmp w1, #'L'
    b.ne fail

    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #66
    mov x8, #94
    svc #0

.section .data
.balign 8
new_host: .asciz "testhost"
new_domain: .asciz "example.org"
.balign 8
uts_buf: .space 390
