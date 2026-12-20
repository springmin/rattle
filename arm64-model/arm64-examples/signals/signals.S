// SPDX-License-Identifier: Apache-2.0
.global _start
.text
_start:
    mov x0, #1
    mov x1, #0
    mov x2, #0
    mov x8, #134          // rt_sigaction
    svc #0
    cbnz x0, fail
    mov x0, #0
    mov x1, #0
    mov x2, #0
    mov x8, #135          // rt_sigprocmask
    svc #0
    cbnz x0, fail
    mov x0, #1
    mov x1, #0
    mov x8, #129          // kill
    svc #0
    cbnz x0, fail
    mov x8, #173          // getppid
    svc #0
    cbnz x0, fail
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #7
    mov x8, #94
    svc #0
