// SPDX-License-Identifier: Apache-2.0
.global _start
.text
_start:
    bl run
    // d[0]=11, d[7]=88, sum(a+b)=396, total=495
    sub x0, x0, #495
    mov x8, #94
    svc #0
