.global _start
.text
_start:
    mov x0, #7
    mov x1, #5
    bl mix
    // (7+5)*7 - 5 = 79
    sub x0, x0, #79
    mov x8, #94
    svc #0
