.global _start
.text
_start:
    bl sum_array
    // 3+5+7+11+13+17+19+23 = 98
    sub x0, x0, #98
    mov x8, #94
    svc #0
