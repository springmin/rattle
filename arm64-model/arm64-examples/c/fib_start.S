.global _start
.text
_start:
    mov x0, #10
    bl fib
    sub x0, x0, #55
    mov x8, #94
    svc #0
