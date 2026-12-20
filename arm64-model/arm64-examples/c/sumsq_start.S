.global _start
.text
_start:
    mov x0, #10
    bl compute
    sub x0, x0, #385
    mov x8, #94
    svc #0
