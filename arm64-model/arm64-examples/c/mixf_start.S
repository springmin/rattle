.global _start
.text
_start:
    mov x0, #7
    scvtf s0, x0
    mov x0, #5
    scvtf s1, x0
    bl mixf
    // (7+5)*7 - 5 = 79
    fcvtzs x0, s0
    sub x0, x0, #79
    mov x8, #94
    svc #0
