.global _start
.text
_start:
    bl sigsuspend_main
    mov x8, #94
    svc #0
