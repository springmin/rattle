.global _start
.text
_start:
    bl itimer_main
    mov x8, #94
    svc #0
