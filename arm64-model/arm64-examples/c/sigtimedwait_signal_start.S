.global _start
.text
_start:
    bl sigtimedwait_main
    mov x8, #94
    svc #0
