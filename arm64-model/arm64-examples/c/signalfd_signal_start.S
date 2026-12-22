.global _start
.text
_start:
    bl signalfd_main
    mov x8, #94
    svc #0
