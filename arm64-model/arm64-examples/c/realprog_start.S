.global _start
.text
_start:
    bl realprog_main
    mov x8, #94
    svc #0
