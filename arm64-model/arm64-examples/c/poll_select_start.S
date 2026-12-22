.global _start
.text
_start:
    bl poll_select_main
    mov x8, #94
    svc #0
