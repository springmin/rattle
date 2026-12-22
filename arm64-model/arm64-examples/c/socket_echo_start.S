.global _start
.text
_start:
    bl socket_echo_main
    mov x8, #94
    svc #0
