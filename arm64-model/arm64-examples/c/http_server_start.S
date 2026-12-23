.global _start
.text
_start:
    bl http_server_main
    mov x8, #94
    svc #0
