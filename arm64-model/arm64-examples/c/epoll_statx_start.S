.global _start
.text
_start:
    bl epoll_statx_main
    mov x8, #94
    svc #0
