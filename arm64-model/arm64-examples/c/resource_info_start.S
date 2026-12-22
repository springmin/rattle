.global _start
.text
_start:
    bl resource_info_main
    mov x8, #94
    svc #0
