.global _start
.text
_start:
    bl file_shared_main
    mov x8, #94
    svc #0
