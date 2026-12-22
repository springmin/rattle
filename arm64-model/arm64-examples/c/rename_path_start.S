.global _start
.text
_start:
    bl rename_path_main
    mov x8, #94
    svc #0
