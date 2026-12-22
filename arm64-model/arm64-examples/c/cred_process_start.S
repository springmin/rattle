.global _start
.text
_start:
    bl cred_process_main
    mov x8, #94
    svc #0
