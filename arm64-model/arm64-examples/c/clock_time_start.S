.global _start
.text
_start:
    bl clock_time_main
    mov x8, #94
    svc #0
