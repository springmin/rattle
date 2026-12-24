.global _start
.text
_start:
    bl cpu_affinity_main
    mov x8, #94
    svc #0
