// SPDX-License-Identifier: Apache-2.0
// Exercises SVE FP16 reductions FADDV/FADDA/FMAXV/FMINV/FMAXNMV/FMINNMV and H scalar FMOV at VL=256.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
.macro CHECKH label
    ldr w4, [sp]
    ADDR x10, \label
    ldr w2, [x10]
    cmp w4, w2
    b.ne fail
.endm
_start:
    sub sp, sp, #128
    ptrue p0.b
    ADDR x1, src_h
    ld1h {z1.h}, p0/z, [x1]
    mov w0, #0x3C00
    fmov h0, w0
    fmov w0, h0
    str w0, [sp]
    ADDR x10, exp_fmov_w
    ldr w2, [x10]
    ldr w4, [sp]
    cmp w4, w2
    b.ne fail
    mov x0, #0xBC00
    fmov h0, x0
    fmov x0, h0
    str x0, [sp]
    ADDR x10, exp_fmov_x
    ldr x2, [x10]
    ldr x4, [sp]
    cmp x4, x2
    b.ne fail
    faddv h0, p0, z1.h
    fmov w0, h0
    str w0, [sp]
    CHECKH exp_faddv
    fmaxv h0, p0, z1.h
    fmov w0, h0
    str w0, [sp]
    CHECKH exp_fmaxv
    fminv h0, p0, z1.h
    fmov w0, h0
    str w0, [sp]
    CHECKH exp_fminv
    fmaxnmv h0, p0, z1.h
    fmov w0, h0
    str w0, [sp]
    CHECKH exp_fmaxnmv
    fminnmv h0, p0, z1.h
    fmov w0, h0
    str w0, [sp]
    CHECKH exp_fminnmv
    mov x4, #2
    whilelt p2.h, xzr, x4
    faddv h0, p2, z1.h
    fmov w0, h0
    str w0, [sp]
    CHECKH exp_faddv_part
    fmaxv h0, p2, z1.h
    fmov w0, h0
    str w0, [sp]
    CHECKH exp_fmaxv_part
    fminv h0, p2, z1.h
    fmov w0, h0
    str w0, [sp]
    CHECKH exp_fminv_part
    mov w0, #0x3C00
    fmov h0, w0
    fadda h0, p2, h0, z1.h
    fmov w0, h0
    str w0, [sp]
    CHECKH exp_fadda_part
    mov w0, #0x4900
    fmov h0, w0
    fadda h0, p0, h0, z1.h
    fmov w0, h0
    str w0, [sp]
    CHECKH exp_fadda_full
    mov x4, #0
    whilelt p3.h, xzr, x4
    mov w0, #0x3C00
    fmov h0, w0
    fadda h0, p3, h0, z1.h
    fmov w0, h0
    str w0, [sp]
    CHECKH exp_fadda_empty
    add sp, sp, #128
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #70
    mov x8, #94
    svc #0
.section .data
.balign 16
src_h: .hword 15360,16640,50176,18432,14336,48128,16384,16896,15360,16640,50176,18432,14336,48128,16384,16896
.balign 16
exp_fmov_w: .hword 15360
.hword 0,0,0,0,0,0,0
.balign 16
exp_fmov_x: .hword 48128
.hword 0,0,0,0,0,0,0
.balign 16
exp_faddv: .hword 19968
.hword 0,0,0,0,0,0,0
.balign 16
exp_fmaxv: .hword 18432
.hword 0,0,0,0,0,0,0
.balign 16
exp_fminv: .hword 50176
.hword 0,0,0,0,0,0,0
.balign 16
exp_fmaxnmv: .hword 18432
.hword 0,0,0,0,0,0,0
.balign 16
exp_fminnmv: .hword 50176
.hword 0,0,0,0,0,0,0
.balign 16
exp_faddv_part: .hword 17152
.hword 0,0,0,0,0,0,0
.balign 16
exp_fmaxv_part: .hword 16640
.hword 0,0,0,0,0,0,0
.balign 16
exp_fminv_part: .hword 15360
.hword 0,0,0,0,0,0,0
.balign 16
exp_fadda_part: .hword 17536
.hword 0,0,0,0,0,0,0
.balign 16
exp_fadda_full: .hword 20544
.hword 0,0,0,0,0,0,0
.balign 16
exp_fadda_empty: .hword 15360
.hword 0,0,0,0,0,0,0
