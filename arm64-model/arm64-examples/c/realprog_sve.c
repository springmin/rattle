// SPDX-License-Identifier: Apache-2.0
/* Freestanding SVE2-vectorized kernels compiled for aarch64 with -march=armv8.5-a+sve2.
 * Exercises scalar-plus-scalar SVE loads/stores, integer/FP lanes, FMAD and FP compare/select.
 */
#include <stdint.h>

#define N 64

__attribute__((noinline))
static void add_i32(int32_t * restrict d, const int32_t * restrict a, const int32_t * restrict b) {
    for (int i = 0; i < N; i++) d[i] = a[i] + b[i];
}

__attribute__((noinline))
static void muladd_i32(int32_t * restrict d, const int32_t * restrict a, const int32_t * restrict b) {
    for (int i = 0; i < N; i++) d[i] += a[i] * b[i];
}

__attribute__((noinline))
static void add_i16(int16_t * restrict d, const int16_t * restrict a, const int16_t * restrict b) {
    for (int i = 0; i < N; i++) d[i] = (int16_t)(a[i] + b[i]);
}

__attribute__((noinline))
static void add_f32(float * restrict d, const float * restrict a, const float * restrict b) {
    for (int i = 0; i < N; i++) d[i] = a[i] + b[i];
}

__attribute__((noinline))
static void fma_f32(float * restrict d, const float * restrict a, const float * restrict b) {
    for (int i = 0; i < N; i++) d[i] += a[i] * b[i];
}

__attribute__((noinline))
static void max_f32(float * restrict d, const float * restrict a, const float * restrict b) {
    for (int i = 0; i < N; i++) d[i] = a[i] > b[i] ? a[i] : b[i];
}

static int32_t ai32[N], bi32[N], oi32[N], mi32[N], ei32[N], emi32[N];
static int16_t ai16[N], bi16[N], oi16[N], ei16[N];
static float af[N], bf[N], of_add[N], of_fma[N], of_max[N];
static float ef_add[N], ef_fma[N], ef_max[N];
static float fma_acc[N];

int realprog_sve_main(void) {
#pragma clang loop vectorize(disable)
    for (int i = 0; i < N; i++) {
        ai32[i] = i * 3 - 50;
        bi32[i] = i - 10;
        mi32[i] = i * 2 + 1;
        ai16[i] = (int16_t)(i * 2 - 40);
        bi16[i] = (int16_t)(50 - i);
        af[i] = (float)(i + 1);
        bf[i] = (float)((i % 7) + 1);
        fma_acc[i] = (float)(i % 11);
    }

    add_i32(oi32, ai32, bi32);
    muladd_i32(mi32, ai32, bi32);
    add_i16(oi16, ai16, bi16);
    add_f32(of_add, af, bf);
    for (int i = 0; i < N; i++) of_fma[i] = fma_acc[i];
    fma_f32(of_fma, af, bf);
    max_f32(of_max, af, bf);

    int bad = 0;
#pragma clang loop vectorize(disable)
    for (int i = 0; i < N; i++) {
        ei32[i] = ai32[i] + bi32[i];
        emi32[i] = (i * 2 + 1) + ai32[i] * bi32[i];
        ei16[i] = (int16_t)(ai16[i] + bi16[i]);
        ef_add[i] = af[i] + bf[i];
        ef_fma[i] = fma_acc[i] + af[i] * bf[i];
        ef_max[i] = af[i] > bf[i] ? af[i] : bf[i];
        if (oi32[i] != ei32[i] || mi32[i] != emi32[i] || oi16[i] != ei16[i]) bad = 1;
        if (of_add[i] != ef_add[i] || of_fma[i] != ef_fma[i] || of_max[i] != ef_max[i]) bad = 1;
    }
    return bad;
}
