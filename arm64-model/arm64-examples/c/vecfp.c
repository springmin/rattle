// SPDX-License-Identifier: Apache-2.0
// Auto-vectorized floating-point scale, conversion and multiply-subtract loops.
void fscale(float *__restrict dst, const float *__restrict src,
            const float *__restrict fac, const float *__restrict bias) {
    for (int i = 0; i < 8; i++) dst[i] = src[i] * fac[i] + bias[i];
}

void fconvert(int *__restrict dst, const float *__restrict src) {
    for (int i = 0; i < 8; i++) dst[i] = (int)src[i];
}

void fmix(float *__restrict dst, const float *__restrict a, const float *__restrict b) {
    for (int i = 0; i < 8; i++) dst[i] = a[i] * b[i] - a[i];
}
