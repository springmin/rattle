// SPDX-License-Identifier: Apache-2.0
// Auto-vectorized float scale/clamp/convert/mix loops used by clang -O3.
void fscale(float *__restrict dst, const float *__restrict src, int n) {
    for (int i = 0; i < n; i++) dst[i] = src[i] * 1.5f + 0.25f;
}

void fclamp(float *__restrict dst, const float *__restrict src, int n, float lo, float hi) {
    for (int i = 0; i < n; i++) {
        float v = src[i];
        if (v < lo) v = lo;
        if (v > hi) v = hi;
        dst[i] = v;
    }
}

void fconvert(int *__restrict dst, const float *__restrict src, int n) {
    for (int i = 0; i < n; i++) dst[i] = (int)src[i];
}

void fmix(float *__restrict dst, const float *__restrict a, const float *__restrict b, int n) {
    for (int i = 0; i < n; i++) dst[i] = a[i] * b[i] - a[i];
}
