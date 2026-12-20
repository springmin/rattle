// SPDX-License-Identifier: Apache-2.0
// Auto-vectorized clamp, shift-multiply-accumulate and signed max loops.
void clamp(int *__restrict dst, const int *__restrict src, int n, int lo, int hi) {
    for (int i = 0; i < n; i++) {
        int v = src[i];
        if (v < lo) v = lo;
        if (v > hi) v = hi;
        dst[i] = v;
    }
}

void scale(int *__restrict dst, const int *__restrict src, int n) {
    for (int i = 0; i < n; i++) dst[i] = src[i] * 3 + (src[i] >> 2);
}

void select_max(int *__restrict dst, const int *__restrict a, const int *__restrict b, int n) {
    for (int i = 0; i < n; i++) dst[i] = a[i] > b[i] ? a[i] : b[i];
}
