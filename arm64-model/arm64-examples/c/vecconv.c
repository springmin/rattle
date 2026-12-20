// SPDX-License-Identifier: Apache-2.0
// Auto-vectorized float/double/int/unsigned conversion loops.
void f2d(double *__restrict dst, const float *__restrict src, int n) {
    for (int i = 0; i < n; i++) dst[i] = (double)src[i];
}
void d2f(float *__restrict dst, const double *__restrict src, int n) {
    for (int i = 0; i < n; i++) dst[i] = (float)src[i];
}
void f2i(int *__restrict dst, const float *__restrict src, int n) {
    for (int i = 0; i < n; i++) dst[i] = (int)src[i];
}
void i2f(float *__restrict dst, const int *__restrict src, int n) {
    for (int i = 0; i < n; i++) dst[i] = (float)src[i];
}
void f2u(unsigned *__restrict dst, const float *__restrict src, int n) {
    for (int i = 0; i < n; i++) dst[i] = (unsigned)src[i];
}
void u2f(float *__restrict dst, const unsigned *__restrict src, int n) {
    for (int i = 0; i < n; i++) dst[i] = (float)src[i];
}
void s2d(double *__restrict dst, const int *__restrict src, int n) {
    for (int i = 0; i < n; i++) dst[i] = (double)src[i];
}
void d2i(int *__restrict dst, const double *__restrict src, int n) {
    for (int i = 0; i < n; i++) dst[i] = (int)src[i];
}
