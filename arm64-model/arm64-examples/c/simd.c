void add_arrays(int *restrict dst, const int *restrict a, const int *restrict b, int n) {
    for (int i = 0; i < n; i++) dst[i] = a[i] + b[i];
}
long sum_arrays(const int *a, const int *b, int n) {
    long s = 0;
    for (int i = 0; i < n; i++) s += a[i] + b[i];
    return s;
}
