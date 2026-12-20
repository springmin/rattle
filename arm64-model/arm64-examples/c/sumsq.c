long compute(long n) {
    long s = 0;
    for (long i = 1; i <= n; i++) {
        s += i * i;
    }
    return s;
}
