/* SPDX-License-Identifier: Apache-2.0 */
/* Realistic freestanding static AArch64 C program exercising coherent
   clock_gettime/clock_getres/clock_nanosleep virtual time and timerfd clock
   domains (realtime base plus monotonic virtual elapsed time). */

static inline long sys6(long nr, long a0, long a1, long a2,
                        long a3, long a4, long a5) {
    register long x0 asm("x0") = a0;
    register long x1 asm("x1") = a1;
    register long x2 asm("x2") = a2;
    register long x3 asm("x3") = a3;
    register long x4 asm("x4") = a4;
    register long x5 asm("x5") = a5;
    register long x8 asm("x8") = nr;
    asm volatile("svc #0"
                 : "+r"(x0)
                 : "r"(x1), "r"(x2), "r"(x3), "r"(x4), "r"(x5), "r"(x8)
                 : "memory");
    return x0;
}

static long sc3(long nr, long a0, long a1, long a2) {
    return sys6(nr, a0, a1, a2, 0, 0, 0);
}

static long sc6(long nr, long a0, long a1, long a2,
                long a3, long a4, long a5) {
    return sys6(nr, a0, a1, a2, a3, a4, a5);
}

struct timespec {
    long tv_sec;
    long tv_nsec;
};

struct itimerspec {
    struct timespec it_interval;
    struct timespec it_value;
};

static int ts_is(const struct timespec *t, long sec, long nsec) {
    return t->tv_sec == sec && t->tv_nsec == nsec;
}

static int ts_zero(const struct timespec *t) {
    return ts_is(t, 0, 0);
}

long clock_time_main(void) {
    struct timespec ts, res, req, rem, ct;
    struct itimerspec its;
    unsigned long long count;
    long fdMono, fdRt, n;

    if (sc3(113, 2, (long)&ts, 0) != -22)
        return 10;
    if (sc3(113, 0, 0, 0) != -14)
        return 11;
    if (sc3(113, 0, (long)&ts, 0) != 0 ||
        !ts_is(&ts, 1700000000, 123))
        return 12;
    if (sc3(113, 1, (long)&ts, 0) != 0 || !ts_zero(&ts))
        return 13;
    if (sc3(113, 7, (long)&ts, 0) != 0 || !ts_zero(&ts))
        return 14;

    if (sc3(114, 2, (long)&res, 0) != -22)
        return 15;
    if (sc3(114, 1, 0, 0) != 0)
        return 16;
    if (sc3(114, 7, (long)&res, 0) != 0 ||
        res.tv_sec != 0 || res.tv_nsec != 1)
        return 17;

    req.tv_sec = 0;
    req.tv_nsec = 250000000;
    if (sc6(115, 2, 0, (long)&req, 0, 0, 0) != -22)
        return 18;
    if (sc6(115, 1, 2, (long)&req, 0, 0, 0) != -22)
        return 19;
    if (sc6(115, 1, 0, 0, 0, 0, 0) != -14)
        return 20;
    req.tv_nsec = 1000000000;
    if (sc6(115, 1, 0, (long)&req, 0, 0, 0) != -22)
        return 21;

    /* Relative sleep advances virtual time by 250ms and clears rem. */
    req.tv_sec = 0;
    req.tv_nsec = 250000000;
    rem.tv_sec = 99;
    rem.tv_nsec = 99;
    if (sc6(115, 1, 0, (long)&req, (long)&rem, 0, 0) != 0)
        return 22;
    if (!ts_zero(&rem))
        return 23;
    if (sc3(113, 0, (long)&ts, 0) != 0 ||
        !ts_is(&ts, 1700000000, 250000123))
        return 24;
    if (sc3(113, 1, (long)&ts, 0) != 0 ||
        !ts_is(&ts, 0, 250000000))
        return 25;

    /* Absolute monotonic deadline at 600ms. */
    req.tv_sec = 0;
    req.tv_nsec = 600000000;
    if (sc6(115, 1, 1, (long)&req, 0, 0, 0) != 0)
        return 26;
    if (sc3(113, 1, (long)&ts, 0) != 0 ||
        !ts_is(&ts, 0, 600000000))
        return 27;

    /* Absolute timeout in the past does not rewind virtual time. */
    req.tv_sec = 0;
    req.tv_nsec = 100000000;
    if (sc6(115, 1, 1, (long)&req, 0, 0, 0) != 0)
        return 28;
    if (sc3(113, 1, (long)&ts, 0) != 0 ||
        !ts_is(&ts, 0, 600000000))
        return 29;

    /* Absolute realtime deadline at base + 800ms. */
    req.tv_sec = 1700000000;
    req.tv_nsec = 800000123;
    if (sc6(115, 0, 1, (long)&req, 0, 0, 0) != 0)
        return 30;
    if (sc3(113, 0, (long)&ts, 0) != 0 ||
        !ts_is(&ts, 1700000000, 800000123))
        return 31;

    /* Monotonic timerfd relative 100ms, then 150ms sleep. */
    fdMono = sc6(85, 1, 0x800, 0, 0, 0, 0);
    if (fdMono < 0)
        return 32;
    its.it_interval.tv_sec = 0;
    its.it_interval.tv_nsec = 0;
    its.it_value.tv_sec = 0;
    its.it_value.tv_nsec = 100000000;
    if (sc6(86, fdMono, 0, (long)&its, 0, 0, 0) != 0)
        return 33;
    req.tv_sec = 0;
    req.tv_nsec = 150000000;
    if (sc6(115, 1, 0, (long)&req, 0, 0, 0) != 0)
        return 34;
    n = sc3(63, fdMono, (long)&count, 8);
    if (n != 8 || count != 1)
        return 35;

    /* Realtime timerfd relative 50ms, then 60ms sleep. */
    fdRt = sc6(85, 0, 0x800, 0, 0, 0, 0);
    if (fdRt < 0)
        return 36;
    its.it_value.tv_nsec = 50000000;
    if (sc6(86, fdRt, 0, (long)&its, 0, 0, 0) != 0)
        return 37;
    req.tv_nsec = 60000000;
    if (sc6(115, 1, 0, (long)&req, 0, 0, 0) != 0)
        return 38;
    n = sc3(63, fdRt, (long)&count, 8);
    if (n != 8 || count != 1)
        return 39;

    /* Absolute realtime timerfd at 1700000001.100000123, 100ms sleep. */
    its.it_value.tv_sec = 1700000001;
    its.it_value.tv_nsec = 100000123;
    if (sc6(86, fdRt, 1, (long)&its, 0, 0, 0) != 0)
        return 40;
    req.tv_nsec = 100000000;
    if (sc6(115, 1, 0, (long)&req, 0, 0, 0) != 0)
        return 41;
    n = sc3(63, fdRt, (long)&count, 8);
    if (n != 8 || count != 1)
        return 42;

    if (sc3(113, 0, (long)&ct, 0) != 0 ||
        !ts_is(&ct, 1700000001, 110000123))
        return 43;
    if (sc3(113, 1, (long)&ct, 0) != 0 ||
        !ts_is(&ct, 1, 110000000))
        return 44;

    if (sc3(57, fdMono, 0, 0) != 0 || sc3(57, fdRt, 0, 0) != 0)
        return 45;
    return 0;
}
