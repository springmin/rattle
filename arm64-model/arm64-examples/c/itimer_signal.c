/* SPDX-License-Identifier: Apache-2.0 */
/* Realistic freestanding static AArch64 C program exercising nanosleep,
   getitimer/setitimer (REAL/VIRTUAL/PROF), old-value reporting, periodic
   expiration, signal delivery via blocked pending signals + signalfd, and
   integration with ppoll/clock_nanosleep virtual time advancement. */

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

struct timeval {
    long tv_sec;
    long tv_usec;
};

struct itimerval {
    struct timeval it_interval;
    struct timeval it_value;
};

struct timespec {
    long tv_sec;
    long tv_nsec;
};

struct sfd_head {
    unsigned int ssi_signo;
    unsigned int ssi_errno;
    int ssi_code;
    unsigned int ssi_pid;
    unsigned char pad[112];
};

static int itv_is(const struct itimerval *v, long isec, long iusec,
                  long vsec, long vusec) {
    return v->it_interval.tv_sec == isec && v->it_interval.tv_usec == iusec &&
           v->it_value.tv_sec == vsec && v->it_value.tv_usec == vusec;
}

long itimer_main(void) {
    struct itimerval its, old, cur;
    struct timespec req, rem, bad_req, mono;
    struct sfd_head info;
    unsigned long long block = (1ULL << 14) | (1ULL << 26) | (1ULL << 27);
    long sfd, n;

    if (sc6(135, 0, (long)&block, 0, 8, 0, 0) != 0)
        return 10;
    sfd = sc6(74, -1, (long)&block, 8, 0x800, 0, 0);
    if (sfd < 0)
        return 11;

    /* Validation. */
    if (sc3(102, 3, (long)&cur, 0) != -22)
        return 12;
    if (sc3(102, 0, 0, 0) != -14)
        return 13;
    if (sc3(103, 3, (long)&its, 0) != -22)
        return 14;
    if (sc3(103, 0, 0, 0) != -14)
        return 15;
    its.it_interval.tv_sec = 0;
    its.it_interval.tv_usec = 0;
    its.it_value.tv_sec = 0;
    its.it_value.tv_usec = 1000000;
    if (sc3(103, 0, (long)&its, 0) != -22)
        return 16;
    if (sc3(101, 0, 0, 0) != -14)
        return 17;
    bad_req.tv_sec = 0;
    bad_req.tv_nsec = 1000000000;
    if (sc3(101, (long)&bad_req, 0, 0) != -22)
        return 18;

    if (sc3(102, 0, (long)&cur, 0) != 0 || !itv_is(&cur, 0, 0, 0, 0))
        return 19;

    /* One-shot ITIMER_REAL 100ms; nanosleep 150ms fires SIGALRM. */
    its.it_interval.tv_sec = 0;
    its.it_interval.tv_usec = 0;
    its.it_value.tv_sec = 0;
    its.it_value.tv_usec = 100000;
    if (sc3(103, 0, (long)&its, (long)&old) != 0 || !itv_is(&old, 0, 0, 0, 0))
        return 20;
    if (sc3(102, 0, (long)&cur, 0) != 0 || !itv_is(&cur, 0, 0, 0, 100000))
        return 21;
    req.tv_sec = 0;
    req.tv_nsec = 150000000;
    rem.tv_sec = 9;
    rem.tv_nsec = 9;
    if (sc3(101, (long)&req, (long)&rem, 0) != 0 ||
        rem.tv_sec != 0 || rem.tv_nsec != 0)
        return 22;
    if (sc3(102, 0, (long)&cur, 0) != 0 || !itv_is(&cur, 0, 0, 0, 0))
        return 23;
    n = sc3(63, sfd, (long)&info, 128);
    if (n != 128 || info.ssi_signo != 14)
        return 24;
    if (sc3(63, sfd, (long)&info, 128) != -11)
        return 25;

    /* Periodic REAL: interval 50ms, value 20ms; 130ms sleep crosses 3 expiries. */
    its.it_interval.tv_sec = 0;
    its.it_interval.tv_usec = 50000;
    its.it_value.tv_sec = 0;
    its.it_value.tv_usec = 20000;
    if (sc3(103, 0, (long)&its, (long)&old) != 0)
        return 26;
    if (sc3(102, 0, (long)&cur, 0) != 0 || !itv_is(&cur, 0, 50000, 0, 20000))
        return 27;
    req.tv_nsec = 130000000;
    if (sc3(101, (long)&req, 0, 0) != 0)
        return 28;
    if (sc3(102, 0, (long)&cur, 0) != 0 || !itv_is(&cur, 0, 50000, 0, 40000))
        return 29;
    n = sc3(63, sfd, (long)&info, 128);
    if (n != 128 || info.ssi_signo != 14)
        return 30;
    /* Disarm and report the old periodic interval/remaining. */
    its.it_interval.tv_usec = 0;
    its.it_value.tv_usec = 0;
    if (sc3(103, 0, (long)&its, (long)&old) != 0 ||
        !itv_is(&old, 0, 50000, 0, 40000))
        return 31;
    if (sc3(102, 0, (long)&cur, 0) != 0 || !itv_is(&cur, 0, 0, 0, 0))
        return 32;

    /* ITIMER_VIRTUAL 40ms with 50ms sleep raises SIGVTALRM. */
    its.it_value.tv_usec = 40000;
    if (sc3(103, 1, (long)&its, 0) != 0)
        return 33;
    req.tv_nsec = 50000000;
    if (sc3(101, (long)&req, 0, 0) != 0)
        return 34;
    if (sc3(102, 1, (long)&cur, 0) != 0 || !itv_is(&cur, 0, 0, 0, 0))
        return 35;
    n = sc3(63, sfd, (long)&info, 128);
    if (n != 128 || info.ssi_signo != 26)
        return 36;

    /* ITIMER_PROF 30ms with 30ms sleep raises SIGPROF. */
    its.it_value.tv_usec = 30000;
    if (sc3(103, 2, (long)&its, 0) != 0)
        return 37;
    req.tv_nsec = 30000000;
    if (sc3(101, (long)&req, 0, 0) != 0)
        return 38;
    if (sc3(102, 2, (long)&cur, 0) != 0 || !itv_is(&cur, 0, 0, 0, 0))
        return 39;
    n = sc3(63, sfd, (long)&info, 128);
    if (n != 128 || info.ssi_signo != 27)
        return 40;
    if (sc3(63, sfd, (long)&info, 128) != -11)
        return 41;

    /* ppoll timeout 50ms fires short REAL 30ms timer. */
    its.it_value.tv_usec = 30000;
    if (sc3(103, 0, (long)&its, 0) != 0)
        return 42;
    req.tv_sec = 0;
    req.tv_nsec = 50000000;
    if (sc6(73, 0, 0, (long)&req, 0, 0, 0) != 0)
        return 43;
    if (sc3(102, 0, (long)&cur, 0) != 0 || !itv_is(&cur, 0, 0, 0, 0))
        return 44;
    n = sc3(63, sfd, (long)&info, 128);
    if (n != 128 || info.ssi_signo != 14)
        return 45;

    /* clock_nanosleep 40ms fires short PROF 25ms timer. */
    its.it_value.tv_usec = 25000;
    if (sc3(103, 2, (long)&its, 0) != 0)
        return 46;
    req.tv_nsec = 40000000;
    if (sc6(115, 1, 0, (long)&req, 0, 0, 0) != 0)
        return 47;
    if (sc3(102, 2, (long)&cur, 0) != 0 || !itv_is(&cur, 0, 0, 0, 0))
        return 48;
    n = sc3(63, sfd, (long)&info, 128);
    if (n != 128 || info.ssi_signo != 27)
        return 49;

    /* Total elapsed virtual time: 150+130+50+30+50+40 = 450ms. */
    if (sc3(113, 1, (long)&mono, 0) != 0 ||
        mono.tv_sec != 0 || mono.tv_nsec != 450000000)
        return 50;
    if (sc3(57, sfd, 0, 0) != 0)
        return 51;
    return 0;
}
