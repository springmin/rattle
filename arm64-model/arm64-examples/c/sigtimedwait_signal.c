/* SPDX-License-Identifier: Apache-2.0 */
/* Realistic freestanding static AArch64 C program exercising rt_sigpending
   and rt_sigtimedwait: blocked pending masks, immediate consumption, set
   filtering, EAGAIN, timeout-driven itimer signal delivery and infinite
   timeout advancing to the next interval-timer deadline. */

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

struct timeval {
    long tv_sec;
    long tv_usec;
};

struct itimerval {
    struct timeval it_interval;
    struct timeval it_value;
};

struct siginfo_head {
    unsigned int ssi_signo;
    unsigned int ssi_errno;
    int ssi_code;
    unsigned int ssi_pid;
    unsigned int ssi_uid;
    unsigned char pad[108];
};

long sigtimedwait_main(void) {
    struct timespec ts0, ts100, bad_ts, mono;
    struct itimerval its, cur;
    struct siginfo_head info;
    unsigned long long block = (1ULL << 14) | (1ULL << 10);
    unsigned long long mask_alrm = 1ULL << 14;
    unsigned long long mask_usr1 = 1ULL << 10;
    unsigned long long pending;
    long pid, n;

    pid = sc3(172, 0, 0, 0);
    if (pid <= 0)
        return 10;
    if (sc6(135, 0, (long)&block, 0, 8, 0, 0) != 0)
        return 11;

    ts0.tv_sec = 0;
    ts0.tv_nsec = 0;
    ts100.tv_sec = 0;
    ts100.tv_nsec = 100000000;
    bad_ts.tv_sec = 0;
    bad_ts.tv_nsec = 1000000000;

    /* Validation. */
    if (sc3(136, 0, 8, 0) != -14)
        return 12;
    if (sc3(136, (long)&pending, 4, 0) != -22)
        return 13;
    if (sc6(137, 0, (long)&info, (long)&ts0, 8, 0, 0) != -14)
        return 14;
    if (sc6(137, (long)&mask_alrm, (long)&info, (long)&ts0, 4, 0, 0) != -22)
        return 15;
    if (sc6(137, (long)&mask_alrm, (long)&info, (long)&bad_ts, 8, 0, 0) != -22)
        return 16;

    pending = ~0ULL;
    if (sc3(136, (long)&pending, 8, 0) != 0 || pending != 0)
        return 17;
    if (sc6(137, (long)&mask_alrm, (long)&info, (long)&ts0, 8, 0, 0) != -11)
        return 18;

    /* Blocked pending SIGALRM is reported by rt_sigpending and consumed. */
    if (sc3(129, pid, 14, 0) != 0)
        return 19;
    pending = 0;
    if (sc3(136, (long)&pending, 8, 0) != 0 || pending != (1ULL << 14))
        return 20;
    info.ssi_signo = 0;
    n = sc6(137, (long)&mask_alrm, (long)&info, (long)&ts0, 8, 0, 0);
    if (n != 14 || info.ssi_signo != 14)
        return 21;
    pending = ~0ULL;
    if (sc3(136, (long)&pending, 8, 0) != 0 || pending != 0)
        return 22;

    /* Signal outside wait set stays pending; EAGAIN for zero timeout. */
    if (sc3(129, pid, 10, 0) != 0)
        return 23;
    if (sc6(137, (long)&mask_alrm, (long)&info, (long)&ts0, 8, 0, 0) != -11)
        return 24;
    pending = 0;
    if (sc3(136, (long)&pending, 8, 0) != 0 || pending != (1ULL << 10))
        return 25;
    info.ssi_signo = 0;
    n = sc6(137, (long)&mask_usr1, (long)&info, (long)&ts0, 8, 0, 0);
    if (n != 10 || info.ssi_signo != 10)
        return 26;
    pending = ~0ULL;
    if (sc3(136, (long)&pending, 8, 0) != 0 || pending != 0)
        return 27;

    /* Timed wait 100ms: ITIMER_REAL fires at 50ms and is consumed. */
    its.it_interval.tv_sec = 0;
    its.it_interval.tv_usec = 0;
    its.it_value.tv_sec = 0;
    its.it_value.tv_usec = 50000;
    if (sc3(103, 0, (long)&its, 0) != 0)
        return 28;
    info.ssi_signo = 0;
    n = sc6(137, (long)&mask_alrm, (long)&info, (long)&ts100, 8, 0, 0);
    if (n != 14 || info.ssi_signo != 14)
        return 29;
    if (sc3(113, 1, (long)&mono, 0) != 0 ||
        mono.tv_sec != 0 || mono.tv_nsec != 100000000)
        return 30;
    if (sc3(102, 0, (long)&cur, 0) != 0 ||
        cur.it_interval.tv_usec != 0 || cur.it_value.tv_usec != 0)
        return 31;

    /* NULL timeout advances to next ITIMER_REAL deadline (100+30ms). */
    its.it_value.tv_usec = 30000;
    if (sc3(103, 0, (long)&its, 0) != 0)
        return 32;
    info.ssi_signo = 0;
    n = sc6(137, (long)&mask_alrm, (long)&info, 0, 8, 0, 0);
    if (n != 14 || info.ssi_signo != 14)
        return 33;
    if (sc3(113, 1, (long)&mono, 0) != 0 ||
        mono.tv_sec != 0 || mono.tv_nsec != 130000000)
        return 34;
    if (sc3(102, 0, (long)&cur, 0) != 0 ||
        cur.it_interval.tv_usec != 0 || cur.it_value.tv_usec != 0)
        return 35;
    return 0;
}
