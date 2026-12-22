/* SPDX-License-Identifier: Apache-2.0 */
/* Realistic freestanding static AArch64 C program exercising timerfd_create,
   timerfd_settime, timerfd_gettime, periodic/absolute timers, epoll_pwait
   timeout-driven virtual time, blocking reads and fcntl flags. */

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

struct epoll_event {
    unsigned int events;
    unsigned int pad;
    unsigned long long data;
};

static int spec_zero(const struct timespec *ts) {
    return ts->tv_sec == 0 && ts->tv_nsec == 0;
}

long timerfd_main(void) {
    struct itimerspec its, old, cur;
    struct epoll_event ev, out[2];
    unsigned long long count;
    long fd, fd2, epfd, n;

    /* Validation before creating any timerfd. */
    if (sc6(85, 2, 0, 0, 0, 0, 0) != -22)
        return 10;
    if (sc6(85, 1, 2, 0, 0, 0, 0) != -22)
        return 11;
    if (sc3(86, 99, 0, 0) != -9)
        return 12;
    if (sc3(87, 99, (long)&cur, 0) != -9)
        return 13;

    fd = sc6(85, 1, 0x80800, 0, 0, 0, 0);
    if (fd < 0)
        return 14;

    if (sc6(86, fd, 2, (long)&its, 0, 0, 0) != -22)
        return 15;
    if (sc6(86, fd, 0, 0, 0, 0, 0) != -14)
        return 16;
    its.it_interval.tv_sec = 0;
    its.it_interval.tv_nsec = 0;
    its.it_value.tv_sec = 0;
    its.it_value.tv_nsec = 1000000000;
    if (sc6(86, fd, 0, (long)&its, 0, 0, 0) != -22)
        return 17;
    if (sc3(87, fd, 0, 0) != -14)
        return 18;
    if (sc3(64, fd, (long)&cur, 8) != -22)
        return 19;
    if (sc3(63, fd, (long)&count, 4) != -22)
        return 20;
    if (sc3(63, fd, (long)&count, 8) != -11)
        return 21;

    if (sc3(25, fd, 3, 0) != 0x800)
        return 22;
    if (sc3(25, fd, 4, 0) != 0)
        return 23;
    if (sc3(25, fd, 3, 0) != 0)
        return 24;
    if (sc3(25, fd, 4, 0x800) != 0)
        return 25;

    /* One-shot relative 100ms timer. */
    its.it_interval.tv_sec = 0;
    its.it_interval.tv_nsec = 0;
    its.it_value.tv_sec = 0;
    its.it_value.tv_nsec = 100000000;
    if (sc6(86, fd, 0, (long)&its, (long)&old, 0, 0) != 0)
        return 26;
    if (!spec_zero(&old.it_interval) || !spec_zero(&old.it_value))
        return 27;
    if (sc3(87, fd, (long)&cur, 0) != 0)
        return 28;
    if (!spec_zero(&cur.it_interval) || cur.it_value.tv_sec != 0 ||
        cur.it_value.tv_nsec != 100000000)
        return 29;

    epfd = sc3(20, 0, 0, 0);
    if (epfd < 0)
        return 30;
    ev.events = 1;
    ev.pad = 0;
    ev.data = 0x1234;
    if (sc6(21, epfd, 1, fd, (long)&ev, 0, 0) != 0)
        return 31;
    if (sc6(22, epfd, (long)out, 4, 0, 0, 8) != 0)
        return 32;
    if (sc6(22, epfd, (long)out, 4, 50, 0, 8) != 0)
        return 33;
    if (sc3(87, fd, (long)&cur, 0) != 0 || cur.it_value.tv_sec != 0 ||
        cur.it_value.tv_nsec != 50000000)
        return 34;
    n = sc6(22, epfd, (long)out, 4, 60, 0, 8);
    if (n != 1 || out[0].events != 1 || out[0].data != 0x1234)
        return 35;
    n = sc3(63, fd, (long)&count, 8);
    if (n != 8 || count != 1)
        return 36;
    if (sc3(63, fd, (long)&count, 8) != -11)
        return 37;
    if (sc3(87, fd, (long)&cur, 0) != 0 ||
        !spec_zero(&cur.it_interval) || !spec_zero(&cur.it_value))
        return 38;

    /* Periodic timer: 25ms initial, 50ms interval, 100ms epoll wait. */
    its.it_interval.tv_nsec = 50000000;
    its.it_value.tv_nsec = 25000000;
    if (sc6(86, fd, 0, (long)&its, (long)&old, 0, 0) != 0)
        return 39;
    if (!spec_zero(&old.it_interval) || !spec_zero(&old.it_value))
        return 40;
    if (sc6(22, epfd, (long)out, 4, 100, 0, 8) != 1)
        return 41;
    n = sc3(63, fd, (long)&count, 8);
    if (n != 8 || count != 2)
        return 42;
    if (sc3(87, fd, (long)&cur, 0) != 0 ||
        cur.it_interval.tv_sec != 0 || cur.it_interval.tv_nsec != 50000000 ||
        cur.it_value.tv_sec != 0 || cur.it_value.tv_nsec != 25000000)
        return 43;

    /* Absolute monotonic deadline at 300ms (current virtual time 210ms). */
    its.it_interval.tv_nsec = 0;
    its.it_value.tv_sec = 0;
    its.it_value.tv_nsec = 300000000;
    if (sc6(86, fd, 1, (long)&its, (long)&old, 0, 0) != 0)
        return 44;
    if (old.it_interval.tv_nsec != 50000000 || old.it_value.tv_nsec != 25000000)
        return 45;
    if (sc3(87, fd, (long)&cur, 0) != 0 ||
        !spec_zero(&cur.it_interval) || cur.it_value.tv_sec != 0 ||
        cur.it_value.tv_nsec != 90000000)
        return 46;
    if (sc6(22, epfd, (long)out, 4, 95, 0, 8) != 1)
        return 47;
    n = sc3(63, fd, (long)&count, 8);
    if (n != 8 || count != 1)
        return 48;

    /* Blocking timerfd read advances virtual time to the deadline. */
    fd2 = sc6(85, 1, 0, 0, 0, 0, 0);
    if (fd2 < 0)
        return 49;
    its.it_interval.tv_nsec = 0;
    its.it_value.tv_nsec = 40000000;
    if (sc6(86, fd2, 0, (long)&its, 0, 0, 0) != 0)
        return 50;
    n = sc3(63, fd2, (long)&count, 8);
    if (n != 8 || count != 1)
        return 51;
    if (sc3(87, fd2, (long)&cur, 0) != 0 ||
        !spec_zero(&cur.it_interval) || !spec_zero(&cur.it_value))
        return 52;

    /* Disarm and inspect. */
    its.it_interval.tv_nsec = 0;
    its.it_value.tv_nsec = 0;
    if (sc6(86, fd, 0, (long)&its, 0, 0, 0) != 0)
        return 53;
    if (sc3(87, fd, (long)&cur, 0) != 0 ||
        !spec_zero(&cur.it_interval) || !spec_zero(&cur.it_value))
        return 54;

    if (sc3(57, fd2, 0, 0) != 0 || sc3(57, fd, 0, 0) != 0 ||
        sc3(57, epfd, 0, 0) != 0)
        return 55;
    return 0;
}
