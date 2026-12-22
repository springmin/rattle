/* SPDX-License-Identifier: Apache-2.0 */
/* Realistic freestanding static AArch64 C program exercising ppoll and
   pselect6 with pipes, invalid/negative descriptors, fd_set bitmaps, timerfd
   readiness and virtual-time timeouts integrated with clock_gettime. */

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

struct pollfd {
    int fd;
    short events;
    short revents;
};

struct fdset {
    unsigned char bits[128];
};

struct pselect_sigarg {
    unsigned long long ss;
    unsigned long long ss_len;
};

static const unsigned char fdset_bit_table[8] = {
    1, 2, 4, 8, 16, 32, 64, 128
};

static void fdset_zero(struct fdset *s) {
    for (int i = 0; i < 128; ++i)
        s->bits[i] = 0;
}

static void fdset_set(struct fdset *s, int fd) {
    int idx = fd / 8;
    s->bits[idx] = (unsigned char)(s->bits[idx] | fdset_bit_table[fd % 8]);
}

static int fdset_has(const struct fdset *s, int fd) {
    return (s->bits[fd / 8] & fdset_bit_table[fd % 8]) != 0;
}

static int ts_is(const struct timespec *t, long sec, long nsec) {
    return t->tv_sec == sec && t->tv_nsec == nsec;
}

long poll_select_main(void) {
    int fds[2];
    struct pollfd pfds[4];
    struct timespec ts, req, bad_req;
    struct itimerspec its;
    struct fdset rfds, wfds;
    struct pselect_sigarg sigarg;
    unsigned long long count;
    char byte = 0x5A;
    long tfd, fd, n;

    if (sc3(59, (long)fds, 0, 0) != 0)
        return 10;
    if (fds[0] < 0 || fds[1] < 0)
        return 11;

    /* ppoll validation. */
    pfds[0].fd = fds[0];
    pfds[0].events = 1;
    if (sc6(73, 0, 1, (long)&ts, 0, 8, 0) != -14)
        return 12;
    bad_req.tv_sec = 0;
    bad_req.tv_nsec = 1000000000;
    if (sc6(73, (long)pfds, 1, (long)&bad_req, 0, 8, 0) != -22)
        return 13;
    if (sc6(73, (long)pfds, 1, (long)&ts, 1, 4, 0) != -22)
        return 14;

    /* ppoll: ready write end, POLLNVAL invalid fd, ignored negative fd. */
    pfds[0].fd = fds[0];
    pfds[0].events = 1;
    pfds[0].revents = 0;
    pfds[1].fd = 99;
    pfds[1].events = 1;
    pfds[1].revents = 0;
    pfds[2].fd = -1;
    pfds[2].events = 1;
    pfds[2].revents = 0;
    pfds[3].fd = fds[1];
    pfds[3].events = 4;
    pfds[3].revents = 0;
    ts.tv_sec = 0;
    ts.tv_nsec = 0;
    n = sc6(73, (long)pfds, 4, (long)&ts, 0, 8, 0);
    if (n != 2 || pfds[0].revents != 0 || pfds[1].revents != 32 ||
        pfds[2].revents != 0 || pfds[3].revents != 4)
        return 15;

    /* Write one byte: read end becomes POLLIN too. */
    if (sc3(64, fds[1], (long)&byte, 1) != 1)
        return 16;
    pfds[0].fd = fds[0];
    pfds[0].events = 1;
    pfds[0].revents = 0;
    pfds[1].fd = fds[1];
    pfds[1].events = 4;
    pfds[1].revents = 0;
    n = sc6(73, (long)pfds, 2, (long)&ts, 0, 8, 0);
    if (n != 2 || pfds[0].revents != 1 || pfds[1].revents != 4)
        return 17;

    /* pselect6: both ends ready, then drain and check write-only readiness. */
    fdset_zero(&rfds);
    fdset_zero(&wfds);
    fdset_set(&rfds, fds[0]);
    fdset_set(&wfds, fds[1]);
    n = sc6(72, 5, (long)&rfds, (long)&wfds, 0, (long)&ts, 0);
    if (n != 2 || !fdset_has(&rfds, fds[0]) || fdset_has(&rfds, fds[1]) ||
        !fdset_has(&wfds, fds[1]))
        return 18;
    if (sc3(63, fds[0], (long)&byte, 1) != 1 || byte != 0x5A)
        return 19;
    fdset_zero(&rfds);
    fdset_zero(&wfds);
    fdset_set(&rfds, fds[0]);
    fdset_set(&wfds, fds[1]);
    n = sc6(72, 5, (long)&rfds, (long)&wfds, 0, (long)&ts, 0);
    if (n != 1 || fdset_has(&rfds, fds[0]) || !fdset_has(&wfds, fds[1]))
        return 20;

    /* Invalid fd in pselect read set returns EBADF. */
    fdset_zero(&rfds);
    fdset_set(&rfds, 99);
    if (sc6(72, 100, (long)&rfds, 0, 0, (long)&ts, 0) != -9)
        return 21;

    /* timerfd + ppoll timeout and pselect6 timeout advance virtual time. */
    tfd = sc6(85, 1, 0x800, 0, 0, 0, 0);
    if (tfd < 0)
        return 22;
    its.it_interval.tv_sec = 0;
    its.it_interval.tv_nsec = 0;
    its.it_value.tv_sec = 0;
    its.it_value.tv_nsec = 50000000;
    if (sc6(86, tfd, 0, (long)&its, 0, 0, 0) != 0)
        return 23;
    pfds[0].fd = tfd;
    pfds[0].events = 1;
    pfds[0].revents = 0;
    req.tv_sec = 0;
    req.tv_nsec = 100000000;
    n = sc6(73, (long)pfds, 1, (long)&req, 0, 8, 0);
    if (n != 1 || pfds[0].revents != 1)
        return 24;
    n = sc3(63, tfd, (long)&count, 8);
    if (n != 8 || count != 1)
        return 25;
    if (sc3(113, 1, (long)&ts, 0) != 0 || !ts_is(&ts, 0, 100000000))
        return 26;

    /* ppoll with nfds=0 sleeps via timeout. */
    n = sc6(73, 0, 0, (long)&req, 0, 0, 0);
    if (n != 0)
        return 27;
    if (sc3(113, 1, (long)&ts, 0) != 0 || !ts_is(&ts, 0, 200000000))
        return 28;

    /* Arm timer again and observe readiness through pselect6 timeout. */
    its.it_value.tv_nsec = 50000000;
    if (sc6(86, tfd, 0, (long)&its, 0, 0, 0) != 0)
        return 29;
    fdset_zero(&rfds);
    fdset_set(&rfds, tfd);
    n = sc6(72, tfd + 1, (long)&rfds, 0, 0, (long)&req, 0);
    if (n != 1 || !fdset_has(&rfds, tfd))
        return 30;
    n = sc3(63, tfd, (long)&count, 8);
    if (n != 8 || count != 1)
        return 31;
    if (sc3(113, 1, (long)&ts, 0) != 0 || !ts_is(&ts, 0, 300000000))
        return 32;

    /* pselect6 with nfds=0 sleeps via timeout. */
    n = sc6(72, 0, 0, 0, 0, (long)&req, 0);
    if (n != 0)
        return 33;
    if (sc3(113, 1, (long)&ts, 0) != 0 || !ts_is(&ts, 0, 400000000))
        return 34;

    /* Validation: oversized fd_set count, bad sigmask length, bad timeout. */
    if (sc6(72, 1025, 0, 0, 0, (long)&ts, 0) != -22)
        return 35;
    sigarg.ss = 0;
    sigarg.ss_len = 4;
    if (sc6(72, 5, 0, 0, 0, (long)&ts, (long)&sigarg) != -22)
        return 36;
    if (sc6(72, 5, 0, 0, 0, (long)&bad_req, 0) != -22)
        return 37;

    if (sc3(57, tfd, 0, 0) != 0 || sc3(57, fds[0], 0, 0) != 0 ||
        sc3(57, fds[1], 0, 0) != 0)
        return 38;
    return 0;
}
