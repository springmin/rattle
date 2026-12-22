/* SPDX-License-Identifier: Apache-2.0 */
/* Realistic freestanding static AArch64 C program exercising signalfd4 with
   rt_sigprocmask, kill, pending-signal consumption and epoll readiness. */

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

struct sfd_info {
    unsigned int ssi_signo;
    int ssi_errno;
    int ssi_code;
    unsigned int ssi_pid;
    unsigned int ssi_uid;
    int ssi_fd;
    unsigned int ssi_tid;
    unsigned int ssi_band;
    unsigned int ssi_overrun;
    unsigned int ssi_trapno;
    int ssi_status;
    int ssi_int;
    unsigned long long ssi_ptr;
    unsigned long long ssi_utime;
    unsigned long long ssi_stime;
    unsigned long long ssi_addr;
    unsigned short ssi_addr_lsb;
    unsigned short pad2;
    int ssi_syscall;
    int pad3;
    unsigned long long ssi_call_addr;
    unsigned int ssi_arch;
    unsigned char pad[28];
};

struct epoll_event {
    unsigned int events;
    unsigned int pad;
    unsigned long long data;
};

long signalfd_main(void) {
    unsigned long long mask_usr1 = 1ULL << 10;
    unsigned long long mask_term = 1ULL << 15;
    unsigned long long mask_kill = 1ULL << 9;
    unsigned long long mask_block = mask_usr1 | mask_term;
    struct sfd_info info;
    struct epoll_event ev, out[2];
    long pid, fd, epfd, n;

    if (sc6(135, 0, (long)&mask_block, 0, 8, 0, 0) != 0)
        return 10;

    /* Invalid signalfd4 arguments. */
    if (sc6(74, -1, (long)&mask_usr1, 7, 0, 0, 0) != -22)
        return 11;
    if (sc6(74, -1, (long)&mask_kill, 8, 0, 0, 0) != -22)
        return 12;
    if (sc6(74, -1, (long)&mask_usr1, 8, 1, 0, 0) != -22)
        return 13;
    if (sc6(74, 99, (long)&mask_usr1, 8, 0, 0, 0) != -9)
        return 14;

    fd = sc6(74, -1, (long)&mask_usr1, 8, 0x80800, 0, 0);
    if (fd < 0)
        return 15;
    if (sc3(63, fd, (long)&info, 128) != -11)
        return 16;
    if (sc3(63, fd, (long)&info, 64) != -22)
        return 17;
    if (sc3(64, fd, (long)&info, 128) != -22)
        return 18;

    pid = sc3(172, 0, 0, 0);
    if (pid <= 0)
        return 19;
    if (sc3(129, pid, 10, 0) != 0)
        return 20;
    n = sc3(63, fd, (long)&info, 128);
    if (n != 128 || info.ssi_signo != 10 || info.ssi_errno != 0 ||
        info.ssi_code != 0 || info.ssi_pid != (unsigned int)pid)
        return 21;
    if (sc3(63, fd, (long)&info, 128) != -11)
        return 22;

    /* Update mask to SIGTERM and consume it. */
    if (sc6(74, fd, (long)&mask_term, 8, 0, 0, 0) != fd)
        return 23;
    if (sc3(63, fd, (long)&info, 128) != -11)
        return 24;
    if (sc3(129, pid, 15, 0) != 0)
        return 25;
    if (sc3(63, fd, (long)&info, 128) != 128 || info.ssi_signo != 15)
        return 26;

    /* signalfd readiness through epoll. */
    if (sc6(74, fd, (long)&mask_usr1, 8, 0, 0, 0) != fd)
        return 27;
    epfd = sc6(20, 0, 0, 0, 0, 0, 0);
    if (epfd < 0)
        return 28;
    ev.events = 1;
    ev.data = 0x55AA;
    if (sc6(21, epfd, 1, fd, (long)&ev, 0, 0) != 0)
        return 29;
    if (sc3(129, pid, 10, 0) != 0)
        return 30;
    n = sc6(22, epfd, (long)out, 2, 0, 0, 8);
    if (n != 1 || out[0].events != 1 || out[0].data != 0x55AA)
        return 31;
    if (sc3(63, fd, (long)&info, 128) != 128 || info.ssi_signo != 10)
        return 32;
    if (sc6(22, epfd, (long)out, 2, 0, 0, 8) != 0)
        return 33;

    if (sc3(57, epfd, 0, 0) != 0 || sc3(57, fd, 0, 0) != 0)
        return 34;
    return 0;
}
