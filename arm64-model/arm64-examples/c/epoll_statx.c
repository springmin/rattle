/* SPDX-License-Identifier: Apache-2.0 */
/* Realistic freestanding static AArch64 C program exercising eventfd2,
   epoll_create1/epoll_ctl/epoll_pwait and statx in a small event loop. */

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

struct epoll_event {
    unsigned int events;
    unsigned int pad;
    unsigned long long data;
};

struct statx_ts {
    long tv_sec;
    unsigned int tv_nsec;
    int reserved;
};

struct statx_buf {
    unsigned int stx_mask;
    unsigned int stx_blksize;
    unsigned long long stx_attributes;
    unsigned int stx_nlink;
    unsigned int stx_uid;
    unsigned int stx_gid;
    unsigned short stx_mode;
    unsigned short pad0;
    unsigned long long stx_ino;
    unsigned long long stx_size;
    unsigned long long stx_blocks;
    unsigned long long stx_attr_mask;
    struct statx_ts atime, btime, ctime, mtime;
    unsigned int rdev_major, rdev_minor, dev_major, dev_minor;
    unsigned long long mnt_id;
    unsigned int dio_mem, dio_off;
    unsigned long long spare[12];
};

static const char path[] = "statx_test.bin";

long epoll_statx_main(void) {
    unsigned char data[32];
    struct statx_buf stx;
    struct epoll_event ev, out[4];
    unsigned long long value;
    long fd, efd, epfd, n, i;

    for (i = 0; i < 32; i++)
        data[i] = (unsigned char)(i + 1);

    fd = sc6(56, -100, (long)path, 2 | 0x40 | 0x200, 420, 0, 0);
    if (fd < 0)
        return 11;
    if (sc3(64, fd, (long)data, 32) != 32)
        return 12;
    if (sc3(57, fd, 0, 0) != 0)
        return 13;

    if (sc6(291, -100, (long)path, 0, 0x7ff, (long)&stx, 0) != 0)
        return 14;
    if ((stx.stx_mask & 0x7ff) != 0x7ff || stx.stx_blksize != 4096 ||
        stx.stx_nlink != 1 || stx.stx_mode != 0x81a4 ||
        stx.stx_ino != 1 || stx.stx_size != 32 || stx.stx_blocks != 1)
        return 15;

    efd = sc6(19, 0, 0x800, 0, 0, 0, 0);
    if (efd < 0)
        return 16;
    epfd = sc6(20, 0, 0, 0, 0, 0, 0);
    if (epfd < 0)
        return 17;

    ev.events = 1;
    ev.data = 0x11223344ULL;
    if (sc6(21, epfd, 1, efd, (long)&ev, 0, 0) != 0)
        return 18;
    if (sc6(21, epfd, 1, efd, (long)&ev, 0, 0) != -17)
        return 19;
    if (sc6(22, epfd, (long)out, 4, 0, 0, 8) != 0)
        return 20;

    value = 5;
    if (sc3(64, efd, (long)&value, 8) != 8)
        return 21;
    n = sc6(22, epfd, (long)out, 4, (long)-1, 0, 8);
    if (n != 1 || (out[0].events & 1) == 0 || out[0].data != 0x11223344ULL)
        return 22;
    value = 0;
    if (sc3(63, efd, (long)&value, 8) != 8 || value != 5)
        return 23;
    if (sc3(63, efd, (long)&value, 8) != -11)
        return 24;
    if (sc6(22, epfd, (long)out, 4, 0, 0, 8) != 0)
        return 25;

    ev.events = 4;
    ev.data = 0x55667788ULL;
    if (sc6(21, epfd, 3, efd, (long)&ev, 0, 0) != 0)
        return 26;
    n = sc6(22, epfd, (long)out, 4, 0, 0, 8);
    if (n != 1 || out[0].events != 4 || out[0].data != 0x55667788ULL)
        return 27;
    if (sc6(21, epfd, 2, efd, 0, 0, 0) != 0)
        return 28;
    if (sc6(22, epfd, (long)out, 4, 0, 0, 8) != 0)
        return 29;

    if (sc3(57, epfd, 0, 0) != 0 || sc3(57, efd, 0, 0) != 0)
        return 30;
    return 0;
}
