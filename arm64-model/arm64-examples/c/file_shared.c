/* SPDX-License-Identifier: Apache-2.0 */
/* Realistic freestanding AArch64 static program exercising regular files,
   read/write/lseek, MAP_SHARED coherence/writeback and MAP_PRIVATE semantics. */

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

static const char path[] = "shared_map.bin";

long file_shared_main(void) {
    unsigned char wbuf[64];
    unsigned char rbuf[64];
    long fd, p, pos, n, i;

    for (i = 0; i < 64; i++)
        wbuf[i] = (unsigned char)((i * 7 + 3) & 0xff);

    fd = sc6(56, -100, (long)path, 2 | 0x40 | 0x200, 420, 0, 0);
    if (fd < 0)
        return 11;
    n = sc3(64, fd, (long)wbuf, 64);
    if (n != 64)
        return 12;
    pos = sc3(62, fd, 0, 0);
    if (pos != 0)
        return 13;

    p = sc6(222, 0, 64, 3, 1, fd, 0);
    if (p <= 0)
        return 14;
    {
        volatile unsigned char *m = (volatile unsigned char *)p;
        for (i = 0; i < 64; i++)
            if (m[i] != wbuf[i])
                return 15;
        m[0] = 0x41;
        m[1] = 0x42;
        m[17] = 0x5a;
        m[63] = 0x7e;
    }

    /* MAP_SHARED changes are visible through the file descriptor. */
    pos = sc3(62, fd, 0, 0);
    if (pos != 0)
        return 16;
    n = sc3(63, fd, (long)rbuf, 64);
    if (n != 64)
        return 17;
    if (rbuf[0] != 0x41 || rbuf[1] != 0x42 || rbuf[17] != 0x5a ||
        rbuf[63] != 0x7e)
        return 18;

    {
        volatile unsigned char *m = (volatile unsigned char *)p;
        m[2] = 0x43;
        m[32] = 0x44;
    }
    n = sc3(215, p, 64, 0);
    if (n != 0)
        return 19;
    pos = sc3(62, fd, 0, 0);
    if (pos != 0)
        return 20;
    n = sc3(63, fd, (long)rbuf, 64);
    if (n != 64)
        return 21;
    if (rbuf[2] != 0x43 || rbuf[32] != 0x44 || rbuf[0] != 0x41)
        return 22;

    /* MAP_PRIVATE modifications are not written back on munmap. */
    p = sc6(222, 0, 64, 3, 2, fd, 0);
    if (p <= 0)
        return 23;
    ((volatile unsigned char *)p)[0] = 0x99;
    n = sc3(215, p, 64, 0);
    if (n != 0)
        return 24;
    pos = sc3(62, fd, 0, 0);
    if (pos != 0)
        return 25;
    n = sc3(63, fd, (long)rbuf, 64);
    if (n != 64)
        return 26;
    if (rbuf[0] != 0x41 || rbuf[1] != 0x42)
        return 27;

    n = sc3(57, fd, 0, 0);
    if (n != 0)
        return 28;
    return 0;
}
