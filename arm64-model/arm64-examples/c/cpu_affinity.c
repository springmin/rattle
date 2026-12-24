/* SPDX-License-Identifier: Apache-2.0 */
/* Realistic freestanding static AArch64 C program exercising CPU affinity
   and locality syscalls: sched_getaffinity(123), sched_setaffinity(122),
   sched_yield(124) and getcpu(168). */

static inline long sys3(long nr, long a0, long a1, long a2) {
    register long x0 asm("x0") = a0;
    register long x1 asm("x1") = a1;
    register long x2 asm("x2") = a2;
    register long x8 asm("x8") = nr;
    asm volatile("svc #0"
                 : "+r"(x0)
                 : "r"(x1), "r"(x2), "r"(x8)
                 : "memory");
    return x0;
}

struct getcpu_result {
    unsigned int cpu;
    unsigned int guard;
    unsigned int node;
};

long cpu_affinity_main(void) {
    unsigned char buf[128];
    unsigned int cpu = 0xFFFFFFFFu;
    unsigned int node = 0xFFFFFFFFu;
    unsigned int only_node = 0xFFFFFFFFu;
    struct getcpu_result gc = {0xFFFFFFFFu, 0x12345678u, 0xFFFFFFFFu};
    unsigned long one = 1;
    unsigned long three = 3;
    unsigned long zero = 0;

    /* getcpu accepts NULL pointers and writes CPU/node 0 for the model. */
    if (sys3(168, 0, 0, 0) != 0)
        return 10;
    if (sys3(168, (long)&cpu, (long)&node, 0) != 0)
        return 11;
    if (cpu != 0 || node != 0)
        return 12;
    if (sys3(168, (long)&gc.cpu, (long)&gc.node, 0) != 0)
        return 13;
    if (gc.cpu != 0 || gc.node != 0 || gc.guard != 0x12345678u)
        return 14;
    if (sys3(168, 0, (long)&only_node, 0) != 0 || only_node != 0)
        return 15;
    if (sys3(168, (long)&cpu, 0, 0) != 0 || cpu != 0)
        return 16;

    /* sched_getaffinity raw ABI: returns cpumask size (8) and writes only
       the active CPU bit into the first 8-byte word, leaving rest intact. */
    for (unsigned long i = 0; i < sizeof(buf); ++i)
        buf[i] = 0xA5;
    if (sys3(123, 0, 128, (long)buf) != 8)
        return 20;
    if (buf[0] != 1)
        return 21;
    for (unsigned long i = 1; i < 8; ++i) {
        if (buf[i] != 0)
            return 22;
    }
    for (unsigned long i = 8; i < sizeof(buf); ++i) {
        if (buf[i] != 0xA5)
            return 23;
    }
    if (sys3(123, 0, 4, (long)buf) != -22)
        return 24;
    if (sys3(123, 0, 12, (long)buf) != -22)
        return 25;
    if (sys3(123, 0, 128, 0) != -14)
        return 26;
    if (sys3(123, 999999, 128, (long)buf) != -3)
        return 27;

    /* sched_setaffinity validation, mask persistence and active CPU mask. */
    if (sys3(122, 0, 4, (long)&one) != -22)
        return 30;
    if (sys3(122, 0, 128, 0) != -14)
        return 31;
    if (sys3(122, 999999, 128, (long)&one) != -3)
        return 32;
    if (sys3(122, 0, 128, (long)&zero) != -22)
        return 33;
    if (sys3(122, 0, 128, (long)&one) != 0)
        return 34;
    if (sys3(122, 0, 128, (long)&three) != 0)
        return 35;
    for (unsigned long i = 0; i < sizeof(buf); ++i)
        buf[i] = 0x5A;
    if (sys3(123, 0, 128, (long)buf) != 8)
        return 36;
    if ((buf[0] & 1) != 1)
        return 37;
    for (unsigned long i = 1; i < 8; ++i) {
        if (buf[i] != 0)
            return 38;
    }

    if (sys3(124, 0, 0, 0) != 0)
        return 40;
    return 0;
}
