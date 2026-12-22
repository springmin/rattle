/* SPDX-License-Identifier: Apache-2.0 */
/* Realistic freestanding static AArch64 C program exercising rt_sigsuspend:
   temporary mask replacement, pending blocked signal delivery to a user
   handler, mask observed inside the handler, rt_sigreturn restoring the old
   mask, and returning -EINTR from the suspended syscall. */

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

struct rt_sigaction {
    unsigned long long handler;
    unsigned long long flags;
    unsigned long long restorer;
    unsigned long long mask;
};

volatile unsigned long long handler_ran = 7;
volatile unsigned long long mask_in_handler = 7;

static void sig_handler(long signo) {
    unsigned long long m = 0;
    (void)signo;
    if (sc6(135, 0, 0, (long)&m, 8, 0, 0) == 0)
        mask_in_handler = m;
    handler_ran = handler_ran + 1;
}

long sigsuspend_main(void) {
    struct rt_sigaction act;
    unsigned long long old_mask = (1ULL << 14) | (1ULL << 10);
    unsigned long long empty_mask = 0;
    unsigned long long curmask = ~0ULL;
    unsigned long long pending = ~0ULL;
    long pid;

    handler_ran = 0;
    mask_in_handler = 0;
    pid = sc3(172, 0, 0, 0);
    if (pid <= 0)
        return 10;

    act.handler = (unsigned long long)&sig_handler;
    act.flags = 0;
    act.restorer = 0;
    act.mask = 0;
    if (sc6(134, 14, (long)&act, 0, 8, 0, 0) != 0)
        return 11;
    if (sc6(135, 2, (long)&old_mask, 0, 8, 0, 0) != 0)
        return 12;

    /* Validation. */
    if (sc3(133, 0, 8, 0) != -14)
        return 13;
    if (sc3(133, (long)&empty_mask, 4, 0) != -22)
        return 14;

    /* SIGALRM is pending but blocked in the old mask. */
    if (sc3(129, pid, 14, 0) != 0)
        return 15;
    if (sc3(136, (long)&pending, 8, 0) != 0 || pending != (1ULL << 14))
        return 16;

    /* Replace mask with empty: pending SIGALRM is delivered to the handler;
       handler observes SIGALRM automatically blocked but not SIGUSR1. */
    if (sc3(133, (long)&empty_mask, 8, 0) != -4)
        return 17;
    if (handler_ran != 1)
        return 18;
    if (mask_in_handler != (1ULL << 14))
        return 19;

    /* rt_sigreturn restored the original blocked mask (SIGUSR1 | SIGALRM). */
    if (sc6(135, 0, 0, (long)&curmask, 8, 0, 0) != 0)
        return 20;
    if (curmask != old_mask)
        return 21;
    pending = ~0ULL;
    if (sc3(136, (long)&pending, 8, 0) != 0 || pending != 0)
        return 22;
    return 0;
}
