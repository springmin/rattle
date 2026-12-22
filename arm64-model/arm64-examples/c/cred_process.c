/* SPDX-License-Identifier: Apache-2.0 */
/* Realistic freestanding static AArch64 C program exercising process
   credentials: setresuid/getresuid, setreuid, setuid, setresgid/getresgid,
   setregid, setgid, setfsuid/setfsgid, and getgroups/setgroups privilege rules. */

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

long cred_process_main(void) {
    unsigned int r, e, s;
    unsigned int gr[3] = {10, 20, 30};
    unsigned int gout[3] = {0, 0, 0};

    if (sc3(174, 0, 0, 0) != 0 || sc3(175, 0, 0, 0) != 0 ||
        sc3(176, 0, 0, 0) != 0 || sc3(177, 0, 0, 0) != 0)
        return 10;

    /* Privileged split real/effective/saved UIDs. */
    if (sc3(147, 1000, 1001, 0) != 0)
        return 11;
    if (sc3(174, 0, 0, 0) != 1000 || sc3(175, 0, 0, 0) != 1001)
        return 12;
    r = e = s = ~0u;
    if (sc3(148, (long)&r, (long)&e, (long)&s) != 0 ||
        r != 1000 || e != 1001 || s != 0)
        return 13;
    if (sc3(148, (long)&r, 0, (long)&s) != -14)
        return 14;

    /* Unprivileged operations restricted to real/effective/saved sets. */
    if (sc3(146, 2000, 0, 0) != -1)
        return 15;
    if (sc3(147, 1000, 1001, 2000) != -1)
        return 16;
    if (sc3(159, 0, 0, 0) != -1)
        return 17;
    if (sc3(145, 1000, 0, 0) != 0)
        return 18;
    if (sc3(174, 0, 0, 0) != 1000 || sc3(175, 0, 0, 0) != 0)
        return 19;
    if (sc3(147, 0, 0, 0) != 0)
        return 20;
    if (sc3(174, 0, 0, 0) != 0 || sc3(175, 0, 0, 0) != 0)
        return 21;

    /* Filesystem UID/GID return the previous value. */
    if (sc3(151, 1234, 0, 0) != 0 || sc3(151, 0, 0, 0) != 1234)
        return 22;
    if (sc3(152, 4321, 0, 0) != 0 || sc3(152, 0, 0, 0) != 4321)
        return 23;

    /* GID equivalent and unprivileged rejection after dropping euid. */
    if (sc3(149, 2000, 2001, 0) != 0)
        return 24;
    if (sc3(176, 0, 0, 0) != 2000 || sc3(177, 0, 0, 0) != 2001)
        return 25;
    r = e = s = ~0u;
    if (sc3(150, (long)&r, (long)&e, (long)&s) != 0 ||
        r != 2000 || e != 2001 || s != 0)
        return 26;
    if (sc3(147, 1000, 1001, 0) != 0 || sc3(144, 3000, 0, 0) != -1)
        return 27;
    if (sc3(145, 1000, 0, 0) != 0 || sc3(147, 0, 0, 0) != 0)
        return 28;
    if (sc3(143, 2000, 0, 0) != 0)
        return 29;
    if (sc3(176, 0, 0, 0) != 2000 || sc3(177, 0, 0, 0) != 0)
        return 30;
    if (sc3(149, 0, 0, 0) != 0 || sc3(176, 0, 0, 0) != 0 ||
        sc3(177, 0, 0, 0) != 0)
        return 31;

    /* Supplementary groups while effective UID is root. */
    if (sc3(159, 1, 0, 0) != -14)
        return 32;
    if (sc3(159, 3, (long)gr, 0) != 0)
        return 33;
    if (sc3(158, 0, 0, 0) != 3)
        return 34;
    if (sc3(158, 2, (long)gout, 0) != -22)
        return 35;
    if (sc3(158, 3, (long)gout, 0) != 3 ||
        gout[0] != 10 || gout[1] != 20 || gout[2] != 30)
        return 36;
    if (sc3(159, 65537, 0, 0) != -22)
        return 37;
    if (sc3(159, 0, 0, 0) != 0 || sc3(158, 0, 0, 0) != 0)
        return 38;
    if (sc3(159, 3, (long)gr, 0) != 0)
        return 39;

    /* Final privileged setgid then setuid collapse all IDs. */
    if (sc3(144, 600, 0, 0) != 0 || sc3(146, 500, 0, 0) != 0)
        return 40;
    if (sc3(174, 0, 0, 0) != 500 || sc3(175, 0, 0, 0) != 500 ||
        sc3(176, 0, 0, 0) != 600 || sc3(177, 0, 0, 0) != 600)
        return 41;
    return 0;
}
