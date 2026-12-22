/* SPDX-License-Identifier: Apache-2.0 */
/* Realistic freestanding static AArch64 C program exercising umask,
   times, getrusage and sysinfo with virtual-time accounting. */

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

struct timespec {
    long tv_sec;
    long tv_nsec;
};

struct timeval {
    long tv_sec;
    long tv_usec;
};

struct rusage {
    struct timeval ru_utime;
    struct timeval ru_stime;
    long ru_maxrss;
    long ru_ixrss;
    long ru_idrss;
    long ru_isrss;
    long ru_minflt;
    long ru_majflt;
    long ru_nswap;
    long ru_inblock;
    long ru_oublock;
    long ru_msgsnd;
    long ru_msgrcv;
    long ru_nsignals;
    long ru_nvcsw;
    long ru_nivcsw;
};

struct tms {
    long tms_utime;
    long tms_stime;
    long tms_cutime;
    long tms_cstime;
};

struct sysinfo {
    long uptime;
    unsigned long loads[3];
    unsigned long totalram;
    unsigned long freeram;
    unsigned long sharedram;
    unsigned long bufferram;
    unsigned long totalswap;
    unsigned long freeswap;
    unsigned short procs;
    unsigned short pad;
    unsigned long totalhigh;
    unsigned long freehigh;
    unsigned int mem_unit;
};

_Static_assert(sizeof(struct rusage) == 144, "rusage layout");
_Static_assert(sizeof(struct tms) == 32, "tms layout");
_Static_assert(sizeof(struct sysinfo) == 112, "sysinfo layout");

static int rusage_zero(const struct rusage *ru) {
    return ru->ru_utime.tv_sec == 0 && ru->ru_utime.tv_usec == 0 &&
           ru->ru_stime.tv_sec == 0 && ru->ru_stime.tv_usec == 0 &&
           ru->ru_maxrss == 0 && ru->ru_minflt == 0 && ru->ru_majflt == 0 &&
           ru->ru_nsignals == 0 && ru->ru_nvcsw == 0 && ru->ru_nivcsw == 0;
}

long resource_info_main(void) {
    struct timespec req;
    struct tms t;
    struct rusage rus, child, thr;
    struct sysinfo si;
    long r;

    /* umask save/restore and masking to 0777. */
    if (sc3(166, 0x3F, 0, 0) != 022)
        return 10;
    if (sc3(166, 0, 0, 0) != 077)
        return 11;
    if (sc3(166, 0xFFFF, 0, 0) != 0)
        return 12;
    if (sc3(166, 022, 0, 0) != 0777)
        return 13;
    if (sc3(166, 022, 0, 0) != 022)
        return 14;

    /* Advance virtual time by 1.25s. */
    req.tv_sec = 1;
    req.tv_nsec = 250000000;
    if (sc3(101, (long)&req, 0, 0) != 0)
        return 15;

    /* times: 125 ticks at USER_HZ=100, utime only. */
    t.tms_utime = t.tms_stime = t.tms_cutime = t.tms_cstime = -1;
    r = sc3(153, (long)&t, 0, 0);
    if (r != 125 || t.tms_utime != 125 || t.tms_stime != 0 ||
        t.tms_cutime != 0 || t.tms_cstime != 0)
        return 16;
    if (sc3(153, 0, 0, 0) != 125)
        return 17;

    /* getrusage validation and RUSAGE_SELF/THREAD/CHILDREN. */
    if (sc3(165, 2, (long)&rus, 0) != -22)
        return 18;
    if (sc3(165, 0, 0, 0) != -14)
        return 19;
    if (sc3(165, 0, (long)&rus, 0) != 0)
        return 20;
    if (rus.ru_utime.tv_sec != 1 || rus.ru_utime.tv_usec != 250000 ||
        rus.ru_stime.tv_sec != 0 || rus.ru_stime.tv_usec != 0 ||
        rus.ru_maxrss != 0 || rus.ru_minflt != 0 || rus.ru_majflt != 0 ||
        rus.ru_nsignals != 0 || rus.ru_nvcsw != 0 || rus.ru_nivcsw != 0)
        return 21;
    if (sc3(165, -1, (long)&child, 0) != 0 || !rusage_zero(&child))
        return 22;
    if (sc3(165, 1, (long)&thr, 0) != 0 ||
        thr.ru_utime.tv_sec != 1 || thr.ru_utime.tv_usec != 250000 ||
        thr.ru_stime.tv_sec != 0 || thr.ru_stime.tv_usec != 0)
        return 23;

    /* sysinfo validation and deterministic fields. */
    if (sc3(179, 0, 0, 0) != -14)
        return 24;
    {
        unsigned char *raw = (unsigned char *)&si;
        for (unsigned long i = 0; i < sizeof(si); ++i)
            raw[i] = 0xAA;
    }
    if (sc3(179, (long)&si, 0, 0) != 0)
        return 25;
    if (si.uptime != 1 || si.loads[0] != 0 || si.loads[1] != 0 ||
        si.loads[2] != 0 || si.totalram != 67108864UL ||
        si.freeram != 33554432UL || si.sharedram != 0 ||
        si.bufferram != 0 || si.totalswap != 0 || si.freeswap != 0 ||
        si.procs != 1 || si.totalhigh != 0 || si.freehigh != 0 ||
        si.mem_unit != 1)
        return 26;
    {
        unsigned char *raw = (unsigned char *)&si;
        for (unsigned long i = 108; i < sizeof(si); ++i)
            if (raw[i] != 0)
                return 27;
    }
    return 0;
}
