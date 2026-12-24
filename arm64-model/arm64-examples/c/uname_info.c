/* SPDX-License-Identifier: Apache-2.0 */
/* Realistic freestanding static AArch64 C program exercising uname(160) and
   the 390-byte Linux new_utsname layout with deterministic model identity. */

static inline long sys1(long nr, long a0) {
    register long x0 asm("x0") = a0;
    register long x8 asm("x8") = nr;
    asm volatile("svc #0"
                 : "+r"(x0)
                 : "r"(x8)
                 : "memory");
    return x0;
}

struct new_utsname {
    char sysname[65];
    char nodename[65];
    char release[65];
    char version[65];
    char machine[65];
    char domainname[65];
};

_Static_assert(sizeof(struct new_utsname) == 390, "new_utsname layout");

static int field_eq(const char *field, const char *expected) {
    unsigned long i = 0;
    while (expected[i] != 0) {
        if (i >= 65 || field[i] != expected[i])
            return 0;
        ++i;
    }
    if (i >= 65 || field[i] != 0)
        return 0;
    for (unsigned long j = i + 1; j < 65; ++j) {
        if (field[j] != 0)
            return 0;
    }
    return 1;
}

struct uname_box {
    unsigned char lead[8];
    struct new_utsname uts;
    unsigned char trail[8];
};

long uname_info_main(void) {
    struct uname_box box;
    unsigned char *raw = (unsigned char *)&box;

    if (sys1(160, 0) != -14)
        return 10;

    for (unsigned long i = 0; i < sizeof(box); ++i)
        raw[i] = 0xA5;

    if (sys1(160, (long)&box.uts) != 0)
        return 11;
    if (!field_eq(box.uts.sysname, "Linux"))
        return 12;
    if (!field_eq(box.uts.nodename, "arm64-model"))
        return 13;
    if (!field_eq(box.uts.release, "6.18.0-arm64-model"))
        return 14;
    if (!field_eq(box.uts.version, "#1 SMP PREEMPT arm64-model"))
        return 15;
    if (!field_eq(box.uts.machine, "aarch64"))
        return 16;
    if (!field_eq(box.uts.domainname, "(none)"))
        return 17;

    /* Writes stay within the 390-byte struct. */
    for (unsigned long i = 0; i < sizeof(box.lead); ++i) {
        if (box.lead[i] != 0xA5)
            return 18;
    }
    for (unsigned long i = 0; i < sizeof(box.trail); ++i) {
        if (box.trail[i] != 0xA5)
            return 19;
    }

    /* A second call after dirtying the buffer restores the same identity. */
    for (unsigned long i = 0; i < sizeof(box.uts); ++i)
        raw[8 + i] = 0x3C;
    if (sys1(160, (long)&box.uts) != 0)
        return 20;
    if (!field_eq(box.uts.sysname, "Linux") ||
        !field_eq(box.uts.machine, "aarch64") ||
        !field_eq(box.uts.nodename, "arm64-model"))
        return 21;
    return 0;
}
