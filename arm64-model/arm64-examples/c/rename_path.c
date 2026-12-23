/* SPDX-License-Identifier: Apache-2.0 */
/* Realistic freestanding static AArch64 C program exercising renameat and
   renameat2: files, symlink moves, directory subtree moves with open-fd path
   persistence, RENAME_NOREPLACE, RENAME_EXCHANGE, type/empty checks and errors. */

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

static long sc4(long nr, long a0, long a1, long a2, long a3) {
    return sys6(nr, a0, a1, a2, a3, 0, 0);
}

static long sc5(long nr, long a0, long a1, long a2, long a3, long a4) {
    return sys6(nr, a0, a1, a2, a3, a4, 0);
}

static const char p_a[] = "a.txt";
static const char p_b[] = "b.txt";
static const char p_x[] = "x";
static const char p_y[] = "y";
static const char p_dir[] = "dir";
static const char p_moved[] = "moved";
static const char p_dirf[] = "dir/f";
static const char p_imovedf[] = "moved/f";
static const char p_dirsub[] = "dir/sub";
static const char p_movedsub[] = "moved/sub";
static const char p_movedsubloop[] = "moved/sub/loop";
static const char p_full[] = "full";
static const char p_fullz[] = "full/z";
static const char p_empty[] = "empty";
static const char p_dirsubg[] = "dir/sub/g";
static const char p_emptyg[] = "empty/g";
static const char p_link[] = "link";
static const char p_newlink[] = "newlink";
static const char p_missing[] = "missing";

static long write_new(const char *path, long n, const char *data) {
    long fd = sc6(56, -100, (long)path, 2 | 0x40 | 0x200, 420, 0, 0);
    if (fd < 0)
        return fd;
    if (sc3(64, fd, (long)data, n) != n)
        return -1000;
    return fd;
}

static int read_cmp(const char *path, const char *expect, long n) {
    char buf[8];
    long fd, r;
    fd = sc6(56, -100, (long)path, 0, 0, 0, 0);
    if (fd < 0)
        return 0;
    r = sc3(63, fd, (long)buf, n);
    sc3(57, fd, 0, 0);
    if (r != n)
        return 0;
    for (long i = 0; i < n; ++i)
        if (buf[i] != expect[i])
            return 0;
    return 1;
}

long rename_path_main(void) {
    long fd, fd2, r;
    char buf[16];
    unsigned long long a = 0x1122334455667788ULL;

    /* Directory subtree move + open fd path persistence. */
    if (sc3(34, -100, (long)p_dir, 0) != 0)
        return 10;
    if (sc3(34, -100, (long)p_dirsub, 0) != 0)
        return 11;
    if (sc3(34, -100, (long)p_full, 0) != 0)
        return 12;
    if (sc3(34, -100, (long)p_empty, 0) != 0)
        return 13;
    fd = write_new(p_dirf, 3, "abc");
    if (fd < 0)
        return 14;
    fd2 = write_new(p_dirsubg, 1, "G");
    if (fd2 < 0)
        return 15;
    sc3(57, fd2, 0, 0);
    fd2 = write_new(p_fullz, 1, "Z");
    if (fd2 < 0)
        return 16;
    sc3(57, fd2, 0, 0);
    if (sc3(62, fd, 0, 0) != 0)
        return 18;

    /* Move dir -> moved; old name gone, open fd still reads original file. */
    if (sc4(38, -100, (long)p_dir, -100, (long)p_moved) != 0)
        return 19;
    if (sc6(56, -100, (long)p_dirf, 0, 0, 0, 0) != -2)
        return 20;
    if (sc3(62, fd, 0, 0) != 0 || sc3(63, fd, (long)buf, 3) != 3 ||
        buf[0] != 'a' || buf[1] != 'b' || buf[2] != 'c')
        return 21;
    if (!read_cmp(p_imovedf, "abc", 3))
        return 22;
    /* moved/sub came from dir/sub; nonempty target full -> ENOTEMPTY. */
    if (sc3(34, -100, (long)p_moved, 0) != -17) /* EEXIST */
        return 23;
    if (sc4(38, -100, (long)p_movedsub, -100, (long)p_full) != -39)
        return 24;
    /* Move empty dir (no children) over empty target and verify old/gone. */
    if (sc4(38, -100, (long)p_movedsub, -100, (long)p_empty) != 0)
        return 25;
    if (sc6(56, -100, (long)p_movedsub, 0, 0, 0, 0) != -2)
        return 26;
    if (!read_cmp(p_emptyg, "G", 1))
        return 27;
    if (sc3(57, fd, 0, 0) != 0)
        return 28;

    /* File overwrite and NOREPLACE. */
    fd = write_new(p_a, 1, "A"); if (fd < 0) return 29; sc3(57, fd, 0, 0);
    fd = write_new(p_b, 1, "B"); if (fd < 0) return 30; sc3(57, fd, 0, 0);
    if (sc5(276, -100, (long)p_a, -100, (long)p_b, 1) != -17)
        return 31;
    if (!read_cmp(p_a, "A", 1) || !read_cmp(p_b, "B", 1))
        return 32;
    if (sc5(38, -100, (long)p_a, -100, (long)p_b, 0) != 0)
        return 33;
    if (sc6(56, -100, (long)p_a, 0, 0, 0, 0) != -2)
        return 34;
    if (!read_cmp(p_b, "A", 1))
        return 35;

    /* Exchange two files; bad flags and conflicting flags. */
    fd = write_new(p_x, 1, "X"); if (fd < 0) return 36; sc3(57, fd, 0, 0);
    fd = write_new(p_y, 1, "Y"); if (fd < 0) return 37; sc3(57, fd, 0, 0);
    if (sc5(276, -100, (long)p_x, -100, (long)p_y, 8) != -22)
        return 38;
    if (sc5(276, -100, (long)p_x, -100, (long)p_y, 3) != -22)
        return 39;
    if (sc5(276, -100, (long)p_x, -100, (long)p_y, 2) != 0)
        return 40;
    if (!read_cmp(p_x, "Y", 1) || !read_cmp(p_y, "X", 1))
        return 41;

    /* Errors: missing source, NULL path, EISDIR/ENOTDIR, move into self. */
    if (sc5(38, -100, (long)p_missing, -100, (long)p_b, 0) != -2)
        return 42;
    if (sc5(38, -100, 0, -100, (long)p_b, 0) != -14)
        return 43;
    if (sc5(38, -100, (long)p_x, -100, (long)p_moved, 0) != -21)
        return 44;
    if (sc5(38, -100, (long)p_moved, -100, (long)p_x, 0) != -20)
        return 45;
    if (sc5(38, -100, (long)p_moved, -100, (long)p_movedsubloop, 0) != -22)
        return 46;

    /* Symlink move and readlink; missing target after move. */
    if (sc6(36, (long)p_b, -100, (long)p_link, 0, 0, 0) != 0)
        return 47;
    if (sc5(38, -100, (long)p_link, -100, (long)p_newlink, 0) != 0)
        return 48;
    r = sc6(78, -100, (long)p_newlink, (long)buf, 16, 0, 0);
    if (r != 5 || buf[0] != 'b' || buf[1] != '.' || buf[2] != 't' ||
        buf[3] != 'x' || buf[4] != 't')
        return 49;
    if (sc6(78, -100, (long)p_link, (long)buf, 16, 0, 0) != -2)
        return 50;
    (void)a;
    return 0;
}
