/* SPDX-License-Identifier: Apache-2.0 */
/* Realistic freestanding static AArch64 C program exercising socket,
   socketpair, bind, listen, connect, accept4, getsockname/getpeername,
   setsockopt/getsockopt, shutdown and stream read/write over loopback. */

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

struct sockaddr_in {
    unsigned short sin_family;
    unsigned short sin_port;
    unsigned int sin_addr;
    unsigned char sin_zero[8];
};

static unsigned short port_be(unsigned short port) {
    return (unsigned short)(((port & 0xffu) << 8) | (port >> 8));
}

static unsigned short port_host(unsigned short port) {
    return port_be(port);
}

static const unsigned short test_port = 8080;

long socket_echo_main(void) {
    struct sockaddr_in addr, name, peer;
    unsigned int slen, plen, namelen;
    unsigned char req[32], buf[32];
    int sv[2];
    long listener, client, server, one = 1, optval = 0, optlen = 4;
    long fd0, fd1, n, i, j;

    listener = sc3(198, 2, 1 | 0x80000, 0);
    if (listener < 0)
        return 10;
    if (sc6(208, listener, 1, 2, (long)&one, 4, 0) != 0)
        return 11;
    if (sc6(209, listener, 1, 2, (long)&optval, (long)&optlen, 0) != 0)
        return 12;
    if (optval != 1 || optlen != 4)
        return 13;

    addr.sin_family = 2;
    addr.sin_port = port_be(test_port);
    addr.sin_addr = 0x0100007Fu;
    for (i = 0; i < 8; i++)
        addr.sin_zero[i] = 0;
    if (sc3(200, listener, (long)&addr, sizeof(addr)) != 0)
        return 14;
    if (sc6(201, listener, 16, 0, 0, 0, 0) != 0)
        return 15;
    namelen = sizeof(name);
    if (sc3(204, listener, (long)&name, (long)&namelen) != 0)
        return 16;
    if (name.sin_family != 2 || port_host(name.sin_port) != test_port ||
        name.sin_addr != 0x0100007Fu)
        return 17;

    for (j = 0; j < 4; j++) {
        client = sc3(198, 2, 1, 0);
        if (client < 0)
            return 20;
        if (sc3(203, client, (long)&addr, sizeof(addr)) != 0)
            return 21;
        plen = sizeof(peer);
        server = sc6(242, listener, (long)&peer, (long)&plen, 0x80000, 0, 0);
        if (server < 0)
            return 22;
        if (plen != sizeof(peer) || peer.sin_family != 2)
            return 23;

        for (i = 0; i < 32; i++)
            req[i] = (unsigned char)((i * 3 + j * 11 + 1) & 0xff);
        if (sc3(64, client, (long)req, 32) != 32)
            return 24;
        n = sc3(63, server, (long)buf, 32);
        if (n != 32)
            return 25;
        for (i = 0; i < 32; i++)
            if (buf[i] != req[i])
                return 26;
        for (i = 0; i < 32; i++)
            buf[i] = (unsigned char)(buf[i] ^ 0x5a);
        if (sc3(64, server, (long)buf, 32) != 32)
            return 27;
        n = sc3(63, client, (long)req, 32);
        if (n != 32)
            return 28;
        for (i = 0; i < 32; i++)
            if (req[i] != (unsigned char)(((i * 3 + j * 11 + 1) & 0xff) ^ 0x5a))
                return 29;
        if (sc6(210, client, 1, 0, 0, 0, 0) != 0)
            return 30;
        if (sc3(57, server, 0, 0) != 0 || sc3(57, client, 0, 0) != 0)
            return 31;
    }
    if (sc3(57, listener, 0, 0) != 0)
        return 32;

    if (sc6(199, 1, 1 | 0x800, 0, (long)sv, 0, 0) != 0)
        return 40;
    fd0 = sv[0];
    fd1 = sv[1];
    for (i = 0; i < 8; i++)
        req[i] = (unsigned char)(0x41 + i);
    if (sc3(64, fd0, (long)req, 8) != 8)
        return 41;
    if (sc3(63, fd1, (long)buf, 8) != 8)
        return 42;
    for (i = 0; i < 8; i++)
        if (buf[i] != req[i])
            return 43;
    if (sc3(63, fd1, (long)buf, 8) != -11)
        return 44;
    for (i = 0; i < 8; i++)
        buf[i] = (unsigned char)(0x61 + i);
    if (sc3(64, fd1, (long)buf, 8) != 8)
        return 45;
    if (sc3(63, fd0, (long)req, 8) != 8)
        return 46;
    for (i = 0; i < 8; i++)
        if (req[i] != (unsigned char)(0x61 + i))
            return 47;
    if (sc6(210, fd0, 1, 0, 0, 0, 0) != 0 || sc3(64, fd0, (long)buf, 1) != -32)
        return 48;
    if (sc3(57, fd0, 0, 0) != 0 || sc3(57, fd1, 0, 0) != 0)
        return 49;
    return 0;
}
