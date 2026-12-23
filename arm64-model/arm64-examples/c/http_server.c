/* SPDX-License-Identifier: Apache-2.0 */
/* Realistic freestanding static AArch64 C program: a small loopback
   HTTP/1.1 server + two clients driven by epoll. Exercises listen,
   connect, accept4(SOCK_NONBLOCK), nonblocking fcntl state, epoll
   readiness on connected sockets, partial HTTP request accumulation,
   request-line path routing, response generation and exact client
   response verification. */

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

struct epoll_event {
    unsigned int events;
    unsigned int pad;
    unsigned long long data;
};

static unsigned short port_be(unsigned short port) {
    return (unsigned short)(((port & 0xffu) << 8) | (port >> 8));
}

static unsigned long slen(const char *s) {
    unsigned long n = 0;
    while (s[n] != 0)
        n++;
    return n;
}

static int prefix(const char *s, const char *p) {
    while (*p != 0) {
        if (*s != *p)
            return 0;
        s++;
        p++;
    }
    return 1;
}

static int has_header_end(const char *buf, int len) {
    int i;
    for (i = 0; i + 3 < len; i++) {
        if ((unsigned char)buf[i] == '\r' &&
            (unsigned char)buf[i + 1] == '\n' &&
            (unsigned char)buf[i + 2] == '\r' &&
            (unsigned char)buf[i + 3] == '\n')
            return 1;
    }
    return 0;
}

static int request_path_is(const char *buf, int len, const char *path) {
    int i, n;
    if (len < 5 || buf[0] != 'G' || buf[1] != 'E' || buf[2] != 'T' ||
        buf[3] != ' ')
        return 0;
    i = 4;
    n = 0;
    while (i < len && buf[i] != ' ' && buf[i] != '?' &&
           buf[i] != '\r' && buf[i] != '\n') {
        if (path[n] == 0 || buf[i] != path[n])
            return 0;
        i++;
        n++;
    }
    return path[n] == 0 && i < len &&
           (buf[i] == ' ' || buf[i] == '?');
}

static int bytes_equal(const char *a, const char *b, int n) {
    int i;
    for (i = 0; i < n; i++)
        if ((unsigned char)a[i] != (unsigned char)b[i])
            return 0;
    return 1;
}

struct conn {
    long fd;
    int is_server;
    int len;
    int done;
    char buf[768];
};

static const char req0[] =
    "GET /alpha HTTP/1.1\r\n"
    "Host: loopback\r\n"
    "Connection: close\r\n"
    "\r\n";
static const char req1[] =
    "GET /beta?x=1 HTTP/1.1\r\n"
    "Host: loopback\r\n"
    "\r\n";
static const char resp0[] =
    "HTTP/1.1 200 OK\r\n"
    "Content-Length: 9\r\n"
    "Connection: close\r\n"
    "\r\n"
    "ALPHA-OK\n";
static const char resp1[] =
    "HTTP/1.1 200 OK\r\n"
    "Content-Length: 8\r\n"
    "Connection: close\r\n"
    "\r\n"
    "BETA-42\n";

static long epoll_add(long epfd, long fd, unsigned long long tag) {
    struct epoll_event ev;
    ev.events = 1;
    ev.pad = 0;
    ev.data = tag;
    return sc6(21, epfd, 1, fd, (long)&ev, 0, 0);
}

/* Read available bytes into c->buf; returns 1 if any read happened. */
static int conn_read(struct conn *c, long cap) {
    long n;
    if (c->len >= (int)cap)
        return 0;
    n = sc3(63, c->fd, (long)(c->buf + c->len), cap - c->len);
    if (n > 0) {
        c->len += (int)n;
        return 1;
    }
    if (n != -11)
        return -1;
    return 0;
}

static int server_try_respond(struct conn *c, long *out_tag) {
    const char *resp;
    long n;
    if (c->done)
        return 0;
    if (!has_header_end(c->buf, c->len))
        return 0;
    if (request_path_is(c->buf, c->len, "/alpha")) {
        resp = resp0;
        *out_tag = 0x1001;
    } else if (request_path_is(c->buf, c->len, "/beta")) {
        resp = resp1;
        *out_tag = 0x1002;
    } else {
        return -2;
    }
    n = slen(resp);
    if (sc3(64, c->fd, (long)resp, n) != n)
        return -3;
    c->done = 1;
    return 1;
}

long http_server_main(void) {
    struct sockaddr_in addr, peer;
    struct epoll_event events[8];
    struct conn conns[4];
    const unsigned short test_port = 18080;
    char tmp[16];
    long listener, client0, client1, server0, server1, epfd;
    long flags, n, i, iter, both_done;
    int read_any;

    listener = sc3(198, 2, 1, 0);
    if (listener < 0)
        return 10;
    addr.sin_family = 2;
    addr.sin_port = port_be(test_port);
    addr.sin_addr = 0x0100007Fu;
    for (i = 0; i < 8; i++)
        addr.sin_zero[i] = 0;
    if (sc3(200, listener, (long)&addr, sizeof(addr)) != 0)
        return 11;
    if (sc6(201, listener, 8, 0, 0, 0, 0) != 0)
        return 12;

    client0 = sc3(198, 2, 1, 0);
    client1 = sc3(198, 2, 1, 0);
    if (client0 < 0 || client1 < 0)
        return 13;
    if (sc3(203, client0, (long)&addr, sizeof(addr)) != 0)
        return 14;
    if (sc3(203, client1, (long)&addr, sizeof(addr)) != 0)
        return 15;

    server0 = sc6(242, listener, (long)&peer, sizeof(peer), 0x80800, 0, 0);
    server1 = sc6(242, listener, (long)&peer, sizeof(peer), 0x80800, 0, 0);
    if (server0 < 0 || server1 < 0)
        return 16;
    if (sc6(242, listener, (long)&peer, sizeof(peer), 0x800, 0, 0) != -11)
        return 17;

    flags = sc3(25, server0, 3, 0);
    if (flags < 0 || (flags & 0x800) == 0)
        return 18;
    flags = sc3(25, server1, 3, 0);
    if (flags < 0 || (flags & 0x800) == 0)
        return 19;

    epfd = sc6(20, 0, 0, 0, 0, 0, 0);
    if (epfd < 0)
        return 20;

    conns[0].fd = server0; conns[0].is_server = 1; conns[0].len = 0; conns[0].done = 0;
    conns[1].fd = server1; conns[1].is_server = 1; conns[1].len = 0; conns[1].done = 0;
    conns[2].fd = client0; conns[2].is_server = 0; conns[2].len = 0; conns[2].done = 0;
    conns[3].fd = client1; conns[3].is_server = 0; conns[3].len = 0; conns[3].done = 0;

    if (epoll_add(epfd, server0, 1) != 0 || epoll_add(epfd, server1, 2) != 0 ||
        epoll_add(epfd, client0, 3) != 0 || epoll_add(epfd, client1, 4) != 0)
        return 21;

    /* Partial HTTP request on client0; full request on client1. */
    for (i = 0; i < 11; i++)
        tmp[i] = req0[i];
    if (sc3(64, client0, (long)tmp, 11) != 11)
        return 22;
    n = slen(req1);
    if (sc3(64, client1, (long)req1, n) != n)
        return 23;

    n = sc6(22, epfd, (long)events, 8, 0, 0, 8);
    if (n <= 0)
        return 24;
    for (i = 0; i < n; i++) {
        unsigned long long tag = events[i].data;
        if ((events[i].events & 1) == 0)
            return 25;
        if (tag == 1 || tag == 2) {
            struct conn *c = (tag == 1) ? &conns[0] : &conns[1];
            long out_tag = 0;
            int r = conn_read(c, sizeof(c->buf));
            int rr;
            if (r < 0)
                return 26;
            rr = server_try_respond(c, &out_tag);
            if (rr < 0)
                return 27;
            if (tag == 1 && (c->done != 0 || c->len != 11))
                return 28;
            if (tag == 2 && (c->done != 1 || out_tag != 0x1002))
                return 29;
        }
    }
    if (!conns[1].done)
        return 30;

    /* Finish the partial request on client0. */
    n = slen(req0) - 11;
    if (sc3(64, client0, (long)(req0 + 11), n) != n)
        return 31;

    both_done = 0;
    for (iter = 0; iter < 64 && both_done < 2; iter++) {
        n = sc6(22, epfd, (long)events, 8, 0, 0, 8);
        if (n < 0)
            return 32;
        read_any = 0;
        for (i = 0; i < n; i++) {
            unsigned long long tag = events[i].data;
            if ((events[i].events & 1) == 0)
                return 33;
            if (tag == 1 || tag == 2) {
                struct conn *c = (tag == 1) ? &conns[0] : &conns[1];
                long out_tag = 0;
                if (!c->done) {
                    int r = conn_read(c, sizeof(c->buf));
                    int rr;
                    if (r < 0)
                        return 34;
                    if (r > 0)
                        read_any = 1;
                    rr = server_try_respond(c, &out_tag);
                    if (rr < 0)
                        return 35;
                }
            } else if (tag == 3 || tag == 4) {
                struct conn *c = (tag == 3) ? &conns[2] : &conns[3];
                const char *want = (tag == 3) ? resp0 : resp1;
                long wlen = slen(want);
                if (!c->done) {
                    int r = conn_read(c, sizeof(c->buf));
                    if (r < 0)
                        return 36;
                    if (r > 0)
                        read_any = 1;
                    if (c->len >= wlen) {
                        if (c->len != wlen ||
                            !bytes_equal(c->buf, want, (int)wlen))
                            return 37;
                        c->done = 1;
                    }
                }
            }
        }
        both_done = conns[2].done + conns[3].done;
        if (!read_any && n == 0 && both_done < 2) {
            /* No readiness yet; loop again (responses are queued
               synchronously by loopback writes). */
        }
    }
    if (both_done != 2)
        return 38;
    if (!conns[0].done || !conns[1].done)
        return 39;

    for (i = 0; i < 4; i++) {
        if (sc3(57, conns[i].fd, 0, 0) != 0)
            return 40;
    }
    if (sc3(57, listener, 0, 0) != 0 || sc3(57, epfd, 0, 0) != 0)
        return 41;
    return 0;
}
