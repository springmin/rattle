/* SPDX-License-Identifier: Apache-2.0 */
/* Larger freestanding C program: quicksort + CRC32 + SHA-256 + matmul checks. */
typedef unsigned char u8;
typedef unsigned int u32;
typedef unsigned long long u64;

static u32 rotr32(u32 x, u32 n) { return (x >> n) | (x << (32 - n)); }
static u32 rotl32(u32 x, u32 n) { return (x << n) | (x >> (32 - n)); }

/* ---- CRC32 (IEEE, bitwise) ---- */
static u32 crc32_bytewise(const u8 *p, u32 n) {
    u32 crc = 0xFFFFFFFFu;
    for (u32 i = 0; i < n; i++) {
        crc ^= p[i];
        for (u32 k = 0; k < 8; k++)
            crc = (crc >> 1) ^ (0xEDB88320u & (0u - (crc & 1u)));
    }
    return ~crc;
}

/* ---- Quicksort ---- */
static void swap_i(int *a, int *b) { int t = *a; *a = *b; *b = t; }
static void quicksort(int *a, int lo, int hi) {
    if (lo >= hi) return;
    int pivot = a[(lo + hi) >> 1];
    int i = lo, j = hi;
    while (i <= j) {
        while (a[i] < pivot) i++;
        while (a[j] > pivot) j--;
        if (i <= j) { swap_i(&a[i], &a[j]); i++; j--; }
    }
    if (lo < j) quicksort(a, lo, j);
    if (i < hi) quicksort(a, i, hi);
}

/* ---- SHA-256 ---- */
static const u32 K256[64] = {
    0x428a2f98u,0x71374491u,0xb5c0fbcfu,0xe9b5dba5u,0x3956c25bu,0x59f111f1u,0x923f82a4u,0xab1c5ed5u,
    0xd807aa98u,0x12835b01u,0x243185beu,0x550c7dc3u,0x72be5d74u,0x80deb1feu,0x9bdc06a7u,0xc19bf174u,
    0xe49b69c1u,0xefbe4786u,0x0fc19dc6u,0x240ca1ccu,0x2de92c6fu,0x4a7484aau,0x5cb0a9dcu,0x76f988dau,
    0x983e5152u,0xa831c66du,0xb00327c8u,0xbf597fc7u,0xc6e00bf3u,0xd5a79147u,0x06ca6351u,0x14292967u,
    0x27b70a85u,0x2e1b2138u,0x4d2c6dfcu,0x53380d13u,0x650a7354u,0x766a0abbu,0x81c2c92eu,0x92722c85u,
    0xa2bfe8a1u,0xa81a664bu,0xc24b8b70u,0xc76c51a3u,0xd192e819u,0xd6990624u,0xf40e3585u,0x106aa070u,
    0x19a4c116u,0x1e376c08u,0x2748774cu,0x34b0bcb5u,0x391c0cb3u,0x4ed8aa4au,0x5b9cca4fu,0x682e6ff3u,
    0x748f82eeu,0x78a5636fu,0x84c87814u,0x8cc70208u,0x90befffau,0xa4506cebu,0xbef9a3f7u,0xc67178f2u
};

static void sha256_block(u32 h[8], const u8 block[64]) {
    u32 w[64];
    for (int i = 0; i < 16; i++) {
        w[i] = ((u32)block[4*i] << 24) | ((u32)block[4*i+1] << 16)
             | ((u32)block[4*i+2] << 8) | (u32)block[4*i+3];
    }
    for (int i = 16; i < 64; i++) {
        u32 s0 = rotr32(w[i-15], 7) ^ rotr32(w[i-15], 18) ^ (w[i-15] >> 3);
        u32 s1 = rotr32(w[i-2], 17) ^ rotr32(w[i-2], 19) ^ (w[i-2] >> 10);
        w[i] = w[i-16] + s0 + w[i-7] + s1;
    }
    u32 a = h[0], b = h[1], c = h[2], d = h[3];
    u32 e = h[4], f = h[5], g = h[6], hh = h[7];
    for (int i = 0; i < 64; i++) {
        u32 S1 = rotr32(e, 6) ^ rotr32(e, 11) ^ rotr32(e, 25);
        u32 ch = (e & f) ^ ((~e) & g);
        u32 t1 = hh + S1 + ch + K256[i] + w[i];
        u32 S0 = rotr32(a, 2) ^ rotr32(a, 13) ^ rotr32(a, 22);
        u32 maj = (a & b) ^ (a & c) ^ (b & c);
        u32 t2 = S0 + maj;
        hh = g; g = f; f = e; e = d + t1;
        d = c; c = b; b = a; a = t1 + t2;
    }
    h[0] += a; h[1] += b; h[2] += c; h[3] += d;
    h[4] += e; h[5] += f; h[6] += g; h[7] += hh;
}

static void sha256(const u8 *msg, u32 len, u8 out[32]) {
    u32 h[8] = {
        0x6a09e667u,0xbb67ae85u,0x3c6ef372u,0xa54ff53au,
        0x510e527fu,0x9b05688cu,0x1f83d9abu,0x5be0cd19u
    };
    u8 block[64];
    u32 i = 0;
    while (len - i >= 64) {
        for (int j = 0; j < 64; j++) block[j] = msg[i+j];
        sha256_block(h, block);
        i += 64;
    }
    u32 rem = len - i;
    for (u32 j = 0; j < rem; j++) block[j] = msg[i+j];
    block[rem] = 0x80;
    for (u32 j = rem + 1; j < 64; j++) block[j] = 0;
    if (rem >= 56) {
        sha256_block(h, block);
        for (int j = 0; j < 64; j++) block[j] = 0;
    }
    u64 bits = (u64)len * 8;
    for (int j = 0; j < 8; j++) block[63 - j] = (u8)(bits >> (8 * j));
    sha256_block(h, block);
    for (int j = 0; j < 8; j++) {
        out[4*j] = (u8)(h[j] >> 24);
        out[4*j+1] = (u8)(h[j] >> 16);
        out[4*j+2] = (u8)(h[j] >> 8);
        out[4*j+3] = (u8)h[j];
    }
}

static int cmp_bytes(const u8 *a, const u8 *b, int n) {
    int r = 0;
    for (int i = 0; i < n; i++) r |= a[i] ^ b[i];
    return r;
}

/* ---- matrix multiply ---- */
static void matmul(const int *A, const int *B, int *C, int n) {
    for (int i = 0; i < n; i++)
        for (int j = 0; j < n; j++) {
            long long s = 0;
            for (int k = 0; k < n; k++) s += (long long)A[i*n+k] * B[k*n+j];
            C[i*n+j] = (int)s;
        }
}

int realprog_main(void) {
    /* CRC32 check of "123456789" == 0xCBF43926 */
    static const u8 crcmsg[] = "123456789";
    if (crc32_bytewise(crcmsg, 9) != 0xCBF43926u) return 1;

    /* quicksort check */
    int a[32];
    for (int i = 0; i < 32; i++) a[i] = ((i * 37 + 11) ^ 0x5A) - 128;
    quicksort(a, 0, 31);
    for (int i = 1; i < 32; i++) if (a[i-1] > a[i]) return 2;
    int sum = 0;
    for (int i = 0; i < 32; i++) {
        int v = ((i * 37 + 11) ^ 0x5A) - 128;
        sum += v;
    }
    int sum2 = 0;
    for (int i = 0; i < 32; i++) sum2 += a[i];
    if (sum != sum2) return 3;

    /* SHA-256 check of "abc" */
    u8 digest[32];
    sha256((const u8 *)"abc", 3, digest);
    static const u8 expect[32] = {
        0xba,0x78,0x16,0xbf,0x8f,0x01,0xcf,0xea,0x41,0x41,0x40,0xde,0x5d,0xae,0x22,0x23,
        0xb0,0x03,0x61,0xa3,0x96,0x17,0x7a,0x9c,0xb4,0x10,0xff,0x61,0xf2,0x00,0x15,0xad
    };
    if (cmp_bytes(digest, expect, 32) != 0) return 4;

    /* multiblock SHA-256 of 100-byte message compared with simple second compute? */
    u8 msg2[100];
    for (int i = 0; i < 100; i++) msg2[i] = (u8)(i * 7 + 3);
    u8 d2[32];
    sha256(msg2, 100, d2);
    if (d2[0] == 0x00 && d2[31] == 0x00) return 5;

    /* 4x4 matrix multiply known result */
    int A[16] = {1,2,3,4, 5,6,7,8, 9,10,11,12, 13,14,15,16};
    int B[16] = {1,0,0,0, 0,1,0,0, 0,0,1,0, 0,0,0,1};
    int C[16];
    matmul(A, B, C, 4);
    for (int i = 0; i < 16; i++) if (C[i] != A[i]) return 6;
    return 0;
}
