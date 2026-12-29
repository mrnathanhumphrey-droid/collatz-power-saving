/* vr145 -- our own C implementation of the R109 Sec.3.5 fixed-point algorithm for J3(LAST).
 * Written from the pseudocode in the R109 paste; nothing from Astra is executed.
 * usage: vr145 LAST BEGIN D [checkpoint_file]
 *   R109 parameters: LAST=25 BEGIN=14 D=8192 (warm-up F=40 is fixed, start shift 41 = F+1).
 * Output: the integer sum_i (x_i^2+y_i^2)^2 over the half period, 2*sum/2^120, table witnesses, timing.
 * Checkpoint: after each chunk (next chunk index, accumulator hi/lo) written via tmp+rename. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <time.h>

typedef __int128 i128;
typedef unsigned __int128 u128;
#define QB 30
static const int64_t Q = 1073741824LL, P = 677455664LL, Z = 1073741824LL - 677455664LL;
#define F 40
static int64_t Cr[32768], Ci[32768], Dr[32768], Di[32768];
static int LAST, BEGIN;
static int64_t DCH;
static uint64_t M[40], HALF[40], PER[40];
static u128 IN[40];
static int64_t *bx[40], *by[40];     /* level arrays (x,y) */
static u128 ACC = 0;
static uint64_t NUPD = 0;

static int64_t near_ld(long double v) { return (int64_t)floorl(v + 0.5L); }
static void tables(void) {
    const long double PI = 3.141592653589793238462643383279502884L;
    for (int j = 0; j < 32768; j++) {
        long double a = 2.0L * PI * (long double)j / 32768.0L;
        Cr[j] = near_ld((long double)P * cosl(a)); Ci[j] = near_ld((long double)P * sinl(a));
        long double b = 2.0L * PI * (long double)j / 1073741824.0L;
        Dr[j] = near_ld((long double)Q * cosl(b)); Di[j] = near_ld((long double)Q * sinl(b));
    }
}
static uint64_t mulmod(uint64_t a, uint64_t b, uint64_t m) { return (uint64_t)(((u128)a * b) % m); }
static uint64_t powmod2(int64_t e, int lev) {   /* 2^e mod 3^lev, e reduced mod 2*3^(lev-1) */
    uint64_t m = M[lev], per = PER[lev];
    int64_t ee = e % (int64_t)per; if (ee < 0) ee += per;
    uint64_t r = 1 % m, b = 2 % m; uint64_t x = (uint64_t)ee;
    while (x) { if (x & 1) r = mulmod(r, b, m); b = mulmod(b, b, m); x >>= 1; }
    return r;
}
static inline int64_t fl(int64_t v) { return v >> QB; }   /* floor division by 2^30 (arithmetic shift) */

/* compute level lev at positions [start, start+count); previous level array holds positions start-41 .. +count+39 */
static void calc(int lev, int64_t start, int64_t count, int sign) {
    uint64_t m = M[lev]; u128 In = IN[lev];
    uint64_t r = powmod2(start - (F + 1), lev);
    int64_t x = 0, y = 0;
    int64_t *px = bx[lev - 1], *py = by[lev - 1], *cx = bx[lev], *cy = by[lev];
    for (int64_t j = 0; j < count + F; j++) {
        uint64_t b = (uint64_t)(((u128)r * In) >> 50);
        int64_t hi = (int64_t)(b >> 15), lo = (int64_t)(b & 32767);
        int64_t c = fl(Cr[hi] * Dr[lo] - Ci[hi] * Di[lo]);
        int64_t s = fl(Cr[hi] * Di[lo] + Ci[hi] * Dr[lo]);
        int64_t u = px[j], v = sign * py[j];
        int64_t nx = fl(Z * x + u * c - v * s);
        int64_t ny = fl(Z * y + v * c + u * s);
        x = nx; y = ny;
        r <<= 1; if (r >= m) r -= m;
        if (j >= F) { cx[j - F] = x; cy[j - F] = y; }
    }
    NUPD += (uint64_t)(count + F);
    if (lev == LAST) {
        u128 acc = 0;
        for (int64_t j = 0; j < count; j++) {
            uint64_t n2 = (uint64_t)(cx[j] * cx[j]) + (uint64_t)(cy[j] * cy[j]);
            acc += (u128)n2 * n2;
        }
        ACC += acc;
    }
    if (lev >= BEGIN && lev < LAST)
        for (int k = 0; k < 3; k++)
            calc(lev + 1, start + (F + 1) + (int64_t)k * (int64_t)HALF[lev], count - F, k == 1 ? -1 : 1);
}

static void pr128(FILE *f, u128 v) {
    char buf[64]; int n = 0;
    if (v == 0) { fputc('0', f); return; }
    while (v) { buf[n++] = '0' + (int)(v % 10); v /= 10; }
    while (n) fputc(buf[--n], f);
}

int main(int argc, char **argv) {
    if (argc < 4) { fprintf(stderr, "usage: vr145 LAST BEGIN D [ckpt]\n"); return 2; }
    LAST = atoi(argv[1]); BEGIN = atoi(argv[2]); DCH = atoll(argv[3]);
    const char *ck = argc > 4 ? argv[4] : NULL;
    if (LAST > 25 || BEGIN < 1 || BEGIN > LAST) { fprintf(stderr, "bad params\n"); return 2; }
    M[0] = 1; for (int i = 1; i <= LAST; i++) M[i] = M[i - 1] * 3;
    for (int i = 1; i <= LAST; i++) { HALF[i] = M[i - 1]; PER[i] = 2 * M[i - 1];
        u128 two80 = (u128)1 << 80; IN[i] = (two80 + M[i] - 1) / M[i]; }
    tables();
    i128 w[8] = {0};
    for (int j = 0; j < 32768; j++) { w[0] += Cr[j]; w[1] += Ci[j]; w[2] += Dr[j]; w[3] += Di[j];
        w[4] += (i128)(j + 1) * Cr[j]; w[5] += (i128)(j + 1) * Ci[j]; w[6] += (i128)(j + 1) * Dr[j]; w[7] += (i128)(j + 1) * Di[j]; }
    const long long want[8] = {0LL, 0LL, 35184371873677LL, 3373156474LL, -11099433598976LL, -115771291557429248LL,
                               576478339191716203LL, 73689976103949LL};
    int tabok = 1; for (int i = 0; i < 8; i++) tabok &= (w[i] == (i128)want[i]);
    printf("TABLES %s\n", tabok ? "OK (8 witness sums match R109)" : "MISMATCH");
    if (!tabok) { for (int i = 0; i < 8; i++) printf("  w%d = %lld want %lld\n", i, (long long)w[i], want[i]); return 3; }
    int64_t maxcount = DCH + (int64_t)(LAST + 2) * (F + 1) + 64;
    for (int i = 0; i <= LAST; i++) { bx[i] = malloc(sizeof(int64_t) * maxcount); by[i] = malloc(sizeof(int64_t) * maxcount); }
    uint64_t top = M[BEGIN - 1];           /* chunks cover [0, 3^(BEGIN-1)) */
    uint64_t nch = (top + DCH - 1) / DCH, c0 = 0;
    if (ck) { FILE *f = fopen(ck, "r");
        if (f) { unsigned long long nc, hi, lo; if (fscanf(f, "%llu %llu %llu", &nc, &hi, &lo) == 3) {
            c0 = nc; ACC = ((u128)hi << 64) | lo; printf("RESUME from chunk %llu\n", nc); } fclose(f); } }
    clock_t t0 = clock();
    for (uint64_t ch = c0; ch < nch; ch++) {
        int64_t i = (int64_t)(ch * DCH);
        int64_t length = (int64_t)((top - ch * DCH) < (uint64_t)DCH ? (top - ch * DCH) : (uint64_t)DCH);
        int64_t cnt0 = length + (int64_t)(LAST - 1) * F + F;   /* level-0 array length = count(level 1) + 40 */
        for (int64_t j = 0; j < cnt0; j++) { bx[0][j] = Q; by[0][j] = 0; }
        for (int lev = 1; lev <= BEGIN; lev++) {
            int64_t start = i - (int64_t)(LAST - lev) * (F + 1);
            int64_t count = length + (int64_t)(LAST - lev) * F;
            calc(lev, start, count, 1);
        }
        if (ck) { char tmp[1024]; snprintf(tmp, sizeof tmp, "%s.tmp", ck); FILE *f = fopen(tmp, "w");
            fprintf(f, "%llu %llu %llu\n", (unsigned long long)(ch + 1), (unsigned long long)(ACC >> 64), (unsigned long long)ACC);
            fclose(f); remove(ck); rename(tmp, ck); }
        if (nch >= 20 && (ch + 1) % (nch / 20) == 0) {
            double el = (double)(clock() - t0) / CLOCKS_PER_SEC;
            printf("  chunk %llu/%llu  %.1fs\n", (unsigned long long)(ch + 1), (unsigned long long)nch, el); fflush(stdout); }
    }
    double el = (double)(clock() - t0) / CLOCKS_PER_SEC;
    printf("LAST %d BEGIN %d D %lld\nSUM ", LAST, BEGIN, (long long)DCH); pr128(stdout, ACC);
    long double nv = 2.0L * (long double)ACC / powl(2.0L, 120);
    printf("\nNORMALIZED %.18Le\nUPDATES %llu  CPU %.2fs  ns/update %.2f\n", nv, (unsigned long long)NUPD, el,
           NUPD ? 1e9 * el / (double)NUPD : 0.0);
    return 0;
}
