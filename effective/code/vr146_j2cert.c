/* vr146 -- independent check of the R104 binary certificate J2(27) (rho2 = .00000233). Our own code.
 * usage:  vr146 A w            Part A: Fourier recursion on odd frequencies at the exact p (real type REAL)
 *         vr146 B w Wfile      Part B: exact R104 integers (Sum A, Sum A^2, max B, S, U) via Goldilocks NTT
 * Part A recursion (from x = 2y or 3x = 2y-1 on the first shortcut step):
 *   phi_n(t) = (1-p) phi_{n-1}(t mod 2^{n-1}) + p e(-(c t mod 2^n)/2^n) phi_{n-1}(c t mod 2^{n-1}),  c = 3^{-1} mod 2^n.
 * Only odd t are needed; phi(-t) = conj phi(t), so level n stores odd t < 2^{n-1}. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <time.h>
typedef unsigned __int128 u128;
#ifdef LD
typedef long double REAL;
#define COS cosl
#define SIN sinl
static const REAL PI2 = 6.283185307179586476925286766559005768L;
#else
typedef double REAL;
#define COS cos
#define SIN sin
static const REAL PI2 = 6.283185307179586476925286766559005768;
#endif

static void pr128(u128 v) { char b[64]; int n = 0; if (!v) { putchar('0'); return; }
    while (v) { b[n++] = '0' + (int)(v % 10); v /= 10; } while (n) putchar(b[--n]); }

/* ---------------- Part A ---------------- */
static REAL *Re[32], *Im[32];
static REAL P1;   /* phi_1(1) = 1 - 2p (real) */
static void get(int n, uint64_t t, REAL *a, REAL *b) {   /* t odd, reduced mod 2^n inside */
    if (n == 0) { *a = 1; *b = 0; return; }
    if (n == 1) { *a = P1; *b = 0; return; }
    uint64_t M = 1ULL << n; t &= M - 1;
    if (t < (M >> 1)) { uint64_t i = (t - 1) >> 1; *a = Re[n][i]; *b = Im[n][i]; }
    else { uint64_t i = (M - t - 1) >> 1; *a = Re[n][i]; *b = -Im[n][i]; }
}
static uint64_t inv3(void) { uint64_t x = 0xAAAAAAAAAAAAAAABULL; return x; }   /* 3^{-1} mod 2^64 */
static int partA(int w) {
    const REAL p = (REAL)0.6309297535714574370995271143427608542L;  /* log 2/log 3 */
    P1 = 1 - 2 * p;
    uint64_t c64 = inv3();
    REAL J[40], D[40]; D[0] = 1; J[1] = P1 * P1 * P1 * P1; D[1] = 1 + J[1];
    for (int n = 2; n <= w; n++) {
        uint64_t M = 1ULL << n, half = M >> 1, nst = M >> 2, c = c64 & (M - 1);
        int store = (n < w);
        if (store) { Re[n] = malloc(sizeof(REAL) * nst); Im[n] = malloc(sizeof(REAL) * nst);
            if (!Re[n] || !Im[n]) { fprintf(stderr, "alloc\n"); return 1; } }
        REAL acc = 0;
        for (uint64_t i = 0; i < nst; i++) {
            uint64_t t = 2 * i + 1;
            REAL a0, b0, a1, b1; get(n - 1, t & (half - 1), &a0, &b0);
            uint64_t ct = (c * t) & (M - 1);
            get(n - 1, ct & (half - 1), &a1, &b1);
            REAL ang = -PI2 * (REAL)ct / (REAL)M, cs = COS(ang), sn = SIN(ang);
            REAL x = (1 - p) * a0 + p * (cs * a1 - sn * b1);
            REAL y = (1 - p) * b0 + p * (cs * b1 + sn * a1);
            REAL m2 = x * x + y * y; acc += m2 * m2;
            if (store) { Re[n][i] = x; Im[n][i] = y; }
        }
        J[n] = 2 * acc; D[n] = D[n - 1] + J[n];
        if (n >= 3 && n - 2 >= 2) { free(Re[n - 2]); free(Im[n - 2]); Re[n - 2] = Im[n - 2] = 0; }
        printf("A n %d J %.17e D %.17e\n", n, (double)J[n], (double)D[n]);
#ifdef LD
        /* extra digits: print J*1e6 split, since MinGW printf cannot format long double */
        { long double v = J[n] * 1e6L; long double ip = floorl(v); long double fr = v - ip;
          printf("A_LD n %d J*1e6 int %lld frac*1e18 %lld\n", n, (long long)ip, (long long)(fr * 1e18L)); }
#endif
        fflush(stdout);
    }
    return 0;
}

/* ---------------- Part B ---------------- */
static const uint64_t GP = 0xFFFFFFFF00000001ULL;
static inline uint64_t md(uint64_t r) { return r >= GP ? r - GP : r; }
static inline uint64_t mulm(uint64_t a, uint64_t b) {
    u128 x = (u128)a * b; uint64_t lo = (uint64_t)x, hi = (uint64_t)(x >> 64);
    uint64_t hh = hi >> 32, hl = hi & 0xFFFFFFFFULL, t0, t2;
    if (__builtin_sub_overflow(lo, hh, &t0)) t0 -= 0xFFFFFFFFULL;
    uint64_t t1 = hl * 0xFFFFFFFFULL;
    if (__builtin_add_overflow(t0, t1, &t2)) t2 += 0xFFFFFFFFULL;
    return md(t2);
}
static inline uint64_t addm(uint64_t a, uint64_t b) { uint64_t s; int o = __builtin_add_overflow(a, b, &s);
    if (o || s >= GP) { s -= GP; }
    return s; }
static inline uint64_t subm(uint64_t a, uint64_t b) { return a >= b ? a - b : a + (GP - b); }
static uint64_t powm(uint64_t b, uint64_t e) { uint64_t r = 1; while (e) { if (e & 1) r = mulm(r, b); b = mulm(b, b); e >>= 1; } return r; }
static void ntt(uint64_t *a, int w, uint64_t root) {   /* root of order 2^w; decimation in time */
    uint64_t n = 1ULL << w;
    for (uint64_t i = 1, j = 0; i < n; i++) { uint64_t bit = n >> 1; for (; j & bit; bit >>= 1) j ^= bit; j ^= bit;
        if (i < j) { uint64_t t = a[i]; a[i] = a[j]; a[j] = t; } }
    for (int s = 1; s <= w; s++) {
        uint64_t m = 1ULL << s, h = m >> 1, wm = powm(root, n >> s);
        for (uint64_t k = 0; k < n; k += m) { uint64_t om = 1;
            for (uint64_t j = 0; j < h; j++) { uint64_t u = a[k + j], v = mulm(om, a[k + j + h]);
                a[k + j] = addm(u, v); a[k + j + h] = subm(u, v); om = mulm(om, wm); } }
    }
}
typedef struct { uint64_t hi; u128 lo; } u192;
static inline void add192(u192 *s, u128 v) { u128 o = s->lo; s->lo += v; if (s->lo < o) s->hi++; }
static int partB(int w, const char *wf) {
    uint64_t W[64]; FILE *f = fopen(wf, "r"); if (!f) { fprintf(stderr, "Wfile\n"); return 1; }
    for (int j = 0; j <= w; j++) if (fscanf(f, "%llu", (unsigned long long *)&W[j]) != 1) { fprintf(stderr, "W read\n"); return 1; }
    fclose(f);
    uint64_t n = 1ULL << w;
    uint64_t *a = malloc(sizeof(uint64_t) * n); if (!a) { fprintf(stderr, "alloc\n"); return 1; }
    u128 sA = 0, sA2 = 0;
    for (uint64_t x = 0; x < n; x++) { uint64_t t = x; int j = 0;
        for (int s = 0; s < w; s++) { if (t & 1) { j++; t = (3 * t + 1) >> 1; } else t >>= 1; }
        a[x] = W[j]; sA += W[j]; sA2 += (u128)W[j] * W[j]; }
    const uint64_t OM27 = 1213594585890690845ULL;
    printf("B check omega^(2^27) = %llu, omega^(2^26) = %llu (want 1, %llu)\n",
           (unsigned long long)powm(OM27, 1ULL << 27), (unsigned long long)powm(OM27, 1ULL << 26), (unsigned long long)(GP - 1));
    uint64_t root = powm(OM27, 1ULL << (27 - w));
    ntt(a, w, root);
    for (uint64_t i = 0; i < n; i++) a[i] = mulm(a[i], a[i]);
    ntt(a, w, powm(root, GP - 2));
    uint64_t ninv = powm(n % GP, GP - 2);
    uint64_t mx = 0; u192 S = {0, 0}, U = {0, 0};
    for (uint64_t i = 0; i < n; i++) { a[i] = mulm(a[i], ninv); if (a[i] > mx) mx = a[i]; add192(&S, (u128)a[i] * a[i]); }
    for (uint64_t i = 0; i < n / 2; i++) { u128 s = (u128)a[i] + a[i + n / 2]; add192(&U, s * s); }
    printf("B w %d\nB sumA ", w); pr128(sA); printf("\nB sumA2 "); pr128(sA2); printf("\nB maxB %llu\n", (unsigned long long)mx);
    printf("B S_hi %llu S_lo ", (unsigned long long)S.hi); pr128(S.lo);
    printf("\nB U_hi %llu U_lo ", (unsigned long long)U.hi); pr128(U.lo); printf("\n");
    if (w <= 12) { printf("B Bvec"); for (uint64_t i = 0; i < n; i++) printf(" %llu", (unsigned long long)a[i]); printf("\n"); }
    free(a); return 0;
}

int main(int argc, char **argv) {
    if (argc < 3) { fprintf(stderr, "usage\n"); return 2; }
    int w = atoi(argv[2]); clock_t t0 = clock(); int rc;
    if (argv[1][0] == 'A') rc = partA(w); else rc = partB(w, argv[3]);
    printf("CPU %.2fs\n", (double)(clock() - t0) / CLOCKS_PER_SEC);
    return rc;
}
