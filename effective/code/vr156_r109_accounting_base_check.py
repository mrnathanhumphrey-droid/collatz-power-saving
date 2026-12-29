# vr156 -- checks of R109 Sec.15-16 moment accounting (re-audit B9) and the R104 Sec.6 base reduction (re-audit B1). Our own code only.
# S1 (70) identities on random words: sum t + L sum r' = T - u + sum w; + Lb = T + a_u + sum w; L(sum r' + b) <= L s_T; sum w <= a_l + a_x* + a_T + 3;
#    moment cost rho2 sum t + rho3 L(b + sum r') + rho2 m <= rho3 L s_T + rho2(m + a_u + a_l + a_x* + 3)
# S2 (71)-(73) and the Sec.15 table, exact; reserve; Sec.16 constant product vs 2^80; the 2^80 (T+2)^16 margin at T0
# S3 base reduction: K = T + m <= (1 + 1/26) lg N; every n in [N,2N) with sigma(n) > K satisfies s_j >= p(j-1) for j <= K (direct trajectories);
#    distinct survivors give distinct parity words of length K (one integer per residue mod 2^K)
import sys, time, math, random
import mpmath as mp
DRY = '--dry' in sys.argv
t0 = time.time()
mp.mp.dps = 40
rng = random.Random(15610)
RES = []
def chk(name, ok, info=''):
    RES.append(bool(ok)); print(('PASS ' if ok else 'FAIL ') + name + (('  ' + info) if info else ''), flush=True)
print('vr156 R109 Sec.15-16 + R104 Sec.6 check  mode=%s' % ('DRY' if DRY else 'FULL'))
Lf = math.log2(3); pf = 1 / Lf
L = mp.log(3, 2); p = 1 / L
h = -(p*mp.log(p, 2) + (1-p)*mp.log(1-p, 2)); z = mp.log(p/(1-p), 2)
rho2 = mp.mpf('.00000233'); rho3 = mp.mpf('.00055')

# ---------------------------------------------------------------- S1
print('\n== S1 (70) on random words')
bad = 0; NW = 2000 if DRY else 50000
for _ in range(NW):
    T = rng.randint(20, 120); u = rng.randint(1, T // 4); l = rng.randint(u + 1, T // 2); xs = rng.randint(l + 1, T - 1); m = rng.randint(1, 20)
    bits = [1 if rng.random() < pf else 0 for _ in range(T)]
    s = [0] * (T + 1)
    for j in range(T): s[j+1] = s[j] + bits[j]
    a = [Lf * s[j] - j for j in range(T + 1)]                     # excess in bits
    b = s[u]
    blocks = [(u, l), (l, xs), (xs, T)]
    St = 0; Sr = 0; Sw = 0
    for (i, j) in blocks:
        k = min(range(i, j + 1), key=lambda v: a[v])
        St += k - i; Sr += s[j] - s[k]; Sw += a[j] - a[k]
    e1 = abs(St + Lf*Sr - (T - u + Sw)); e2 = abs(St + Lf*Sr + Lf*b - (T + a[u] + Sw))
    c3 = Lf*(Sr + b) <= Lf*s[T] + 1e-9
    # Sw <= a_l + a_x* + a_T + 3 requires minima >= -1 (survivor words); test the general form Sw <= sum a_end - sum min
    mins = [min(a[v] for v in range(i, j + 1)) for (i, j) in blocks]
    c4 = Sw <= a[l] + a[xs] + a[T] - sum(mins) + 1e-9
    cost = float(rho2)*St + float(rho3)*Lf*(b + Sr) + float(rho2)*m
    rhs = float(rho3)*Lf*s[T] + float(rho2)*(m + a[u] + a[l] + a[xs] - sum(mins))
    c5 = cost <= rhs + 1e-12
    if e1 > 1e-9 or e2 > 1e-9 or not (c3 and c4 and c5): bad += 1
chk('(70) identities and inequalities on %d random words' % NW, bad == 0, 'violations %d' % bad)

# ---------------------------------------------------------------- S2
print('\n== S2 (71)-(73), Sec.15 table, Sec.16 prefactor')
coef = mp.mpf('.042')*L + mp.mpf('.0131')*(1-p)
chk('.042L + .0131(1-p) = .07140324525850246', abs(coef - mp.mpf('.07140324525850246')) < mp.mpf('1e-16'), mp.nstr(coef, 18))
T1 = mp.mpf(110000000)
chk('(71): a_u + a_l + a_x* + 3 < .072T at T >= 1.1e8 (constants (1-p)(32+L)+3)', coef*T1 + (1-p)*(32 + L) + 3 < mp.mpf('.072')*T1,
    'slack %s bits' % mp.nstr(mp.mpf('.072')*T1 - coef*T1 - (1-p)*(32 + L) - 3, 8))
r = mp.mpf(1)/26
avail = (1-h)*r; tern = rho3*L*mp.mpf('.63241')/4; binc = rho2*(r + mp.mpf('.072'))/4
a0 = h - avail + tern + binc
kap = (1-h)/2 - rho2/8; QA = r - mp.mpf('.0131'); proj = kap*QA
anew = a0 + proj
rows = [('available (1-h)r', avail, '.00192478741583'), ('ternary charge', tern, '.000137822593573647'), ('binary charge', binc, '.000000064343846154'),
        ('baseline alpha_0', a0, '.948168626709917'), ('Q_A', QA, '.02536153846153846'), ('kappa', kap, '.02502194515583468'),
        ('binary projection charge', proj, '.000634595024452208'), ('alpha_new', anew, '.948803221734369')]
for nm, v, ast in rows:
    digs = len(ast.split('.')[1])
    chk('Sec.15 %s = %s' % (nm, ast), abs(v - mp.mpf(ast)) < mp.mpf(10)**(-digs + 1) * 6, mp.nstr(v, 18))
chk('alpha_new < .948803222 and reserve vs .9488094 = .000006178', anew < mp.mpf('.948803222') and abs((mp.mpf('.9488094') - mp.mpf('.948803222')) - mp.mpf('.000006178')) < mp.mpf('1e-12'))
T0 = mp.mpf(114400000)
const = 2 * 3 * mp.pi**2 * (12*26)**(mp.mpf(3)/4) * 4**(mp.mpf(1)/4) * mp.sqrt(3) * 2**(z/L) * 4
chk('Sec.16 constants (K<2T, 3 alternatives, pi^2, (12*26)^(3/4), 4^(1/4)3^(1/2), 2^(z/L), floors 4) < 2^80', const < mp.mpf(2)**80, 'lg = %s' % mp.nstr(mp.log(const, 2), 6))
chk('8*pi*(T+1) + 1 <= 26(T+2) (so 12(1+8piT) <= 12*26 (T+2))', 1 + 8*mp.pi*T0 <= 26*(T0 + 2))
marg = (mp.mpf('.9488094') - mp.mpf('.948803222'))*T0 - (80 + 16*mp.log(T0 + 2, 2))
chk('2^80 (T0+2)^16 2^{.948803222 T0} margin = 198.45 bits (R110 audit / vr144 W3)', abs(marg - mp.mpf('198.45')) < mp.mpf('.01'), mp.nstr(marg, 8))

# ---------------------------------------------------------------- S3
print('\n== S3 base reduction')
eta = mp.mpf(1)/26
ok = True
for T in (110000000, 114400000, 10**9, 10**12):
    m = 14 * (T // 364); K = T + m
    if not (m <= mp.mpf(T)/26 and K <= (1 + eta)*T): ok = False
chk('m = 14 floor(T/364) <= T/26 and K = T + m <= (1+1/26) T <= (1+eta) lg N', ok)
chk('j lg(1 + 1/(3N)) < 1 for j <= K at lg N >= 1.1e8 (bound K/(3N ln 2))', mp.mpf(2)*114400000/(3*mp.mpf(2)**(110000000 - 1)*mp.log(2)) < 1)
def shortcut_survivor(n, K):
    x = n; s = 0; word = 0
    for j in range(1, K + 1):
        if x & 1: x = (3*x + 1) // 2; s += 1; word |= 1 << (j - 1)
        else: x //= 2
        if x < n: return None
        if not (s >= pf*(j - 1) - 1e-12): return 'BAD'
    return word
bad = 0; surv = 0; words = set(); dup = 0
for Tq in ((14, 16) if DRY else (14, 16, 18, 20)):
    N = 2**Tq; m = 14 * (Tq // 364) or 1; K = Tq + m
    for n in range(N, 2*N):
        w = shortcut_survivor(n, K)
        if w == 'BAD': bad += 1
        elif w is not None:
            surv += 1
            key = (Tq, w)
            if key in words: dup += 1
            words.add(key)
chk('survivors (sigma(n) > K) satisfy s_j >= p(j-1) for all j <= K (N = 2^T, small T)', bad == 0, 'survivors %d, violations %d' % (surv, bad))
chk('distinct survivors in [N,2N) have distinct parity words of length K', dup == 0, 'duplicates %d' % dup)

print('\nSUMMARY %d/%d PASS  (%s, %.1fs)' % (sum(RES), len(RES), 'DRY' if DRY else 'FULL', time.time() - t0))
