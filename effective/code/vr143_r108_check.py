# vr143 -- independent machine check of Astra R108 (audit AUDIT_ASTRA_R108_2026_12_28.md).
# Our own code only; nothing from Astra is executed. Template functions come from our banked vr141
# (its definition header is exec'd in a separate namespace). Decimal(prec 50) for ledgers.
# --dry: reduced random tests.
import sys, os, math, random, time, itertools
from decimal import Decimal as Dm, getcontext
from math import floor, ceil, gcd, comb
import numpy as np

getcontext().prec = 50
DRY = '--dry' in sys.argv
t0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__))
src = open(os.path.join(HERE, 'vr141_r106_check.py'), encoding='utf-8-sig').read()
ns = {'__name__': 'vr141_head'}
exec(compile(src[:src.index("print('vr141 R106 check")], 'vr141_head', 'exec'), ns)

LN2 = math.log(2.0); L = math.log(3.0) / LN2; p = 1.0 / L; q_ = 1 - p
LD = Dm(3).ln() / Dm(2).ln(); PD = 1 / LD; LN2D = Dm(2).ln()
def lgD(x): return Dm(x).ln() / LN2D
def lg(x): return math.log(x) / LN2
RHO2 = Dm('0.00000233'); RHO3 = Dm('0.0019321')
hD = -(PD * lgD(PD) + (1 - PD) * lgD(1 - PD)); h = float(hD)
zD = lgD(PD / (1 - PD)); z = float(zD)
T0 = Dm(110000000)

RES = []
def chk(name, ok, info=''):
    RES.append((name, bool(ok)))
    print(('PASS ' if ok else 'FAIL ') + name + (('  ' + info) if info else ''), flush=True)
def close(name, got, want, tol):
    chk(name, abs(got - want) <= tol, 'got %.13g want %.13g diff %.2e' % (got, want, got - want))
rng = random.Random(14108)
print('vr143 R108 check  mode=%s' % ('DRY' if DRY else 'FULL'))

# ---------------------------------------------------------------- X1 constants and ledgers
print('\n== X1 constants, kappas, ledgers (Theorems 9, 11; Sec.15-16)')
nuD = lgD(2 * (PD ** 2 + (1 - PD) ** 2))
close('X1.1 nu = lg(2(p^2+q^2))', float(nuD), .095681961363925, 1e-14)
kj = nuD / 2 - RHO2 / 4
close('X1.2 kappa_joint = nu/2 - rho2/4', float(kj), .04784039818196, 1e-13)
chk('X1.3 (1-h) - kappa_joint > .00220407', (1 - hD) - kj > Dm('0.00220407'), str((1 - hD) - kj)[:12])
ke = (1 - hD) / 2
close('X1.4 kappa_eff = (1-h)/2', float(ke), .0250222364058347, 1e-15)
def c0(r): return (RHO3 * LD * Dm('0.63241') + RHO2 * (r + Dm('0.04'))) / 4
def alpha(r, Q, kap): return hD - (1 - hD) * r + c0(r) + kap * Q
r26 = Dm(1) / 26
a0 = alpha(r26, 0, 0)
close('X1.5 alpha_ad(1/26,0)', float(a0), .94851494371824, 1e-13)
rows = [('joint .0341', Dm('0.0341'), Dm('0.0015'), kj, '0.948804973'), ('adaptive .0341', Dm('0.0341'), Dm('0.00288'), ke, '0.948805277'),
        ('joint 1/26', r26, Dm('0.006065'), kj, '0.948805096'), ('adaptive 1/26', r26, Dm('0.01164'), ke, '0.948806203')]
for nm, r, Q, kap, ast in rows:
    al = alpha(r, Q, kap)
    chk('X1.6 alpha %s <= %s' % (nm, ast), al <= Dm(ast), str(al)[:14])
pf_ad = 20 + 12 * lgD(T0 + 2); pf_j = 20 + 14 * lgD(T0 + 2)
chk('X1.7 adaptive prefactor < 340.556 and margin > 11.11', pf_ad < Dm('340.557') and (Dm('0.9488094') - Dm('0.948806203')) * T0 - pf_ad > Dm('11.11'),
    'pf %s margin %s' % (str(pf_ad)[:9], str((Dm('0.9488094') - Dm('0.948806203')) * T0 - pf_ad)[:8]))
chk('X1.8 joint prefactor < 393.981 and margin > 79.45', pf_j < Dm('393.981') and (Dm('0.9488094') - Dm('0.948805096')) * T0 - pf_j > Dm('79.45'))
worst = None; ok = True
for k in range(57):
    Tn = T0 * Dm(10) ** (Dm(k) / 8)
    a1 = 20 + 12 * lgD(Tn + 2) + Dm('0.948806203') * Tn
    a2 = 5 + 3 * lgD(Tn + 2) + Dm('0.948803641') * Tn
    mx = max(a1, a2); tot = mx + lgD(1 + Dm(2) ** (min(a1, a2) - mx))
    mg = Dm('0.9488094') * Tn - tot; worst = mg if worst is None else min(worst, mg); ok = ok and mg > 0
chk('X1.9 adaptive + entropy discard < 2^{.9488094T}, T in [1.1e8,1.1e15]', ok, 'least margin %.3f bits' % float(worst))
chk('X1.10 threshold coefficient 1-h-rho2/4', abs(float(1 - hD - RHO2 / 4) - .050043890311669) < 1e-14)
need = (Dm('0.9488094') - a0) / r26
close('X1.11 coefficient needed to pay Q=r at 1/26', float(need), .0076558633257, 1e-12)
qsup = (Dm('0.9488094') - a0 - pf_ad / T0) / ke
chk('X1.12 Q_sup = .011644056.. and Q=.01164 below it', abs(qsup - Dm('0.011644056')) < Dm('1e-9') and Dm('0.01164') < qsup, str(qsup)[:12])
s1 = 2 / LN2D * (Dm('0.0065') / LD) ** 2 * 26
chk('X1.13 Lemma 1 saving > .00126173 > h-.9488094', s1 > Dm('0.00126173') and s1 > hD - Dm('0.9488094'), str(s1)[:12])
chk('X1.14 .0065 + .021L < .04', Dm('0.0065') + Dm('0.021') * LD < Dm('0.04'), str(Dm('0.0065') + Dm('0.021') * LD)[:14])
chk('X1.15 reverse-3 margin .084-2/26-.0065 > .00057692', Dm('0.084') - 2 * r26 - Dm('0.0065') > Dm('0.00057692'), str(Dm('0.084') - 2 * r26 - Dm('0.0065'))[:12])
chk('X1.16 two-layout left: (1-1/26+.218) > (1+2/26+.0065); right .084-2/26 > 0',
    1 - r26 + Dm('0.218') > 1 + 2 * r26 + Dm('0.0065') and Dm('0.084') - 2 * r26 > 0)
b2 = Dm('1.03') - r26 + Dm('0.01164') - Dm('0.718')
xL = Dm('0.718') + r26 - Dm('0.020') - Dm('0.01164'); xR = 1 - b2 + Dm('0.010')
chk('X1.17 Sec.22 b2, x_L = x_R, deficit, zeta*', abs(b2 - Dm('0.2851784615384615')) < Dm('1e-15') and abs(xL - xR) < Dm('1e-40')
    and abs(Dm('1.030') - (b2 + Dm('0.718')) - Dm('0.0268215384615384')) < Dm('1e-15') and abs(Dm('0.718') + b2 - 1 - Dm('0.0031784615384615')) < Dm('1e-15'))
chk('X1.18 17434/650000 = 1/26 - .01164', Dm(17434) / Dm(650000) == r26 - Dm('0.01164') or abs(Dm(17434) / Dm(650000) - (r26 - Dm('0.01164'))) < Dm('1e-40'))

# ---------------------------------------------------------------- X2 templates for Theorem 2 / Lemma 3
print('\n== X2 Theorem 2 template margins at r = 1/26 (vr141 template code)')
D_E = Dm('0.782') - Dm(1000) / T0
chk('X2.1 E: m/D < .049185 < .0494', r26 / D_E < Dm('0.049185'), str(r26 / D_E)[:10])
chk('X2.2 E: s_T/D < .808718 < .81; lower > .60', Dm('0.63241') / D_E < Dm('0.808718') and PD > Dm('0.60'))
chk('X2.3 U: m/D < .03847 at D = T-999', r26 / (1 - Dm(999) / T0) < Dm('0.03847'), str(r26 / (1 - Dm(999) / T0))[:12])
chk('X2.4 U: .084/(1-999/T) < .084001 < .0843', Dm('0.084') / (1 - Dm(999) / T0) < Dm('0.084001'))
lowU = PD * (1 + Dm('0.0341') - Dm('0.084')); upU = max(PD * (1 - (Dm('0.084') - r)) + Dm('0.021') for r in (Dm('0.0341'), r26)) / (1 - Dm(1000) / T0)
chk('X2.5 U band at latest cut: [%.5f, %.5f] inside [.59,.6305]' % (lowU, upU), lowU > Dm('0.59') and upU < Dm('0.6305'))
for key, beta, raw, allow in [('E', .81, .00011086, 2000 / (.782 * 1.1e8 - 1000)), ('U', .6305, .00020293, 2000 / (1.1e8 - 999))]:
    Tm, band, u, v, _ = ns['TPL'][key]
    sur, _d = ns['full_surplus'](Tm, beta, u, v)
    chk('X2.6 %s raw surplus > %.8f and certified > %.8f' % (key, raw, raw - (.000025 if key == 'E' else .00002)), sur > raw and sur - allow > raw - (.000025 if key == 'E' else .00002), '%.10f' % sur)
for key, P2w, Q2w in [('E', 41474 / 148996, 49858 / 148996), ('U', 47204 / 163216, 54672 / 163216)]:
    Tm = ns['TPL'][key][0]
    chk('X2.7 %s P2/Q2 rationals' % key, abs(ns['P2'](Tm) - P2w) < 1e-15 and abs(ns['Q2'](Tm) - Q2w) < 1e-15)

# ---------------------------------------------------------------- block polynomials (shared)
def block_words(n, c):
    """all words of length n with c ones: list of (A, weight) with A = sum 2^k 3^{c - ones(<=k)}"""
    out = []
    w = p ** c * q_ ** (n - c)
    for ones in itertools.combinations(range(n), c):
        A = 0; seen = 0
        for k in ones:
            seen += 1; A += (1 << k) * 3 ** (c - seen)
        out.append((A, w))
    return out
def energy(words):
    acc = {}
    for A1, w1 in words:
        for A2, w2 in words:
            acc[A1 + A2] = acc.get(A1 + A2, 0.0) + w1 * w2
    return sum(v * v for v in acc.values())
def poly_vals(words, thetas):
    A = np.array([float(a) for a, _ in words]); W = np.array([w for _, w in words])
    # exact phase via integer arithmetic mod 1 when theta = num/2^e is dyadic: thetas passed as (num, e)
    out = []
    for num, e in thetas:
        mod = 1 << e
        ph = np.array([((num * a) % mod) / mod for a, _ in words])
        out.append(abs(np.sum(W * np.exp(2j * math.pi * ph))))
    return np.array(out)

# ---------------------------------------------------------------- X3 Lemma 5 (12),(14); Theorem 10 (27), tail
print('\n== X3 Lemma 5 injectivity, (12), (14); Theorem 10 (27) and tail moment')
bad_inj = bad12 = bad14 = bad27 = badtail = 0; nt = 0
for d in range(2, 11 if DRY else 13):
    mod = 1 << d
    allX = set()
    for c in range(0, d + 1):
        ws = block_words(d, c)
        res = [a % mod for a, _ in ws]
        if len(set(res)) != len(res): bad_inj += 1
        inv = pow(pow(3, c, mod), -1, mod)
        for a, _ in ws: allX.add((-inv * a) % mod)
        # (12) on a random subset, random theta0, odd b
        sub = [wv for wv in ws if rng.random() < .7] or ws
        th0 = rng.random(); b = rng.randrange(1, mod, 2)
        Ai = np.array([a % mod for a, _ in sub], dtype=np.int64); Af = np.array([float(a) for a, _ in sub])
        W = np.array([w for _, w in sub])
        jj = np.arange(mod, dtype=np.int64)
        ph = ((b * jj[:, None]) % mod * Ai[None, :]) % mod / mod + th0 * Af[None, :]
        vv = np.abs(np.exp(2j * math.pi * ph) @ W)
        tot2 = float(np.sum(vv ** 2)); tot4 = float(np.sum(vv ** 4))
        if abs(tot2 - mod * float(np.sum(W * W))) > 1e-9 * max(1, tot2): bad12 += 1
        if tot4 > 3 * 2 ** (float(RHO2) * d) + 1e-12: bad14 += 1
        # (27): equal weights at fixed count
        dl = c - p * d
        if mod * float(np.sum(W * W)) > 2 ** ((1 - h) * d + z * dl) * (1 + 1e-12): bad27 += 1
        # tail: uniform weights 2^-d, fourth moment over complete grid <= 1
        Aw = np.array([a % mod for a, _ in ws], dtype=np.int64)
        ph = (jj[:, None] * Aw[None, :]) % mod / mod
        t4 = float(np.sum(np.abs(np.exp(2j * math.pi * ph) @ np.full(len(ws), 2.0 ** -d)) ** 4))
        if t4 > 1 + 1e-12: badtail += 1
        nt += 1
    if len(allX) != mod: bad_inj += 1
chk('X3.1 A mod 2^d injective at fixed count; -3^{-s}A bijective over all words', bad_inj == 0, 'violations %d' % bad_inj)
chk('X3.2 (12) complete-grid second moment = 2^d sum w^2 (%d cases)' % nt, bad12 == 0, 'violations %d' % bad12)
chk('X3.3 (14) fourth moment <= 3*2^{rho2 d}', bad14 == 0, 'violations %d' % bad14)
chk('X3.4 (27) 2^d sum w^2 <= 2^{(1-h)d + z delta}', bad27 == 0, 'violations %d' % bad27)
chk('X3.5 Thm 10 tail: uniform-weight fourth moment <= 1 at fixed count', badtail == 0, 'violations %d' % badtail)

# ---------------------------------------------------------------- X4 Lemma 4 digit intervals
print('\n== X4 Lemma 4 (two digit intervals) on random injective rectangles')
def v2(n):
    assert n != 0
    n = abs(n); c = 0
    while n % 2 == 0: n //= 2; c += 1
    return c
def lemma4(u, v, M, N, m):
    """our implementation of the Lemma 4 construction; returns list of (a, d)"""
    if M == 1 and N == 1: return []
    if N == 1: return [(v2(u), ceil(lg(M)) if M > 1 else 0)]
    if M == 1: return [(v2(v), ceil(lg(N)))]
    a = min(v2(u), v2(v))
    box = [(k, l) for k in range(-(M - 1), M) for l in range(-(N - 1), N) if (k, l) != (0, 0)]
    def vecs(b): return [(k, l) for k, l in box if (k * u + l * v) % (1 << b) == 0]
    def indep(vs):
        for i in range(len(vs)):
            for j in range(i + 1, len(vs)):
                if vs[i][0] * vs[j][1] - vs[i][1] * vs[j][0] != 0: return True
        return False
    b = a + 1
    while indep(vecs(b)): b += 1
    assert b <= m
    vs = vecs(b); out = [(a, b - a)]
    if not vs: return out
    k0, l0 = min(vs, key=lambda t: max(abs(t[0]), abs(t[1])))
    H = min(((M - 1) // abs(k0)) if k0 else 10 ** 9, ((N - 1) // abs(l0)) if l0 else 10 ** 9)
    a2 = v2(k0 * u + l0 * v)
    d2 = min(floor(lg(H)) + 1, m - a2)
    out.append((a2, d2))
    return out
def digits(x, a, d): return (x >> a) & ((1 << d) - 1)
NL = 300 if DRY else 4000
bad = two = tried = 0
while tried < NL:
    m = rng.randint(10, 18); u = rng.randint(1, 1 << (m - 2)); v = rng.randint(1, 1 << (m - 2))
    M = rng.randint(1, 12); N = rng.randint(1, 12)
    pts = [(k * u + l * v) for k in range(M) for l in range(N)]
    if len({x % (1 << m) for x in pts}) != len(pts): continue
    tried += 1
    iv = lemma4(u, v, M, N, m)
    if len(iv) == 2: two += 1
    tot = sum(d for _, d in iv)
    okv = (2 ** tot <= 8 * M * N) and all(0 <= a and a + d <= m for a, d in iv)
    for _ in range(3):
        g = rng.randrange(1 << m); xs = [(g + x) % (1 << m) for x in pts]
        if iv:
            a1, d1 = iv[0]
            okv &= len({x & ((1 << a1) - 1) for x in xs}) == 1
            if len(iv) == 2:
                a2, d2 = iv[1]; cls = {}
                for x in xs: cls.setdefault(digits(x, a1, d1), []).append(x)
                okv &= all(len({x & ((1 << a2) - 1) for x in c}) == 1 for c in cls.values())
            proj = {tuple(digits(x, a, d) for a, d in iv) for x in xs}
            okv &= len(proj) == len(xs)
        else:
            okv &= len(xs) == 1
    if not okv: bad += 1
chk('X4.1 Lemma 4: digit agreement, conditional agreement, injectivity, 2^{d1+d2} <= 8MN (%d rectangles, %d two-interval)' % (NL, two), bad == 0 and two > 0, 'violations %d' % bad)

# ---------------------------------------------------------------- X5 (25) and Lemma 7 / Theorem 8 chain with actual block polynomials
print('\n== X5 (25) v2(u_A) = A_1 by lattice enumeration; Theorem 8 chain and (17),(18), Lemma 7 on actual blocks')
def v3(n):
    assert n != 0
    n = abs(n); c = 0
    while n % 3 == 0: n //= 3; c += 1
    return c
def shortline(mod_exp, s, bound, umax):
    mod = 1 << mod_exp; inv3 = pow(pow(3, s, mod), -1, mod); sh = []
    for uu in range(1, umax + 1):
        vv = (uu * inv3) % mod
        if vv > mod // 2: vv -= mod
        if abs(vv) <= bound: sh.append((uu, vv))
    return sh
def path(K):
    sp = [0]
    for j in range(1, K + 1):
        bt = 1 if rng.random() < p else 0
        if sp[-1] + bt < p * (j - 1): bt = 1
        sp.append(sp[-1] + bt)
    return sp
bad25 = n25 = 0
for _ in range(300 if DRY else 3000):
    m = rng.randint(6, 11); Tn = rng.randint(4 * m + 8, 4 * m + 50); K = Tn + m
    sp = path(K); a = [L * sp[j] - j for j in range(K + 1)]
    R = 2 ** (m - 2); umax = 2 * R - 2
    x = rng.randint(2 * m, 2 * m + 4); s = sp[x]
    W = (x - m) + a[x] - min(a[m:x + 1])
    sh = shortline(Tn, s, 2.0 ** (K - m - W), umax)
    if not sh: continue
    u0, v0 = sh[0]
    num = 3 ** s * v0; den = u0; g = gcd(num, den); Y = num // g; e = den // g
    if e < 0: Y, e = -Y, -e
    B = v2(Y - e); A = max(Tn - B, 0); n25 += 1
    if v2(u0) != A or e % 2 == 0: bad25 += 1
chk('X5.1 (25) v2(u_A) = (T-B)_+ = A_1, e odd (%d left directions)' % n25, bad25 == 0 and n25 > 0, 'violations %d' % bad25)

def instance(ri):
    """one small 4-block instance with actual block polynomials; returns dict of checks"""
    m = 8; R = 2 ** (m - 2); H = list(range(-R + 1, R)); umax = 2 * R - 2
    x = rng.randint(2 * m, 2 * m + 4); Tn = x + rng.randint(m, m + 4); K = Tn + m
    sp = path(K)
    blocks = {'L': (0, m), 'A': (m, x), 'B': (x, Tn)}
    words = {k: block_words(j - i, sp[j] - sp[i]) for k, (i, j) in blocks.items()}
    def thetas(i, j, hs):
        e = K - i; mod = 1 << e; inv = pow(pow(3, sp[j], mod), -1, mod)
        return [((hh * inv) % mod, e) for hh in hs]
    vals = {k: dict(zip(H, poly_vals(words[k], thetas(i, j, H)))) for k, (i, j) in blocks.items()}
    # steps: actual short lines if present (Delta = 2^-W), else random small steps
    steps = {}
    for k in ('A', 'B'):
        i, j = blocks[k]; W = (j - i) + (L * sp[j] - j) - min(L * sp[t] - t for t in range(i, j + 1))
        sh = shortline(K - i, sp[j], 2.0 ** (K - i - W), umax)
        if sh:
            u0, v0 = sh[0]; D = floor(min(umax / u0, 2.0 ** (K - i - W) / abs(v0)))
        else:
            u0 = rng.randint(1, 9); D = rng.randint(4, 12)
        steps[k] = (u0, 1 + D // 4)
    (uA, MA), (uB, MB) = steps['A'], steps['B']
    pts = [kk * uA + ll * uB for kk in range(MA) for ll in range(MB)]
    if len({t % (1 << m) for t in pts}) != len(pts): return None
    iv = lemma4(uA, uB, MA, MB, m) if MB > 1 or MA > 1 else []
    # terminal block [T,K): partition digit positions [0,m) into selected iv and complements
    sel = sorted(iv); cuts_ = []; pos = 0
    for a_, d_ in sel:
        if a_ > pos: cuts_.append((pos, a_ - pos, False))
        if d_ > 0: cuts_.append((a_, d_, True))
        pos = a_ + d_
    if pos < m: cuts_.append((pos, m - pos, False))
    def sub_vals(a_, d_, hs):
        i, j = K - a_ - d_, K - a_
        ws = block_words(d_, sp[j] - sp[i]); return poly_vals(ws, thetas(i, j, hs))
    G = list(range(1 << m))
    Sg = np.ones(len(G)); R0g = np.ones(len(G))
    for a_, d_, isSel in cuts_:
        vv = sub_vals(a_, d_, G)
        if isSel: Sg *= vv
        else: R0g *= vv
    # product word set of the terminal block (subblock counts fixed at the cut points), whole-block A
    ctot = sp[K] - sp[Tn]; pw = []
    for ones in itertools.combinations(range(m), ctot):
        oset = set(ones)
        if any(sum(1 for t in range(m - a_ - d_, m - a_) if t in oset) != sp[K - a_] - sp[K - a_ - d_] for a_, d_, _ in cuts_):
            continue
        A = 0; seen = 0
        for k in ones:
            seen += 1; A += (1 << k) * 3 ** (ctot - seen)
        pw.append((A, p ** ctot * q_ ** (m - ctot)))
    full = poly_vals(pw, thetas(Tn, K, G))
    fact_ok = np.max(np.abs(full - Sg * R0g)) < 1e-12
    S = lambda hh: Sg[hh % (1 << m)]; R0 = lambda hh: R0g[hh % (1 << m)]
    PA = lambda hh: vals['A'].get(hh, 0.0); PB = lambda hh: vals['B'].get(hh, 0.0)
    F = sum(vals['L'][hh] * PA(hh) * PB(hh) * S(hh) * R0(hh) for hh in H)
    lo = -R - MA * uA - MB * uB - 2
    GA = sum(max(PA(gg + kk * uA) ** 4 for kk in range(MA)) for gg in range(lo, R + 1))
    GB = sum(max(PB(gg + ll * uB) ** 4 for ll in range(MB)) for gg in range(lo, R + 1))
    Smax = max(sum(S(gg + kk * uA + ll * uB) ** 2 for kk in range(MA) for ll in range(MB)) for gg in G)
    LamL = sum(vals['L'][hh] ** 4 for hh in H)
    Rsum = float(np.sum(R0g ** 4 * Sg ** 2))
    dsel = sum(d_ for _, d_ in iv); ncomp = sum(1 for c in cuts_ if not c[2])
    chain = (GA * GB / (MA * MB)) ** .25 * Smax ** .25 * LamL ** .25 * Rsum ** .25
    nu = float(nuD)
    return dict(fact=fact_ok, chain=F <= chain * (1 + 1e-9), s17=Smax <= 2 ** (nu * dsel) * (1 + 1e-9),
                s18=Rsum <= 3 ** ncomp * 2 ** (float(RHO2) * (m - dsel) + nu * dsel) * (1 + 1e-9),
                dsel=dsel, ratio=F / chain if chain > 0 else 0, ncomp=ncomp <= 3)
NI = 8 if DRY else 60
agg = dict(fact=0, chain=0, s17=0, s18=0, ncomp=0); done = 0; nontriv = 0; rmax = 0
while done < NI:
    res = instance(done)
    if res is None: continue
    done += 1
    for k in agg: agg[k] += 0 if res[k] else 1
    if res['dsel'] > 0: nontriv += 1
    rmax = max(rmax, res['ratio'])
chk('X5.2 terminal polynomial = S * R0 (subblock factorization, Lemma 6) on %d instances' % NI, agg['fact'] == 0, 'violations %d' % agg['fact'])
chk('X5.3 Theorem 8 chain F <= (G_A G_B/(M_A M_B))^{1/4} Smax^{1/4} Lam_L^{1/4} R^{1/4} (%d with digit intervals)' % nontriv, agg['chain'] == 0 and nontriv > 0, 'violations %d, max ratio %.3f' % (agg['chain'], rmax))
chk('X5.4 (17) rectangle second moment <= 2^{nu d}', agg['s17'] == 0, 'violations %d' % agg['s17'])
chk('X5.5 (18) sum |R0|^4|S|^2 <= 3^{#comp} 2^{rho2(m-d)+nu d}, #comp <= 3', agg['s18'] == 0 and agg['ncomp'] == 0, 'violations %d' % agg['s18'])

# Lemma 7 on actual clustered blocks (single-line hypothesis checked directly)
bad7 = n7 = 0; tries = 0
while n7 < (15 if DRY else 120) and tries < (600 if DRY else 4000):
    tries += 1
    m = rng.randint(7, 8); R = 2 ** (m - 2); umax = 2 * R - 2; Hs = list(range(-R + 1, R))
    d = rng.randint(m, m + 2); c = rng.randint(ceil(p * d) - 1, min(d, ceil(p * d) + 1))
    e = m + d + rng.randint(0, 2)          # modulus exponent K - i
    W = d                                    # Delta = 2^-W (minimum excess at block end)
    s = c + rng.randint(0, 3)
    mod = 1 << e; inv = pow(pow(3, s, mod), -1, mod)
    th = {hh: ((hh * inv) % mod) / mod for hh in Hs}
    Dl = 2.0 ** -W
    close_pairs = [(h1, h2) for h1 in Hs for h2 in Hs if h1 < h2 and min(abs(th[h1] - th[h2]), 1 - abs(th[h1] - th[h2])) < Dl]
    if not close_pairs: continue
    diffs = sorted({h2 - h1 for h1, h2 in close_pairs}); u0 = diffs[0]
    if any(df % u0 for df in diffs): continue          # hypothesis: single line
    Dm_ = max(diffs) // u0; M = 1 + Dm_ // 4
    ws = block_words(d, c)
    f = dict(zip(Hs, poly_vals(ws, [((hh * inv) % mod, e) for hh in Hs])))
    D0 = max(a_ for a_, _ in ws); I4 = energy(ws)
    lhs = sum(max(f.get(gg + kk * u0, 0.0) ** 4 for kk in range(M)) for gg in range(-R - M * u0 - 1, R + 1))
    rhs = 5 * M * (1 / Dl + 8 * math.pi * D0) * I4
    n7 += 1
    if lhs > rhs * (1 + 1e-9): bad7 += 1
chk('X5.6 Lemma 7 sliding-max bound on actual clustered blocks (%d cases)' % n7, bad7 == 0 and n7 > 0, 'violations %d' % bad7)

# ---------------------------------------------------------------- X6 Sec.22 k values (vr141 templates)
print('\n== X6 Sec.22 actual-beta k values')
TC = ns['TPL']['C'][0]; TB = ns['TPL']['B'][0]
_, I0C, _ = ns['assign'](TC, 1.0, 0.0, False); _, I0B, _ = ns['assign'](TB, 1.0, 0.0, False)
J0C = ns['J0f'](TC)[1]; J0B = ns['J0f'](TB)[1]
def kN(Tm, I0, J0, beta): return (ns['V1'](Tm) - ns['B0'](Tm, beta) + ns['Qc'](Tm, beta) - I0) / J0
b2f = float(b2)
for key, Tm, I0, J0, beta, w_ in [('C', TC, I0C, J0C, 1 / .718, dict(E=-.423351907548, mu=.114791101799, B0=.231905186653, Q=.000036259670, k=.026417205068)),
                                  ('B', TB, I0B, J0B, p / b2f, dict(E=-.144828301775, mu=.481301037192, B0=.197094278298, Q=.000005622124, k=.029537310751))]:
    close('X6.%s E' % key, ns['Efun'](Tm, beta), w_['E'], 5e-12)
    close('X6.%s mu0' % key, ns['mu0'](Tm, beta), w_['mu'], 5e-12)
    close('X6.%s B0' % key, ns['B0'](Tm, beta), w_['B0'], 5e-12)
    close('X6.%s Q' % key, ns['Qc'](Tm, beta), w_['Q'], 5e-13)
    close('X6.%s k' % key, kN(Tm, I0, J0, beta), w_['k'], 5e-12)
chk('X6.1 height margins .020-.718k_C > .00103244, .010-b2 k_B > .00157659',
    .020 - .718 * kN(TC, I0C, J0C, 1 / .718) > .00103244 and .010 - b2f * kN(TB, I0B, J0B, p / b2f) > .00157659)
chk('X6.2 layout IV tests on the new pair: .718 k_C(1.0402/.718) < .020, b2 k_B(.63255/b2) < .010',
    .718 * kN(TC, I0C, J0C, 1.0402 / .718) < .020 and b2f * kN(TB, I0B, J0B, .63255 / b2f) < .010)

# ---------------------------------------------------------------- X7 Theorem 13 (39) on random rank-1/2 factorizations
print('\n== X7 Theorem 13 (39): ||A B^t||_F >= lam(A) lam(B)/sqrt(s)')
def gauss_min(b1, b2_):
    b1 = np.array(b1, float); b2_ = np.array(b2_, float)
    for _ in range(200):
        if b2_ @ b2_ < b1 @ b1: b1, b2_ = b2_, b1
        mu = round((b1 @ b2_) / (b1 @ b1))
        if mu == 0: break
        b2_ = b2_ - mu * b1
    return math.sqrt(min(b1 @ b1, b2_ @ b2_))
bad = 0
for _ in range(500 if DRY else 5000):
    s = rng.choice([1, 2]); n1 = rng.randint(s, 5); n2 = rng.randint(s, 5)
    A = np.array([[rng.randint(-6, 6) for _ in range(s)] for _ in range(n1)], float)
    B = np.array([[rng.randint(-6, 6) for _ in range(s)] for _ in range(n2)], float)
    if np.linalg.matrix_rank(A) < s or np.linalg.matrix_rank(B) < s: continue
    if s == 1: la = np.linalg.norm(A[:, 0]); lb = np.linalg.norm(B[:, 0])
    else: la = gauss_min(A[:, 0], A[:, 1]); lb = gauss_min(B[:, 0], B[:, 1])
    if np.linalg.norm(A @ B.T) < la * lb / math.sqrt(s) - 1e-9: bad += 1
chk('X7.1 (39) on random integer factorizations', bad == 0, 'violations %d' % bad)

npass = sum(1 for _, ok in RES if ok)
print('\nSUMMARY %d/%d PASS  (%s, %.1fs)' % (npass, len(RES), 'DRY' if DRY else 'FULL', time.time() - t0))
