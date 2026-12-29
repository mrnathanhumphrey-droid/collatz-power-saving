# vr147 -- independent machine check of Astra R110 (audit AUDIT_ASTRA_R110_2026_12_29.md). Our own code only.
# Y1 Sec.8.7 template-U side-condition sweep over every X in [110000010, 114400000] (dry: every 97th X)
# Y2 Lemma 1 exact rejection gate (floor/cap equivalence)
# Y3 Theorem 4 arc consecutiveness by enumeration (all arcs starting at occupied points + random arcs, wraps included)
# Y4 every margin in the R110 Sec.13 table and Sec.14, exact Decimal at T0 = 114400000
import sys, math, random, time
from decimal import Decimal as Dm, getcontext
from fractions import Fraction as Fr
import numpy as np
getcontext().prec = 60
DRY = '--dry' in sys.argv
t0 = time.time()
LD = Dm(3).ln() / Dm(2).ln(); PD = 1 / LD
RES = []
def chk(name, ok, info=''):
    RES.append(bool(ok)); print(('PASS ' if ok else 'FAIL ') + name + (('  ' + info) if info else ''), flush=True)
rng = random.Random(14110)
print('vr147 R110 check  mode=%s' % ('DRY' if DRY else 'FULL'))

# ---------------------------------------------------------------- Y1
print('\n== Y1 Sec.8.7 sweep (our implementation)')
SC = 10 ** 40
pn = int((PD * SC).to_integral_value(rounding='ROUND_FLOOR'))   # p in (pn/SC, (pn+1)/SC)
lo_X, hi_X = 110000010, 114400000
step = 97 if DRY else 1
best = {}
def rec(k, v, X):
    if k not in best or v < best[k][0]: best[k] = (v, X)
amb = 0
for X in range(lo_X, hi_X + 1, step):
    D = 1000 * (X // 1000); m = 14 * (X // 364); K = X + m
    x = K - (84 * X) // 1000                       # ceil(K - .084X) = K - floor(.084X)
    a, r_ = divmod(x * pn, SC)                     # p*x in (a + r_/SC, a + (r_+x)/SC)
    if r_ == 0 or r_ + x >= SC: amb += 1
    smin = a + 1                                   # ceil(p x)
    y = x * pn + X * SC // 100                     # p x + .010 X (lower), X*SC/100 exact
    c_, r2 = divmod(y, SC)
    if r2 + x >= SC: amb += 1
    smax = c_                                      # floor(p x + .010X)
    rec('m', Fr(3847 * D, 100000) - m, X)
    rec('v', Fr(843 * D, 10000) - (K - x - Fr(134 * X, 1000000)), X)
    rec('lo', smin - Fr(59 * D, 100), X)
    rec('hi', Fr(6305 * D, 10000) - smax, X)
chk('Y1.0 no rounding ambiguity in ceil(px), floor(px+.010X)', amb == 0, 'ambiguous %d' % amb)
ast = {'m': (Fr(89258, 100), 110014996), 'v': (Fr('47657.132526'), 110000989), 'lo': (Fr(1341800), 110000010), 'hi': (Fr(2012593), 110000999)}
for k_ in ('m', 'v', 'lo', 'hi'):
    v, X = best[k_]; wv, wX = ast[k_]
    if DRY: chk('Y1.%s minimum > 0 (dry subsample; Astra min %s at %d)' % (k_, float(wv), wX), v > 0, 'min %.6f at %d' % (float(v), X))
    else: chk('Y1.%s minimum = Astra %s at X=%d' % (k_, float(wv), wX), v == wv and X == wX, 'got %.6f at %d' % (float(v), X))

# ---------------------------------------------------------------- Y2
print('\n== Y2 Lemma 1: J > 2^q  <=>  A+P+E+q <= m  (D = floor(2^(m-A-P-E)))')
bad = 0
for _ in range(2000 if DRY else 20000):
    m = rng.randint(5, 60); q = rng.randint(0, 20)
    A = rng.randint(0, 20); P_ = rng.randint(0, 20)
    E = Fr(rng.randint(0, 4000), rng.choice([1, 7, 64, 1000]))
    if rng.random() < .2: E = Fr(m - A - P_ - q)          # equality edge
    y = m - A - P_ - E
    # floor(2^y) >= 2^q, exactly: for y >= 0 compare 2^y >= 2^q  <=> y >= q (2^q integer); verify numerically too
    if y < 0: Dv = 0
    else:
        ip = y.numerator // y.denominator; fr = y - ip
        Dv = int(math.floor((2 ** ip) * (2 ** float(fr)) + 1e-12)) if fr else 2 ** ip
    lhs = (1 + Dv) > 2 ** q
    rhs = A + P_ + E + q <= m
    if lhs != rhs: bad += 1
chk('Y2.1 rejection gate equivalence (random, with equality edges)', bad == 0, 'mismatches %d' % bad)

# ---------------------------------------------------------------- Y3
print('\n== Y3 Theorem 4: occupied indices of every short arc form h0 + k u0, k <= D_I')
MS = range(4, 8) if DRY else range(4, 10)
boxes = withsv = arcs = wraps = multi = 0; longest = 0; bad = 0; notline = 0
for m in MS:
    R = 2 ** (m - 2)
    hs = np.arange(-(R - 1), R, dtype=np.int64)
    for M in range(m, m + 6):
        N = 2 ** M
        for s in range(1, 2 * M + 1):
            A = pow(3, -s, N); pos = (hs * A) % N
            for W in range(m, M + 1):
                boxes += 1; dl = 2 ** (M - W)
                # short vectors: 0<u<=2R-2, 0<|v|<=dl, 3^s v = u mod N
                sv = []
                for v in range(-dl, dl + 1):
                    if v == 0: continue
                    u = (pow(3, s, N) * v) % N
                    if 0 < u <= 2 * R - 2: sv.append((u, v))
                if sv:
                    withsv += 1
                    u0 = min(u for u, _ in sv)
                    # collinearity check (W >= m)
                    for (u1, v1) in sv:
                        if u1 * sv[0][1] - v1 * sv[0][0] != 0: notline += 1
                    Dmax = max(u for u, _ in sv) // u0
                else:
                    u0 = None; Dmax = 0
                starts = list(pos) + [rng.randrange(N) for _ in range(8)]
                for y0 in starts:
                    off = (pos - y0) % N
                    occ = np.sort(hs[off <= dl])
                    if len(occ) == 0: continue
                    arcs += 1
                    if (y0 + dl) >= N: wraps += 1
                    if len(occ) >= 2:
                        multi += 1; longest = max(longest, len(occ))
                        d = np.diff(occ)
                        if u0 is None or not np.all(d == u0) or len(occ) - 1 > Dmax: bad += 1
chk('Y3.1 every short arc: consecutive progression of step u0, length <= D_I+1', bad == 0,
    'boxes %d with-short-vectors %d arcs %d wrapped %d multi %d longest %d bad %d' % (boxes, withsv, arcs, wraps, multi, longest, bad))
chk('Y3.2 all short vectors collinear when W >= m', notline == 0, 'non-collinear %d' % notline)

# ---------------------------------------------------------------- Y4
print('\n== Y4 R110 Sec.13-15 margins at T0 = 114400000 (exact)')
T = 114400000; m = 14 * (T // 364); mIV = 14 * int(Dm('0.032632') * T // 14); d0 = int(Dm('0.0131') * T // 1)
b = int(((d0 + 32) / LD).to_integral_value(rounding='ROUND_CEILING')); l = int(Dm('0.13') * T // 1)
Tt = Dm(T)
def g(name, got, want, tol=Dm('0.01')):
    chk('Y4 %s = %s' % (name, want), abs(Dm(got) - Dm(want)) <= tol, 'got %s' % str(Dm(got))[:16])
g('(c) conservative .218T-3m-.0065T-3 (N-R110-a; Astra text says >11e6)', Dm('0.218') * Tt - 3 * m - Dm('0.0065') * Tt - 3, '10995627')
g('(c) sharpened .218T-m-.0065T-d0-mIV-3', Dm('0.218') * Tt - m - Dm('0.0065') * Tt - d0 - mIV - 3, '14563867')
g('(c) IV height slack 1.0401T-(T+.0065T+mIV)', Dm('1.0401') * Tt - (Tt + Dm('0.0065') * Tt + mIV), '110740')
g('(d) .084T-2m-2', Dm('0.084') * Tt - 2 * m - 2, '809618')
g('(e) .00025697T-2000', Dm('0.00025697') * Tt - 2000, '27397.368')
g('(f) .00025697T-2034-L', Dm('0.00025697') * Tt - 2034 - LD, '27361.783037499278', Dm('1e-9'))
g('(f) independent l-3m-.0065T-2', l - 3 * m - Dm('0.0065') * Tt - 2, '928428')
g('(g) .218T-l-m-.021LT-3', Dm('0.218') * Tt - l - m - Dm('0.021') * LD * Tt - 3, '1859493.08')
g('(g) .218T-3m-.021LT-3', Dm('0.218') * Tt - 3 * m - Dm('0.021') * LD * Tt - 3, '7931513.08')
g('(h) numerator .005T-L-4', Dm('0.005') * Tt - LD - 4, '571994.41')
g('(h) denominator case 1', (Dm('0.083866') * 25 / 26 - Dm('0.079')) * Tt - 1, '187659', Dm('1'))
g('(i) Lb-d0', LD * b - d0, '32.387294394275', Dm('1e-9'))
g('Sec.14.1 .026456971324T-2000-2d0', Dm('0.026456971324') * Tt - 2000 - 2 * d0, '27397.5194656', Dm('1e-6'))
g('Sec.14.2 tolerance .000256971324T-34-L', Dm('0.000256971324') * Tt - 34 - LD, '29361.93450309927', Dm('1e-9'))
au = (1 - PD) * (Dm('0.0131') * Tt + 32 + LD)
chk('Y4 (26) a_u slack .0065T-(1-p)(.0131T+32+L) > 190484', Dm('0.0065') * Tt - au > 190484, str(Dm('0.0065') * Tt - au)[:12])
hD = -(PD * PD.ln() + (1 - PD) * (1 - PD).ln()) / Dm(2).ln()
RHO2 = Dm('0.00000233'); RHO3 = Dm('0.00055'); kap = (1 - hD) / 2 - RHO2 / 8; r = Dm(1) / 26
aI = hD - (1 - hD) * r + (RHO3 * LD * Dm('0.63241') + RHO2 * (r + Dm('0.04'))) / 4 + kap * (r - Dm('0.0131'))
g('Q4 alpha_I,II (11.2)', aI, '0.94880320309436920546', Dm('1e-19'))
chk('Y4 .0065+.021L < .04 (58)', Dm('0.0065') + Dm('0.021') * LD < Dm('0.04'), str(Dm('0.0065') + Dm('0.021') * LD)[:18])
chk('Y4 perturbation rate (h-1)(1+1/26)+1/26 < -.0135', (hD - 1) * (1 + r) + r < Dm('-0.0135'), str((hD - 1) * (1 + r) + r)[:12])
chk('Y4 Q3 closure: archived c0 < 2000 < tolerance 29361', Dm(2000) < Dm('0.000256971324') * Tt - 34 - LD)

npass = sum(RES)
print('\nSUMMARY %d/%d PASS  (%s, %.1fs)' % (npass, len(RES), 'DRY' if DRY else 'FULL', time.time() - t0))
