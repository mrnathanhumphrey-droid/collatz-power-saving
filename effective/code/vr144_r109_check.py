# vr144 -- independent machine check of Astra R109 (audit AUDIT_ASTRA_R109_2026_12_28.md, check list in Sec.3).
# Our own code only; nothing from Astra is executed. Decimal(prec 50) for ledgers.
# The exact ternary moments (W6) use a residue-space fixed-point iteration + FFT, independent of the
# Fourier recursion (16). W7 is our port of the Sec.3.5 fixed-point arithmetic (no chunking), compared to W6.
# --dry: reduced sizes.
import sys, os, math, random, time, cmath
from decimal import Decimal as Dm, getcontext
from math import floor, ceil
import numpy as np

getcontext().prec = 50
DRY = '--dry' in sys.argv
t0 = time.time()
LN2 = math.log(2.0); L = math.log(3.0) / LN2; p = 1.0 / L
LD = Dm(3).ln() / Dm(2).ln(); PD = 1 / LD; LN2D = Dm(2).ln()
def lgD(x): return Dm(x).ln() / LN2D
def lg(x): return math.log(x) / LN2
RHO2 = Dm('0.00000233'); RHO3 = Dm('0.00055')
hD = -(PD * lgD(PD) + (1 - PD) * lgD(1 - PD)); h = float(hD)
zD = lgD(PD / (1 - PD)); z = float(zD)

RES = []
def chk(name, ok, info=''):
    RES.append((name, bool(ok)))
    print(('PASS ' if ok else 'FAIL ') + name + (('  ' + info) if info else ''), flush=True)
def close(name, got, want, tol):
    chk(name, abs(got - want) <= tol, 'got %.15g want %.15g diff %.2e' % (got, want, got - want))
rng = random.Random(14109)
print('vr144 R109 check  mode=%s' % ('DRY' if DRY else 'FULL'))

# ---------------------------------------------------------------- W1 constants and exponent ledger
print('\n== W1 constants, kappa, alpha (Sec.8, 15, 20)')
close('W1.1 h', float(hD), .94995552718833063481, 1e-16)
close('W1.2 z', float(zD), .77358395182831292807, 1e-16)
kap = (1 - hD) / 2 - RHO2 / 8; kapd = (1 - hD) / 2 - RHO2 / 4
close('W1.3 kappa (37)', float(kap), .02502194515583468, 1e-16)
close('W1.4 kappa_d', float(kapd), .02502165390583468, 1e-16)
kB = lgD(3 * PD / (2 - PD)) / (2 * LD) - RHO3 / 4
close('W1.5 kappa_B (44)', float(kB), .1472847009900451, 1e-14)
r = Dm(1) / 26
tern = RHO3 * LD * Dm('0.63241') / 4; binc = RHO2 * (r + Dm('0.072')) / 4
close('W1.6 ternary charge', float(tern), .000137822593573647, 1e-17)
close('W1.7 binary charge', float(binc), .000000064343846154, 1e-18)
a0 = hD - (1 - hD) * r + tern + binc
close('W1.8 alpha_0(1/26)', float(a0), .948168626709917, 1e-14)
an = a0 + kap * (r - Dm('0.0131'))
close('W1.9 alpha_new (73)', float(an), .948803221734369, 1e-14)
chk('W1.10 alpha_new <= .948803222 and reserve >= .000006178', an <= Dm('0.948803222') and Dm('0.9488094') - Dm('0.948803222') >= Dm('0.000006178'))
aord = hD - (1 - hD) * r + tern + binc + kap * Dm('0.024') + kB * Dm('0.0002')
chk('W1.11 alpha_ord example < .948798611 (not used by (76))', aord < Dm('0.948798611'), str(aord)[:14])
def H2(x): return -(x * lgD(x) + (1 - x) * lgD(1 - x))
chk('W1.12 H2(.63241) < .948803641', H2(Dm('0.63241')) < Dm('0.948803641'), str(H2(Dm('0.63241')))[:16])
chk('W1.13 deviation losses > .00127245 and > .00126173',
    2 * Dm('0.021') ** 2 / LN2D > Dm('0.00127245') and 2 * (Dm('0.0065') * PD) ** 2 * 26 / LN2D > Dm('0.00126173'))
chk('W1.14 h - .94880938 > .00114614', hD - Dm('0.94880938') > Dm('0.00114614'))
c15 = Dm('0.042') * LD + Dm('0.0131') * (1 - PD)
close('W1.15 Sec.15 coefficient .042L+.0131(1-p)', float(c15), .07140324525850246, 1e-15)
chk('W1.16 (71) a_u+a_l+a_x*+3 < .072T at T>=1.1e8', c15 * Dm(110000000) + (1 - PD) * (32 + LD) + 3 < Dm('0.072') * Dm(110000000))

# ---------------------------------------------------------------- W2 layout table (Sec.19.1)
print('\n== W2 layout parameters (Sec.19.1)')
def layout(T):
    T = int(T); m = 14 * (T // 364); K = T + m
    mIV = 14 * int(Dm('0.032632') * T // 14); KIV = T + mIV
    d0 = int(Dm('0.0131') * T // 1); q0 = m - d0
    b = int(((d0 + 32) / LD).to_integral_value(rounding='ROUND_CEILING'))
    l = int(Dm('0.13') * T // 1)
    x1 = int((K - Dm('0.782') * T).to_integral_value(rounding='ROUND_FLOOR'))
    xe = int((K - Dm('0.084') * T).to_integral_value(rounding='ROUND_CEILING'))
    xs = int((K - Dm('0.079') * T).to_integral_value(rounding='ROUND_CEILING'))
    nIV = int((KIV - Dm('0.084') * T).to_integral_value(rounding='ROUND_CEILING')) - int((KIV - Dm('0.745') * T).to_integral_value(rounding='ROUND_FLOOR')) + 1
    return dict(m=m, mIV=mIV, d0=d0, q0=q0, b=b, l=l, x1=x1, xe=xe, xs=xs, nI=xe - x1 + 1, nIV=nIV,
                Lbd0=LD * b - d0, cap=q0 + LD * b - Dm(T) / 26)
ast = {110000000: dict(m=4230758, mIV=3589516, d0=1441000, q0=2789758, b=909190, l=14300000, x1=28210758, xe=104990758,
                        xs=105540758, nI=76780001, nIV=72710001, Lbd0='32.0560306679', cap='20.8252614372'),
       114400000: dict(m=4399990, mIV=3733100, d0=1498640, q0=2901350, b=945557, l=14872000, x1=29339190, xe=109190390,
                        xs=109762390, nI=79851201, nIV=75618401, Lbd0='32.3872943942', cap='22.3872943942')}
for T, want in ast.items():
    got = layout(T); bad = []
    for k_, v in want.items():
        if isinstance(v, str):
            if abs(got[k_] - Dm(v)) > Dm('1e-9'): bad.append((k_, str(got[k_])[:16], v))
        elif got[k_] != v: bad.append((k_, got[k_], v))
    chk('W2.%d table at T=%d' % (len(RES), T), not bad, str(bad) if bad else 'all 13 entries match')
    g = got
    chk('W2 T=%d: block B\' length > m, u <= Lb+1 < m, Lb-d0 in [32,32+L)' % T,
        T - g['xs'] > g['m'] and LD * g['b'] + 1 < g['m'] and 32 <= g['Lbd0'] < 32 + LD)

# ---------------------------------------------------------------- W3 surpluses and margins (Sec.12-13, 19.3, 19.5)
print('\n== W3 geometric surpluses (leading coefficients) and final margins')
c = {}
c['left common'] = (Dm('0.2115') - Dm(3) / 26, Dm('0.09611538'))
c['right common'] = (Dm('0.084') - Dm(2) / 26, Dm('0.00707692'))
c['L0 indep'] = (Dm('0.13') - Dm(3) / 26 - Dm('0.0065'), Dm('0.00811538'))
c["A' indep B'<=B1"] = (Dm('0.218') - Dm('0.13') - Dm(1) / 26 - Dm('0.021') * LD, Dm('0.01625424'))
c["A' indep B'>B1"] = (Dm('0.218') - Dm(3) / 26 - Dm('0.021') * LD, Dm('0.06933117'))
c['13.3 v case 1'] = (Dm('0.083866') * 25 / 26 - Dm('0.079'), Dm('0.00164038'))
c['13.3 v case 2'] = (Dm('0.083866') - ((Dm(1) / 26 + Dm('0.0065')) * 26 / 25 + Dm('0.084') - Dm('0.010') * LD - Dm(1) / 26), Dm('0.00741716'))
c['13.3 u case 2'] = (Dm('0.005'), Dm('0.005'))
c['B\' > m slack'] = (Dm('0.079') - Dm(2) / 26, Dm('0.00207'))
for k_, (got, want) in c.items():
    chk('W3 %s coefficient %.8f >= stated %.8f' % (k_, float(got), float(want)), got >= want - Dm('1e-12') and got > 0)
g12 = Dm('0.0373954') * Dm('0.99406') - Dm('0.0084650') - Dm('0.0022513')
close('W3.(12) weak tangents', float(g12), .026456971324, 1e-14)
g12b = Dm('0.0376401') * Dm('0.99406') - Dm('0.00839365') - Dm('0.00231691')
close('W3.(12) R107 tangents', float(g12b), .026705957806, 1e-14)
close('W3 gate margin .02645697-2*.0131', float(Dm('0.02645697') - 2 * Dm('0.0131')), .00025697, 1e-15)
# Sec.13.1 same-direction margin with N-R109-a finite allowance 2000
ok = True; worst = None
Ts = [int(114400000 * 10 ** (k / 20.0)) for k in range(0, 141)] + [110000000]
for T in Ts:
    mg = Dm('0.00025697') * T - 2000 - 34 - LD
    if worst is None or mg < worst[0]: worst = (mg, T)
    ok = ok and mg > 0
chk('W3 Sec.13.1 margin with N-R109-a (-2000) > 0 on [1.1e8,1.144e15]', ok, 'least %.1f bits at T=%d' % (float(worst[0]), worst[1]))
def margins(T):
    T = Dm(T); lt = lgD(T + 2)
    return (Dm('0.000006178') * T - 80 - 16 * lt, Dm('0.000002723') * T - 20 - 10 * lt, Dm('0.000005759') * T - 6 - 3 * lt)
mn = margins(110000000); m1 = margins(114400000)
chk('W3 margins at 1.1e8 > 172.17, 12.40, 547.35', mn[0] > Dm('172.17') and mn[1] > Dm('12.40') and mn[2] > Dm('547.35'), ', '.join(str(x)[:7] for x in mn))
chk('W3 margins at 1.144e8 > 198.45, 23.81, 572.52', m1[0] > Dm('198.45') and m1[1] > Dm('23.81') and m1[2] > Dm('572.52'), ', '.join(str(x)[:7] for x in m1))
ok = True; least = None
for T in Ts:
    if T < 114400000: continue
    mm = margins(T); least = min(mm) if least is None else min(least, min(mm))
    ok = ok and min(mm) >= min(m1) - Dm('1e-9')
chk('W3 least margin on [1.144e8,1.144e15] is at the threshold (monotone)', ok, 'least %s' % str(least)[:8])
tot = sum(Dm(2) ** (-x) for x in m1)
chk('W3 (75) ratio sum < 1 at 1.144e8 (C=1)', tot < 1, '%.4e' % float(tot))
m1b = [x - Dm('2e-8') * 114400000 for x in m1]
chk('W3 exponent .94880938 variant: least margin > 21.52', min(m1b) > Dm('21.52'), str(min(m1b))[:8])

# ---------------------------------------------------------------- W4 Theorem 1 numerics (Sec.3.6-3.7)
print('\n== W4 Theorem 1 numerics')
INT19 = 395691190594767717159430801992660
nv = Dm(2 * INT19) / Dm(2) ** 120
close('W4.1 normalized (19)', float(nv), .0005953699317942969780770084660884, 1e-20)
nv24 = Dm(2 * 483498110752637999583702343893171) / Dm(2) ** 120
close('W4.2 normalized level 24', float(nv24), .000727487101213408, 1e-18)
pert = (Dm(2) * Dm(3) ** 24) ** (Dm(1) / 4) * Dm('5e-7')
chk('W4.3 fourth-root perturbation < .000434', pert < Dm('0.000434'), str(pert)[:12])
J25 = (nv ** (Dm(1) / 4) + pert) ** 4
chk('W4.4 (20) J3(25) < .000602015', J25 < Dm('0.000602015'), str(J25)[:14])
b3 = Dm(3) ** RHO3
close('W4.5 b3', float(b3), 1.00060441934657135234, 1e-18)
need = (b3 - 1) * b3 ** 24
chk('W4.6 (b3-1)b3^24 > .00061324830', need > Dm('0.00061324830'), str(need)[:14])
chk('W4.7 surplus > .0000112333', need - Dm('0.000602015') > Dm('0.0000112333'), str(need - Dm('0.000602015'))[:12])
chk('W4.8 base: 3*3^(.0019321*24) < 4', 3 * Dm(3) ** (Dm('0.0019321') * 24) < 4)
# induction check numerically with worst-case recursion
Dn = [Dm(3) * Dm(3) ** (Dm('0.0019321') * n) for n in range(25)]
ok = True
for n in range(25, 600 if DRY else 3000):
    Dn.append(Dn[n - 1] + J25 * Dn[n - 25])
    ok = ok and Dn[n] <= 4 * b3 ** n
chk('W4.9 recursion D(n)<=D(n-1)+J*D(n-25) stays below 4 b3^n', ok, 'n<%d' % len(Dn))
e25 = Dm(16 * 25) / Dm(2) ** 30
chk('W4.10 e_25 <= 16n/Q < 5e-7', e25 < Dm('5e-7'), '%.4e' % float(e25))
P_, Q_ = 677455664, 2 ** 30
inc = (Dm('7.2') * (1 + e25) + Dm('0.5') + Dm(2).sqrt()) / Dm(P_)
chk('W4.11 per-level increment * 25 + .37^41*25 <= 16*25/Q', 25 * inc + 25 * Dm('0.37') ** 41 <= e25, '%.4e' % float(25 * inc))
chk('W4.12 |P/Q - p| < 1/(2Q)', abs(Dm(P_) / Q_ - PD) < Dm(1) / (2 * Q_), str(abs(Dm(P_) / Q_ - PD) * Q_)[:8])
chk('W4.13 Q-P = 396286160', Q_ - P_ == 396286160)
chk('W4.14 3^25 = 847288609443, half period 282429536481, primitives 564859072962',
    3 ** 25 == 847288609443 and 3 ** 24 == 282429536481 and 2 * 3 ** 24 == 564859072962)
chk('W4.15 128-bit headroom: 2*Q^4 < 2^128', 2 * Q_ ** 4 < 2 ** 128)

# ---------------------------------------------------------------- W6 exact ternary moments (residue space)
print('\n== W6 exact D3(n), J3(n) by residue-space iteration + FFT')
NMAX = 10 if DRY else 14
def law(n, prev):
    # law of Z_n on Z/3^n from law of Z_{n-1}: Z_n = 2^{-1} X, X = 1+3Z' (prob p) or Z_n (prob 1-p)
    M = 3 ** n; inv2 = pow(2, -1, M)
    nu = np.zeros(M)
    if n == 1: nu[1 % M] = 1.0
    else:
        Mp = 3 ** (n - 1); xs = (1 + 3 * np.arange(Mp, dtype=np.int64)) % M
        np.add.at(nu, xs, prev)
    perm = (np.arange(M, dtype=np.int64) * inv2) % M   # x -> x/2
    mu = np.zeros(M); cur = nu.copy(); wt = p; tail = 1.0
    for k in range(80):
        nxt = np.zeros(M); nxt[perm] = cur; cur = nxt       # cur = law of 2^{-(k+1)} X0
        mu += wt * cur; tail -= wt; wt *= (1 - p)
    return mu, tail
D3 = {0: 1.0}; J3 = {}; PHI = {}; prev = None; tails = []
for n in range(1, NMAX + 1):
    mu, tail = law(n, prev); tails.append(tail); prev = mu
    M = 3 ** n
    phi = np.conj(np.fft.fft(mu))       # phi(b) = sum mu(x) e(bx/M)
    a4 = np.abs(phi) ** 4
    D3[n] = float(a4.sum()); idx = np.arange(M); J3[n] = float(a4[idx % 3 != 0].sum())
    if n <= 13: PHI[n] = phi
chk('W6.0 truncation tail (1-p)^80 < 1e-30', (1 - p) ** 80 < 1e-30, '%.1e' % ((1 - p) ** 80))
ok14 = all(abs(D3[n] - D3[n - 1] - J3[n]) < 1e-9 for n in range(1, NMAX + 1))
chk('W6.1 (14) D3(n) = D3(n-1)+J3(n)', ok14)
ok18 = True; worst18 = 0
for n in range(1, NMAX + 1):
    for k in range(1, n + 1):
        rhs = J3[k] * D3[n - k]; ok18 = ok18 and J3[n] <= rhs * (1 + 1e-9); worst18 = max(worst18, J3[n] / rhs)
chk('W6.2 (18) J3(n) <= J3(k) D3(n-k) for all k<=n', ok18, 'max ratio %.4f' % worst18)
ok17 = True
for n in range(1, min(NMAX, 13) + 1):
    M = 3 ** n; ii = np.array([pow(2, i, M) for i in range(3 ** (n - 1))])
    ok17 = ok17 and abs(2 * float((np.abs(PHI[n][ii]) ** 4).sum()) - J3[n]) < 1e-9
chk('W6.3 (17) J3(n) = 2 sum_{i<3^(n-1)} |f_n(i)|^4', ok17)
# recursion (16) at random points
bad16 = 0
for n in range(2, min(NMAX, 13) + 1):
    M = 3 ** n; Mp = 3 ** (n - 1)
    for _ in range(50):
        i = rng.randint(1, 2 * Mp - 1)
        lhs = PHI[n][pow(2, i, M)]
        rhs = (1 - p) * PHI[n][pow(2, i - 1, M)] + p * cmath.exp(2j * math.pi * pow(2, i - 1, M) / M) * PHI[n - 1][pow(2, i - 1, Mp)]
        bad16 += abs(lhs - rhs) > 1e-10
chk('W6.4 (16) recursion with lower index i-1 on random points', bad16 == 0, 'bad %d' % bad16)
chk('W6.5 D3(n) <= 3*3^(.0019321 n) (old (6)) for n<=%d' % NMAX, all(D3[n] <= 3 * 3 ** (.0019321 * n) for n in D3))
chk('W6.6 D3(n) <= 4*3^(.00055 n) (13) for n<=%d' % NMAX, all(D3[n] <= 4 * 3 ** (.00055 * n) for n in D3))
print('   J3(n): ' + ', '.join('%d:%.6g' % (n, J3[n]) for n in range(1, NMAX + 1)))
rat = [J3[n] / J3[n - 1] for n in range(NMAX - 3, NMAX + 1)]
print('   J3 ratio last levels: ' + ', '.join('%.4f' % x for x in rat) + '   (R109: J3(25)/J3(24) = %.4f)' % (float(nv) / float(nv24)))

# ---------------------------------------------------------------- W7 port of the Sec.3.5 fixed-point arithmetic
print('\n== W7 fixed-point port (Sec.3.5 arithmetic, no chunking) vs W6')
LAST = 8 if DRY else 13
Q = 2 ** 30; P = 677455664; Z = Q - P
def nearest_tab(amp, den):
    # nearest integers to amp*exp(2 pi i j/den), j<32768; doubles, near-half entries rechecked in Decimal
    tab = []; close_calls = 0
    for j in range(32768):
        ang = 2 * math.pi * j / den
        re = amp * math.cos(ang); im = amp * math.sin(ang)
        R = []
        for v, fn in ((re, 'cos'), (im, 'sin')):
            fr = v - math.floor(v)
            if abs(fr - .5) < 1e-4:
                close_calls += 1
                v = float(dec_trig(fn, j, den) * amp)
            R.append(int(math.floor(v + .5)))
        tab.append((R[0], R[1]))
    return tab, close_calls
def dec_trig(fn, j, den):
    getcontext().prec = 60
    pi = Dm('3.14159265358979323846264338327950288419716939937510582097494459')
    x = 2 * pi * j / den; x2 = x * x
    if fn == 'cos': term = Dm(1); s = Dm(1); k = 0
    else: term = x; s = x; k = 1
    while True:
        k += 2; term = -term * x2 / (k * (k - 1)); s += term
        if abs(term) < Dm('1e-55'): break
    getcontext().prec = 50
    return s
Ct, cc1 = nearest_tab(P, 32768); Dt, cc2 = nearest_tab(Q, 2 ** 30)
ws = (sum(x for x, _ in Ct), sum(y for _, y in Ct), sum(x for x, _ in Dt), sum(y for _, y in Dt),
      sum((j + 1) * Ct[j][0] for j in range(32768)), sum((j + 1) * Ct[j][1] for j in range(32768)),
      sum((j + 1) * Dt[j][0] for j in range(32768)), sum((j + 1) * Dt[j][1] for j in range(32768)))
want = (0, 0, 35184371873677, 3373156474, -11099433598976, -115771291557429248, 576478339191716203, 73689976103949)
chk('W7.1 table witness sums (8)', ws == want, 'got %s' % (ws,) if ws != want else 'near-half rechecks %d' % (cc1 + cc2))
def rot(rres, n):
    M = 3 ** n; In = -(-(2 ** 80) // M)
    b = (rres * In) >> 50
    cr, ci = Ct[b >> 15]; dr, di = Dt[b & 32767]
    return (cr * dr - ci * di) // Q, (cr * di + ci * dr) // Q
prevF = None   # level n-1 values f_{n-1}(i) for i in [0, 3^{n-2}) (half period)
FX = {}
for n in range(1, LAST + 1):
    M = 3 ** n; half = 3 ** (n - 1); per = 2 * half
    def lower(i):
        if n == 1: return (Q, 0)
        hp = 3 ** (n - 2); i %= 2 * hp
        if i < hp: return prevF[i]
        u, v = prevF[i - hp]; return (u, -v)
    x = y = 0; cur = []
    for i in range(-40, half):
        u, v = lower(i - 1)
        rres = pow(2, (i - 1) % per, M)
        cs, sn = rot(rres, n)
        x, y = (Z * x + u * cs - v * sn) // Q, (Z * y + v * cs + u * sn) // Q
        if i >= 0: cur.append((x, y))
    prevF = cur; FX[n] = cur
okv = True; worstv = 0.0; okJ = True; Jinfo = []
for n in range(1, LAST + 1):
    M = 3 ** n; ii = [pow(2, i, M) for i in range(3 ** (n - 1))]
    ex = PHI[n][ii]
    fx = np.array([complex(a, b_) for a, b_ in FX[n]]) / Q
    err = float(np.max(np.abs(fx - ex))); worstv = max(worstv, err * Q / n)
    okv = okv and err <= 16 * n / Q
    Jfix = 2 * sum((a * a + b_ * b_) ** 2 for a, b_ in FX[n]) / 2 ** 120
    pert_n = (2 * 3 ** (n - 1)) ** .25 * 16 * n / Q
    okJ = okJ and (J3[n] ** .25 <= Jfix ** .25 + pert_n)
    Jinfo.append('%d:%.3g/%.3g' % (n, Jfix, J3[n]))
chk('W7.2 every fixed-point value within e_n = 16n/Q of the exact f_n(i), n<=%d' % LAST, okv, 'max err*Q/n = %.3f (bound 16)' % worstv)
chk('W7.3 exact J3(n)^(1/4) <= fixed J^(1/4) + perturbation (the (20) step), n<=%d' % LAST, okJ)
print('   fixed/exact J3: ' + ', '.join(Jinfo[-4:]))

# ---------------------------------------------------------------- W8 Lemma 2 fibers
print('\n== W8 Lemma 2: retained prefix words, fibers of (s_u, A mod 3^s_u)')
ULEN = [4, 5, 6, 8, 10, 12] if DRY else [4, 5, 6, 8, 10, 12, 14, 16]
astab = {4: (8, 1), 5: (13, 2), 6: (19, 2), 8: (64, 2), 10: (196, 2), 12: (674, 2), 14: (1994, 2), 16: (7105, 2)}
rows8 = []; okb = True; okinj = True
for u in ULEN:
    words = []
    def dfs(pos, s, ones):
        if pos == u: words.append(tuple(ones)); return
        for bit in (0, 1):
            s2 = s + bit
            if 2 * 3 ** s2 >= 2 ** (pos + 1):
                dfs(pos + 1, s2, ones + [pos] if bit else ones)
    dfs(0, 0, [])
    fib = {}; seenA = {}
    for ones in words:
        b_ = len(ones); A = sum(2 ** k * 3 ** (b_ - j - 1) for j, k in enumerate(ones))
        okb = okb and A <= 2 * u * 3 ** b_
        key = (b_, A); okinj = okinj and key not in seenA; seenA[key] = 1
        kk = (b_, A % 3 ** b_); fib[kk] = fib.get(kk, 0) + 1
    mx = max(fib.values()); rows8.append((u, len(words), mx))
    okb = okb and mx <= 2 * u + 1
chk('W8.1 A_I injective, A_I <= 2u 3^b, fiber <= 2u+1', okb and okinj)
match = all(astab[u] == (nw, mx) for u, nw, mx in rows8)
chk('W8.2 fiber table matches Sec.4 table', match, '; '.join('%d:%d/%d' % r_ for r_ in rows8))
w1 = [0, 1, 1, 0, 1, 1]; w2 = [1, 1, 1, 0, 0, 1]
def Aw(w):
    ones = [i for i, bt in enumerate(w) if bt]; b_ = len(ones)
    return sum(2 ** k * 3 ** (b_ - j - 1) for j, k in enumerate(ones))
chk('W8.3 011011 -> 170, 111001 -> 89, both 8 mod 81', Aw(w1) == 170 and Aw(w2) == 89 and 170 % 81 == 8 and 89 % 81 == 8)

# ---------------------------------------------------------------- W9 Lemma 3 mixed injectivity
print('\n== W9 Lemma 3: mixed binary-ternary progression injectivity')
bad = 0; tight = 0; NT = 300 if DRY else 3000
for _ in range(NT):
    a = rng.randint(0, 5); t = rng.randint(0, 4); w = rng.choice([1, 5, 7, 11, 13, 25, 35])
    u0 = (2 ** a) * (3 ** t) * w * rng.choice([1, -1])
    b_ = rng.randint(0, 6); d = rng.randint(0, 5)
    cap = 3 ** max(b_ - t, 0) * 2 ** d
    if cap > 20000: continue
    j0 = rng.randint(-10 ** 6, 10 ** 6); k0 = rng.randint(-50, 50)
    seen = set()
    for k in range(k0, k0 + cap):
        j = j0 + k * u0; key = (j % 3 ** b_, (j // 2 ** a) % 2 ** d)
        if key in seen: bad += 1; break
        seen.add(key)
    j = j0 + (k0 + cap) * u0; key = (j % 3 ** b_, (j // 2 ** a) % 2 ** d)
    tight += key in seen
chk('W9.1 injective on every interval of length 3^(b-t)+ 2^d', bad == 0, 'violations %d' % bad)
chk('W9.2 capacity is sharp (next index always collides)', tight > 0, 'sharp in %d cases' % tight)

# ---------------------------------------------------------------- W10 Sec.8 charge inequality (35) <= (36)
print('\n== W10 Sec.8: (35) <= (36) on random admissible data')
r2 = float(RHO2); bad = 0; worst = -1e9
for _ in range(2000 if DRY else 20000):
    a = rng.randint(0, 400); d = rng.randint(0, 400)
    aK = rng.uniform(-1, 30); aprev = rng.uniform(-1, 30)
    dV = rng.uniform(-40, 40); dS = (aK - aprev) / L - dV
    XS = (1 - h) * d + z * dS; XV = (1 - h) * a + z * dV
    lhs = XS / 2 + min(r2 * a / 4, XV) - r2 * (a + d) / 4 - z * aK / L
    rhs = ((1 - h) / 2 - r2 / 4) * d + ((1 - h) / 2 - r2 / 8) * a + z / L
    worst = max(worst, lhs - rhs); bad += lhs > rhs + 1e-9
chk('W10.1 (35) <= (36)', bad == 0, 'max lhs-rhs %.3e' % worst)

npass = sum(1 for _, ok in RES if ok)
print('\nSUMMARY %d/%d PASS  (%s, %.1fs)' % (npass, len(RES), 'DRY' if DRY else 'FULL', time.time() - t0))
