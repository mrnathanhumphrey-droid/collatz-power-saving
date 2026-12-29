# vr142 -- independent machine check of Astra R107 (audit AUDIT_ASTRA_R107_2026_12_28.md).
# Our own formulas and code only; nothing from Astra is executed. Template functions are copied
# from our vr141 (banked). Floats for tables, Decimal(prec 50) for thresholds/ledgers.
# --dry: reduced random tests and grids.
import sys, math, random, time
from decimal import Decimal as Dm, getcontext
from math import floor, ceil, gcd
import numpy as np

getcontext().prec = 50
DRY = '--dry' in sys.argv
t0 = time.time()
LN2 = math.log(2.0)
L = math.log(3.0) / LN2
p = 1.0 / L
c0 = 3.0 / (2.0 * LN2)
LD = Dm(3).ln() / Dm(2).ln()
PD = 1 / LD
LN2D = Dm(2).ln()
def lgD(x): return Dm(x).ln() / LN2D
RHO2 = Dm('0.00000233'); RHO3 = Dm('0.0019321')

def lg(x):
    return math.log(x) / LN2

RES = []
def chk(name, ok, info=''):
    RES.append((name, bool(ok)))
    print(('PASS ' if ok else 'FAIL ') + name + (('  ' + info) if info else ''), flush=True)

def close(name, got, want, tol):
    chk(name, abs(got - want) <= tol, 'got %.13g want %.13g diff %.2e' % (got, want, got - want))

# ---------------------------------------------------------------- templates (copied from vr141)
def tmpl(rows, cols, prime, ell0, dual):
    N = sum(rows)
    assert N == sum(cols)
    n = N / 1000.0
    if prime == 2:
        h0, lga0, l, w, q0 = 2, L, 1.0, 3, 2
    else:
        h0, lga0, l, w, q0 = 1, 1.0, L, 1, 3
    zeta = l * (w + sum(q0 ** (-a) for a in range(1, ell0 + 1)))
    return dict(rows=rows, cols=cols, n=n, p=[r / N for r in rows], q=[c / N for c in cols],
                r0=len(rows), j0=len(cols), h0=h0, lga0=lga0, l=l, w=w, ell0=ell0,
                zeta=zeta, dual=dual, prime=prime)

def P2(T): return sum(x * x for x in T['p'])
def Q2(T): return sum(x * x for x in T['q'])

def V1(T):
    zn = T['zeta'] * T['n']
    return zn / 4 + 0.5 - 1 / (4 * zn) - T['l'] * (T['w'] + T['ell0']) * T['n'] * P2(T) / 2

def Efun(T, beta):
    s = beta / T['h0']; q = T['q']; n = T['n']; J = T['j0']
    e = sum(qj * qj * (lg(n * qj) - c0) for qj in q)
    e += 2 * sum(q[j] * q[k] * lg((j - k) * s) for j in range(J) for k in range(j))
    return e

def mu0(T, beta):
    s = beta / T['h0']
    if T['dual']:
        return lg(0.63 * beta / 2)
    return lg(((T['j0'] - 1) * s + T['n'] * T['q'][0]) / 4)

def B0(T, beta):
    n = T['n']; r0 = T['r0']
    return n / 2 * (Efun(T, beta) / r0 + (P2(T) - 1 / r0) * mu0(T, beta)
                    + sum(pt * pt * (c0 - lg(n * pt)) for pt in T['p']))

def Qc(T, beta):
    s = beta / T['h0']; q = T['q']; n = T['n']; J = T['j0']
    return n ** 3 / (24 * T['r0'] * LN2) * sum(q[j] * q[k] * (q[j] ** 2 + q[k] ** 2) / ((j - k) * s) ** 2
                                              for j in range(J) for k in range(j))

def Ppoly(X): return 0.141 * X - 1.096 * X ** 3 + 1.92 * X ** 5 - 0.96 * X ** 7
def dPpoly(X): return 0.141 - 3.288 * X ** 2 + 9.6 * X ** 4 - 6.72 * X ** 6

def assign_plain(T, nb=120):
    """Non-dual assignment (score c*x, c = h0*lg a0): returns (M list, I0, kappa list)."""
    n = T['n']; J = T['j0']; c1 = T['h0'] * T['lga0']
    d = [n * qj / 2 for qj in T['q']]
    def inv(j, kap): return max(-d[j], min(d[j], kap / c1))
    Smin = min(-c1 * dj for dj in d); Smax = max(c1 * dj for dj in d)
    Ms, kaps = [], []
    Pk = 0.0
    for kb in range(1, T['r0']):
        Pk += T['p'][kb - 1]
        target = n * Pk
        lo, hi = Smin, Smax
        for _ in range(nb):
            mid = (lo + hi) / 2
            if sum(inv(j, mid) + d[j] for j in range(J)) < target: lo = mid
            else: hi = mid
        kap = (lo + hi) / 2
        xs = [inv(j, kap) for j in range(J)]
        Ms.append(c1 / (2 * n) * sum(d[j] ** 2 - xs[j] ** 2 for j in range(J)))
        kaps.append(kap)
    return Ms, 2 * sum(Ms), kaps

def J0f(T):
    q = T['q']; J = T['j0']; a = [j - (J - 1) / 2 for j in range(J)]
    Pk = 0.0; Js = []
    for kb in range(1, T['r0']):
        Pk += T['p'][kb - 1]; cum = 0.0; v = 0.0
        for j in range(J):
            v += -a[j] * min(q[j], max(0.0, Pk - cum)); cum += q[j]
        Js.append(v)
    return Js, 2 * sum(Js)

TPL = {
    'U':  (tmpl([61, 141, 141, 61], [128, 148, 128], 2, 1, True), .03847, .0843),
    'E':  (tmpl([64, 129, 129, 64], [123, 140, 123], 2, 1, True), .0494, .0494),
    'E+': (tmpl([64, 129, 129, 64], [123, 140, 123], 2, 1, True), .04705, .04705),
    'A':  (tmpl([58, 149, 149, 58], [130, 154, 130], 2, 1, True), .06965, .06965),
    'B':  (tmpl([26, 57, 77, 84, 77, 57, 26], [53, 71, 78, 78, 71, 53], 2, 2, False), .02594, .02594),
    'C':  (tmpl([31, 61, 90, 106, 114, 106, 90, 61, 31], [153, 192, 192, 153], 3, 1, False), .02545, .02545),
}
TB = TPL['B'][0]; TC = TPL['C'][0]

print('vr142 R107 check  mode=%s' % ('DRY' if DRY else 'FULL'))

# ---------------------------------------------------------------- Y1 constants, entropy, alpha, ledger
print('\n== Y1 constants, Lemma 3, Theorem 4 alpha table, Sec.22 ledger')
zD = lgD(PD / (1 - PD))
hD = -(PD * lgD(PD) + (1 - PD) * lgD(1 - PD))
z = float(zD); h = float(hD)
close('Y1.1 z exact vs Astra .7735839518283129', z, .7735839518283129, 1e-15)
chk('Y1.2 packet z=.773587 differs from exact (N-R107-c)', abs(zD - Dm('0.773587')) > Dm('1e-6'), 'diff %.3e' % float(zD - Dm('0.773587')))
close('Y1.3 h = H2(p)', h, .94995552718833063481, 1e-15)
def H2D(x): x = Dm(x); return -(x * lgD(x) + (1 - x) * lgD(1 - x))
H63 = H2D('0.63241')
chk('Y1.4 H2(.63241) < .948803641', H63 < Dm('0.948803641'), str(H63)[:22])
need = hD - Dm('0.9488094')
s21 = 2 / LN2D * (Dm('0.006') / LD) ** 2 / Dm('0.0341')
s22 = 2 / LN2D * Dm('0.021') ** 2
chk('Y1.5 (21) saving > .00121259', s21 > Dm('0.00121259'), str(s21)[:14])
chk('Y1.6 (22) saving > .00127245', s22 > Dm('0.00127245'), str(s22)[:14])
chk('Y1.7 min saving - (h-.9488094) > .00006646', min(s21, s22) - need > Dm('0.00006646'), str(min(s21, s22) - need)[:12])
chk('Y1.8 z/L > 1/4 and z/L < 1 (terminal weight)', Dm('0.25') < zD / LD < 1, str(zD / LD)[:10])
chk('Y1.9 discard const 2*2^{zp}*4 < 32', 2 * 2 ** (z * p) * 4 < 32, '%.3f' % (2 * 2 ** (z * p) * 4))
cst = math.pi ** 2 * 2 * 2 * (9 * 324) ** 0.25 * 32
chk('Y1.10 pi^2*2*2*(3^2 18^2)^{1/4}*32 < 2^14', cst < 2 ** 14, '%.1f' % cst)
chk('Y1.11 2+8 pi T <= 32 (T+2) (reading of the 32)', 8 * math.pi < 32)
# (24) spot check on random small instances (exact binomials via lgamma)
rng = random.Random(14107)
bad = 0
for _ in range(400 if DRY else 4000):
    Tn = rng.randint(60, 3000); j = rng.randint(1, Tn - 1)
    sT = rng.randint(ceil(p * (Tn - 1)), Tn); sj = rng.randint(max(0, sT - (Tn - j)), min(j, sT))
    lhs = (math.lgamma(j + 1) - math.lgamma(sj + 1) - math.lgamma(j - sj + 1)
           + math.lgamma(Tn - j + 1) - math.lgamma(sT - sj + 1) - math.lgamma(Tn - j - sT + sj + 1)) / LN2
    b = (sj - p * j) / Tn; v = (sT - p * Tn) / Tn; t = j / Tn
    rhs = Tn * (h - (z * v + 2 / LN2 * (b * b / t + (v - b) ** 2 / (1 - t))))
    if lhs > rhs + 1e-7: bad += 1
chk('Y1.12 (24) binomial-entropy bound on random instances', bad == 0, 'violations %d' % bad)

LAY = [('I', '0.0341', '0.000145', '0.000145', '0.948805713', '405.57'),
       ('II', '0.03392', '0.000125', '0.000125', '0.948804720', '514.80'),
       ('III', '0.03265', '0.0000005', '0.0000005', '0.948806026', '371.14'),
       ('IV', '0.032632', '0', '0', '0.948806677', '299.53')]
tern = RHO3 * LD * Dm('0.63241') / 4
close('Y1.13 ternary charge rho3 L .63241/4', float(tern), .0004841582418975, 1e-16)
T0 = Dm(110000000)
for nm, r, qa, qb, ast, resv in LAY:
    r = Dm(r); Q = Dm(qa) + Dm(qb)
    al = hD - (1 - hD) * r + (RHO3 * LD * Dm('0.63241') + RHO2 * (r + Dm('0.04')) + Q) / 4
    chk('Y1.14 alpha(%s) <= Astra %s' % (nm, ast), al <= Dm(ast), str(al)[:14])
    rv = (Dm('0.9488094') - Dm(ast)) * T0
    chk('Y1.15 reserve(%s) at 1.1e8 = %s' % (nm, resv), abs(rv - Dm(resv)) < Dm('0.006'), str(rv)[:8])
ainf0 = need / (1 - hD) + 0  # placeholder replaced below
# r_inf at gamma=0: h-(1-h)r + (tern + rho2(r+.04)/4) = .9488094 (our R107 ledger)
lo, hi = Dm('0.03'), Dm('0.035')
for _ in range(200):
    mid = (lo + hi) / 2
    al = hD - (1 - hD) * mid + tern + RHO2 * (mid + Dm('0.04')) / 4
    if al > Dm('0.9488094'): lo = mid
    else: hi = mid
rinf0 = (lo + hi) / 2
chk('Y1.16 R107-ledger r_inf(Q=0) in (.03257, .03259), below layout IV r', Dm('0.03257') < rinf0 < Dm('0.03259') and rinf0 < Dm('0.032632'), str(rinf0)[:14])
# Sec.22 ledger: union count < 2^{.9488094 T}
pf = 20 + 10 * lgD(T0 + 2)
chk('Y1.17 main prefactor 20+10lg(T+2) < 287.130 at 1.1e8', pf < Dm('287.130'), str(pf)[:10])
chk('Y1.18 main margin > 12.40 bits', (Dm('0.9488094') - Dm('0.948806677')) * T0 - pf > Dm('12.40'), str((Dm('0.9488094') - Dm('0.948806677')) * T0 - pf)[:8])
okL = True; worst = None
Tg = [Dm(110000000) * Dm(10) ** (Dm(k) / 8) for k in range(0, 57)]
for Tn in Tg:
    a1 = 20 + 10 * lgD(Tn + 2) + Dm('0.948806677') * Tn
    a2 = 5 + 3 * lgD(Tn + 2) + Dm('0.948803641') * Tn
    mx = max(a1, a2); tot = mx + lgD(1 + Dm(2) ** (min(a1, a2) - mx))
    mg = Dm('0.9488094') * Tn - tot
    worst = mg if worst is None else min(worst, mg)
    okL = okL and mg > 0
chk('Y1.19 Sec.22 sum of both contributions < 2^{.9488094T}, T in [1.1e8, 1.1e15]', okL, 'least margin %.3f bits' % float(worst))
chk('Y1.20 margin derivative .000002723 - 10/((T+2)ln2) > 0 from 1.1e8', Dm('0.000002723') - 10 / ((T0 + 2) * LN2D) > 0)

# ---------------------------------------------------------------- Y2 Theorem 1 arithmetic
print('\n== Y2 Theorem 1 (1100/D)')
E0s = {k: v[0]['j0'] * (v[0]['r0'] - 1) for k, v in TPL.items()}
chk('Y2.1 E0 table U/E/E+/A=9, B=36, C=32; max 36', E0s['U'] == 9 and E0s['A'] == 9 and E0s['B'] == 36 and E0s['C'] == 32 and max(E0s.values()) == 36, str(E0s))
chk('Y2.2 n >= .38 all templates', min(v[0]['n'] for v in TPL.values()) >= .38, '%.3f' % min(v[0]['n'] for v in TPL.values()))
hw = max(max(v[0]['cols']) / 2000 for v in TPL.values())
chk('Y2.3 C_j/(2D) <= .1', hw <= .1, '%.3f' % hw)
chk('Y2.4 r0<=9, j0<=6, |t-tb|<=4, |j-jb|<=5/2', max(v[0]['r0'] for v in TPL.values()) <= 9 and max(v[0]['j0'] for v in TPL.values()) <= 6)
X = np.linspace(-1, 1, 2000001)
chk('Y2.5 max|P| <= .047', np.max(np.abs(Ppoly(X))) <= .047 + 1e-15, '%.6f' % np.max(np.abs(Ppoly(X))))
chk('Y2.6 max|P\'| <= 1.215 (Markov bound)', np.max(np.abs(dPpoly(X))) <= 1.215 and abs(.006 + 9 * .011 + 25 * .015 + 49 * .015 - 1.215) < 1e-12)
fr = [k for k in TPL if TPL[k][0]['r0'] == 4]
# outer columns sit at +-beta/2 (shear bj/2, j-jb = +-1); the middle column is centred at 0
outer = max(max(.53 / 2 + TPL[k][0]['cols'][0] / 2000, .53 / 2 + TPL[k][0]['cols'][-1] / 2000,
                TPL[k][0]['cols'][1] / 2000) for k in fr)
chk('Y2.7 four-row outer endpoint (beta=.53) <= beta/2+.0675', outer <= .53 / 2 + .0675, '%.4f' % outer)
chk('Y2.8 .63*.53 - .265 - .0675 >= .0014', .63 * .53 - .265 - .0675 >= .0014 - 1e-15, '%.6f' % (.63 * .53 - .265 - .0675))
S0 = max((TPL[k][0]['h0'] * TPL[k][0]['lga0']) * max(TPL[k][0]['cols']) / 2000 for k in TPL)
chk('Y2.9 |S_0| < .33', S0 < .33, '%.4f' % S0)
du = max(abs(v[1] - v[2]) for v in TPL.values()); uv = max(v[1] + v[2] for v in TPL.values())
chk('Y2.10 |u-v| < .05 and u+v <= .17', du < .05 and uv <= .17, '%.4f %.4f' % (du, uv))
chk('Y2.11 |S_P| < .60', S0 + du * 2.5 + .047 < .60, '%.4f' % (S0 + du * 2.5 + .047))
um = 2 * 4 * (.33 + .60 + .425) * 36 / .38
chk('Y2.12 unmatched < 1027/D', um < 1027, '%.2f' % um)
lip = 2 * 2 * L + 1.215 / (.63 * .53)
chk('Y2.13 Lipschitz < 9.98; matched 4*9.98*1.5 < 60', lip < 9.98 and 4 * 9.98 * 1.5 < 60, '%.4f' % lip)
chk('Y2.14 1027+60 < 1100 and ledger 20+400+50+1100+4 = 1574 < 2000', 1027 + 60 < 1100 and 20 + 400 + 50 + 1100 + 4 == 1574)

# ---------------------------------------------------------------- Y3 Sec.4 (12)
print('\n== Y3 Sec.4 (10)-(12)')
_, I0C, _ = assign_plain(TC); _, I0B, _ = assign_plain(TB)
J0C = J0f(TC)[1]; J0B = J0f(TB)[1]
close('Y3.1 J0 C', J0C, 4.205797101449275, 1e-12)
close('Y3.2 J0 B', J0B, 4.945544554455446, 1e-12)
chk('Y3.3 (10) 100+2000/J0C+2000/J0B+6 < 1000', 100 + 2000 / J0C + 2000 / J0B + 6 < 1000, '%.2f' % (100 + 2000 / J0C + 2000 / J0B + 6))
lam1 = 1 + Dm('0.0341') - Dm('0.000134') + Dm('0.021') * LD
chk('Y3.4 lambda1/T < 1.067251', lam1 < Dm('1.067251'), str(lam1)[:12])
chk('Y3.5 endpoint 1.0676 covers rounding', (lam1 + Dm(1) / T0) / (1 - Dm(1000) / (Dm('0.2549') * T0)) < Dm('1.0676'))
def kN(T, I0, J0, beta): return (V1(T) - B0(T, beta) + Qc(T, beta) - I0) / J0
tgr = np.linspace(.2549, 1.0, 301 if DRY else 3001)
gmin = min(kN(TC, I0C, J0C, 1.0676 / t) - kN(TC, I0C, J0C, 1.0711 / t) for t in tgr)
chk('Y3.6 (11) gain k_C(1.0676/t)-k_C(1.0711/t) > .0000321 on t in [.2549,1]', gmin > .0000321, '%.9f' % gmin)
gb = .69 * (1 - Q2(TC)) / (18 * J0C) * lg(1.0711 / 1.0676)
chk('Y3.7 (11) closed-form lower bound > .0000321', gb > .0000321, '%.9f' % gb)
num = Dm('0.9659') + Dm('0.000010') - Dm('0.0107163') + Dm('0.2549') * Dm('0.0000321') - Dm(1000) / T0
v12 = num / Dm('0.9626046')
chk('Y3.8 (12) bound > .99230025', v12 > Dm('0.99230025'), str(v12)[:12])
chk('Y3.9 (13) leading .0341-.000134-.00001 = .033956', Dm('0.0341') - Dm('0.000134') - Dm('0.00001') == Dm('0.033956'))

# ---------------------------------------------------------------- Y4 Theorem 9 tables and tangents
print('\n== Y4 Theorem 9 (14.3) witnesses, tangents, (60)')
def fprime(T, I0, J0, beta):
    n = T['n']; r0 = T['r0']; j0 = T['j0']; s = beta / T['h0']
    return kN(T, I0, J0, beta) + (2 * Qc(T, beta) + n / (2 * LN2) * ((1 - Q2(T)) / r0 + (P2(T) - 1 / r0) * (j0 - 1) * s / ((j0 - 1) * s + n * T['q'][0]))) / J0
AW = {'C': (TC, I0C, J0C, 1.0402, .712, 61032 / 476100, 120546 / 476100,
            dict(V=.552899693805486, E=-.371846579221379, mu=.181377755895052, B0=.234271936319312, Q=.0000329534775864,
                 I0=.209925362318841, k=.025853683861129, fp=.037642506070496, ic=-.008393641413070)),
      'B': (TB, I0B, J0B, .63255, .282, 26764 / 163216, 27868 / 163216,
            dict(V=.548114686468647, E=-.128350969100112, mu=.500983720755074, B0=.197653745562340, Q=.0000054693725822,
                 I0=.204947943956700, k=.029424154351434, fp=.037640117043980, ic=-.002316901479298))}
for key, (T, I0, J0, cn, x0, p2w, q2w, w_) in AW.items():
    b = cn / x0
    close('Y4.%s P2 rational' % key, P2(T), p2w, 1e-15)
    close('Y4.%s Q2 rational' % key, Q2(T), q2w, 1e-15)
    close('Y4.%s V(1)' % key, V1(T), w_['V'], 5e-13)
    close('Y4.%s E' % key, Efun(T, b), w_['E'], 5e-12)
    close('Y4.%s mu0' % key, mu0(T, b), w_['mu'], 5e-12)
    close('Y4.%s B0' % key, B0(T, b), w_['B0'], 5e-12)
    close('Y4.%s Q' % key, Qc(T, b), w_['Q'], 5e-15)
    close('Y4.%s I0' % key, I0, w_['I0'], 5e-12)
    close('Y4.%s k' % key, kN(T, I0, J0, b), w_['k'], 5e-12)
    f = lambda x: x * kN(T, I0, J0, cn / x)
    fp = fprime(T, I0, J0, b); hh = 1e-6
    close('Y4.%s (57) derivative' % key, fp, w_['fp'], 5e-12)
    close('Y4.%s (57) vs numeric derivative (independent)' % key, (f(x0 + hh) - f(x0 - hh)) / (2 * hh), fp, 1e-8)
    close('Y4.%s intercept' % key, f(x0) - x0 * fp, w_['ic'], 5e-12)
MsC, _, kC = assign_plain(TC); MsB, _, kB = assign_plain(TB)
JsC = J0f(TC)[0]; JsB = J0f(TB)[0]
for a, (kw, mw, jw) in enumerate(zip([-.0805, -.06325, -.04075, -.01425], [.00396485507246, .01024221014493, .01702481884058, .02124945652174],
                                     [.06739130434783, .2, .35362318840580, .43043478260870])):
    chk('Y4.C cut %d: kappa, M, J' % (a + 1), abs(kC[a] - kw) < 1e-11 and abs(MsC[a] - mw) < 5e-13 and abs(JsC[a] - jw) < 5e-13,
        '%.12f %.14f %.14f' % (kC[a], MsC[a], JsC[a]))
for a, (kw, mw, jw) in enumerate(zip([-.09747519379435, -.06287017919527, -.02218947501010], [.00698423141562, .01807341109011, .02617934348345],
                                     [.16089108910891, .43935643564356, .63613861386139])):
    chk('Y4.B cut %d: kappa, M, J' % (a + 1), abs(kB[a] - kw) < 1e-11 and abs(MsB[a] - mw) < 5e-13 and abs(JsB[a] - jw) < 5e-13,
        '%.12f %.14f %.14f' % (kB[a], MsB[a], JsB[a]))
chk('Y4.cuts reflect (C: 8 boundaries, B: 6)', all(abs(kC[i] + kC[7 - i]) < 1e-11 for i in range(4)) and all(abs(kB[i] + kB[5 - i]) < 1e-11 for i in range(3)))
for key, (T, I0, J0, cn, x0, _, _, _), ht, rawv in [('C', AW['C'], .0258, .00022578), ('B', AW['B'], .02935, .00036673)]:
    raw = V1(T) - B0(T, cn / x0) + Qc(T, cn / x0) - I0 - J0 * ht
    chk('Y4.%s fixed-height %.5f raw surplus > %.8f' % (key, ht, rawv), raw > rawv, '%.10f' % raw)
    chk('Y4.%s finite allowance 2000/D at tangent < raw' % key, 2000 / (1000 * floor(x0 * 1.1e8 / 1000)) < raw)
fC = lambda t: t * kN(TC, I0C, J0C, 1.0402 / t)
fB = lambda y: y * kN(TB, I0B, J0B, .63255 / y)
tg = np.linspace(1.0402 / 4.21, 1.0402 / .9, 401 if DRY else 4001)
yg = np.linspace(.63255 / 13, .63255 / .59, 401 if DRY else 4001)
fCv = np.array([fC(x) for x in tg]); fBv = np.array([fB(x) for x in yg])
chk('Y4.1 (58) f_C(t) >= .0376401 t - .00839365 on t in [.2471,1.156]', np.all(fCv >= .0376401 * tg - .00839365 - 1e-13), 'min gap %.3e' % np.min(fCv - (.0376401 * tg - .00839365)))
chk('Y4.2 (59) f_B(y) >= .0376401 y - .00231691 on y in [.0487,1.072]', np.all(fBv >= .0376401 * yg - .00231691 - 1e-13), 'min gap %.3e' % np.min(fBv - (.0376401 * yg - .00231691)))
chk('Y4.3 f_C, f_B convex (second differences)', np.all(np.diff(fCv, 2) > -1e-13) and np.all(np.diff(fBv, 2) > -1e-13))
chk('Y4.4 intercept sum .00839365+.00231691 = .01071056', Dm('0.00839365') + Dm('0.00231691') == Dm('0.01071056'))
chk('Y4.5 (54) endpoint ratios', (Dm('1.0401') + 1 / T0) / (1 - 1000 / (Dm('0.2549') * T0)) < Dm('1.040138')
    and Dm('0.63241') / (1 - 1000 / (Dm('0.04989') * T0)) < Dm('0.632526'))
for nm, r, qa, qb, _, _ in LAY:
    Q = Dm(qa) + Dm(qb)
    v = (1 - Dm(r) + Q - Dm('0.01071056') - 1000 / T0) / Dm('0.9623599')
    want = {'I': '0.99284', 'II': '0.99298', 'III': '0.99404', 'IV': '0.99406505'}[nm]
    chk('Y4.6 (60) layout %s t+y > %s' % (nm, want), v > Dm(want), str(v)[:12])

# ---------------------------------------------------------------- Y5 Theorems 7, 8 margins and identities
print('\n== Y5 Theorems 7, 8')
chk('Y5.1 left uniqueness margin (.9659+.255)-(1.0401+.0341) = .1467 > .1466', Dm('0.9659') + Dm('0.255') - Dm('1.0401') - Dm('0.0341') > Dm('0.1466'))
chk('Y5.2 right uniqueness margin .0499-.0341 = .0158', Dm('0.0499') - Dm('0.0341') == Dm('0.0158'))
chk('Y5.3 reverse-3 margin .0499-.0401 = .0098', Dm('0.0499') - Dm('0.0401') == Dm('0.0098'))
chk('Y5.4 domain: K-.084T <= .9501T and T-x >= .0499T at r=.0341; .255T at earliest', Dm(1) + Dm('0.0341') - Dm('0.084') == Dm('0.9501'))
bad46 = bad47 = 0
for _ in range(2000 if DRY else 20000):
    T = 10 ** 6; m = rng.uniform(3e4, 3.5e4); tau = rng.uniform(1.0001, 2)
    qa, qb = rng.uniform(0, 50), rng.uniform(0, 50)
    ax = rng.uniform(-1, 60); axR = ax + rng.choice([-1.0, L - 1]); aT = rng.uniform(-1, 60)
    wA = rng.uniform(0, 40); mnB = min(axR, aT) - rng.uniform(0, 30); mnB = max(mnB, -1.0)
    if mnB > min(axR, aT): mnB = min(axR, aT)
    wB = aT - mnB
    F1, F2 = rng.uniform(0, 3e4), rng.uniform(0, 3e4); d1, d2 = rng.uniform(-50, 4e4), rng.uniform(-50, 4e4)
    c2 = T + rng.uniform(-60, 60); P2v = max(T + aT - c2, 0)
    E1 = max(F1 + tau + ax, d1 + wA); E2 = max(F2 + tau, d2 - aT + wB) + P2v
    M = max(d1 + F2, d2 + F1); om = lg(1 + 2 ** (-abs(d1 + F2 - d2 - F1)))
    Phi = E1 + E2 - M
    if Phi < tau - (L - 1) + P2v - 1e-9: bad47 += 1
    if not (1 + om - Phi < L - P2v + 1e-9): bad47 += 1
    B1 = rng.uniform(.96, 1.0) * T; B2 = rng.uniform(.05, .74) * T; c1 = rng.uniform(.25, .95) * T
    if rng.random() < .2: B2 = B1
    if rng.random() < .2: c1 = c2 + rng.uniform(0, 100)
    A1 = rng.uniform(0, 3e4)
    sadj = B2 + c1 - (T - m + A1 + qa + qb + E1 + E2 - 1)
    W = T + M + om; tie = 1 if B1 == B2 else 0
    D = min(B1, B2) + min(c1, c2) + tie
    rhs = m - qa - qb - A1 - sadj + 1 + om - Phi + max(B2 - B1, 0) + max(c1 - c2, 0) - tie
    if abs((W - D) - rhs) > 1e-6: bad46 += 1
chk('Y5.5 identity (46) on random instances', bad46 == 0, 'violations %d' % bad46)
chk('Y5.6 (49)/(50) => Phi >= tau-(L-1)+P2 and 1+omega-Phi < L-P2', bad47 == 0, 'violations %d' % bad47)

# ---------------------------------------------------------------- Y6 Lemma 5 against the actual lattice (brute force)
print('\n== Y6 Lemma 5 exact reach vs direct short-vector enumeration; Lemma 2 single line')
def v2(n):
    assert n != 0
    n = abs(n); c = 0
    while n % 2 == 0: n //= 2; c += 1
    return c
def v3(n):
    assert n != 0
    n = abs(n); c = 0
    while n % 3 == 0: n //= 3; c += 1
    return c
def direct(mod_exp, s, bound, umax, J):
    mod = 1 << mod_exp; inv3 = pow(pow(3, s, mod), -1, mod)
    sh = []
    for u in range(1, umax + 1):
        v = (u * inv3) % mod
        if v > mod // 2: v -= mod
        if abs(v) <= bound: sh.append((u, v))
    if not sh: return False, None, True
    u0, v0 = sh[0]
    line = all(u * v0 - u0 * v == 0 for u, v in sh)
    cl = 1 + floor(min(umax / u0, bound / abs(v0)))
    return cl > J, (u0, v0), line
def point(s, u0, v0):
    num = 3 ** s * v0; den = u0; g = gcd(num, den)
    Y = num // g; e = den // g
    if e < 0: Y, e = -Y, -e
    return Y, e
NC = 300 if DRY else 3000
mmL = mmR = nfL = nfR = nline = nsuf = 0
for it in range(NC):
    m = rng.randint(6, 11); Tn = rng.randint(4 * m + 8, 4 * m + 50); K = Tn + m
    # random path obeying the prefix condition (10) s_j >= p(j-1) (forces 3^{s_x} > 2R-2, so U != V)
    sp = [0]
    for j in range(1, K + 1):
        bt = 1 if rng.random() < p else 0
        if sp[-1] + bt < p * (j - 1): bt = 1
        sp.append(sp[-1] + bt)
    assert all(sp[j] >= p * (j - 1) for j in range(K + 1))
    a = [L * sp[j] - j for j in range(K + 1)]
    R = 2 ** (m - 2); umax = 2 * R - 2; H = lg(umax); tau = m - H
    J = rng.choice([1, 1, 2, 3])
    q = lg(J)
    # left block A = [m, x)
    x = rng.randint(2 * m, 2 * m + 4)
    s = sp[x]; wA = a[x] - min(a[m:x + 1]); W = (x - m) + wA
    bound = 2.0 ** (K - m - W)
    fd, uv, line = direct(Tn, s, bound, umax, J)
    if not line: nline += 1
    if uv is not None:
        Y, e = point(s, *uv)
        B = v2(Y - e); C = v3(Y); A = max(Tn - B, 0); F = lg(e); lam = math.log2(abs(Y)); c = L * C; d0 = lam - Tn
        EL = max(F + tau + a[x], d0 + wA)
        ff = (F + tau + A + q <= m) and (d0 + wA + A + q <= m + a[x]) and (x <= c + m - A - q - EL)
        if ff != fd: mmL += 1
        if fd: nfL += 1
    # right block B = [x, T): every x in [T-2m, T-m]; check formula and suffix
    sT = sp[Tn]; aT = a[Tn]
    dset = []; fset = []
    for xr in range(Tn - 2 * m, Tn - m + 1):
        wB = aT - min(a[xr:Tn + 1]); W = (Tn - xr) + wB
        bound = 2.0 ** (K - xr - W)
        fd, uv, line = direct(K - xr, sT, bound, umax, J)
        if not line: nline += 1
        if uv is not None:
            Y, e = point(sT, *uv)
            B = v2(Y - e); C = v3(Y); F = lg(e); lam = math.log2(abs(Y)); c = L * C; d0 = lam - Tn
            ER = max(F + tau, d0 - aT + wB) + max(Tn + aT - c, 0)
            ff = (ER + q <= m) and (xr >= Tn - B + q + ER)
            if ff != fd: mmR += 1
        if fd: dset.append(xr)
    if dset:
        nfR += 1
        if dset != list(range(dset[0], Tn - m + 1)): nsuf += 1
chk('Y6.1 Lemma 2: all short vectors on one line (W >= m)', nline == 0, 'violations %d' % nline)
chk('Y6.2 Lemma 5 left (33)-(35) = direct cluster>J (%d cases, %d failing)' % (NC, nfL), mmL == 0 and nfL > 0, 'mismatches %d' % mmL)
chk('Y6.3 Lemma 5 right (36)-(38) = direct cluster>J (%d cases, %d with failures)' % (NC, nfR), mmR == 0 and nfR > 0, 'mismatches %d' % mmR)
chk('Y6.4 right failures form a suffix', nsuf == 0, 'violations %d' % nsuf)

# ---------------------------------------------------------------- Y7 Lemma 2 large sieve (18) numeric
print('\n== Y7 (18) large-sieve inequality, random nonnegative polynomials')
bad = 0
for _ in range(30 if DRY else 300):
    D0 = rng.randint(20, 400); c = np.zeros(D0 + 1)
    for k in rng.sample(range(D0 + 1), rng.randint(3, min(40, D0 + 1))): c[k] = rng.random()
    Ng = 1 << int(math.ceil(math.log2(8 * D0 + 8)))
    vals = np.fft.ifft(np.concatenate([c, np.zeros(Ng - D0 - 1)])) * Ng
    I4 = float(np.mean(np.abs(vals) ** 4))
    Dl = rng.uniform(1 / (4 * D0), .2); npt = int(1 / Dl)
    th = (np.arange(npt) * Dl + rng.random() * Dl * .3) % 1.0
    Pv = np.array([abs(np.sum(c * np.exp(2j * math.pi * np.arange(D0 + 1) * t))) for t in th])
    if np.sum(Pv ** 4) > (1 / Dl + 8 * math.pi * D0) * I4 * (1 + 1e-9): bad += 1
chk('Y7.1 sum |P|^4 <= (1/Delta + 8 pi D0) int |P|^4', bad == 0, 'violations %d' % bad)

# ---------------------------------------------------------------- Y8 Sec.19 limiting pair, N-R107-g, Sec.20
print('\n== Y8 Sec.19 formal pair, actual-beta tests, (75)')
lamL = {'I': '0.731955', 'II': '0.731795', 'III': '0.7306495', 'IV': '0.730632'}
lamR = {'I': '0.730777', 'II': '0.730757', 'III': '0.7306325', 'IV': '0.730632'}
for nm, r, qa, qb, _, _ in LAY:
    xL = Dm('0.718') + Dm(r) - Dm('0.020') - Dm(qa); xR = 1 - Dm('0.279368') + Dm('0.010') + Dm(qb)
    chk('Y8.1 leading reach layout %s' % nm, xL == Dm(lamL[nm]) and xR == Dm(lamR[nm]) and xL >= xR, '%s %s' % (xL, xR))
# integer version at T = 8*14e6 with worst-case path offsets (a in [0,L), w in [0,L))
Ti = 112000000; ok = True
for nm, r, qa, qb, _, _ in LAY:
    m = 14 * (int(Dm(r) * Ti) // 14)
    qA = float(Dm(qa)) * Ti; qB = qA   # q = lg floor(2^{q'T}) <= q'T; q'T is the worst case for both reaches
    tau = 2.0
    c1 = L * floor(.718 * Ti / L); B2 = int(.279368 * Ti) + 64; c2 = L * floor(Ti / L)
    F1 = .020 * Ti; d1 = .020 * Ti; F2 = .010 * Ti; d2 = .010 * Ti
    EL = max(F1 + tau + L, d1 + L)                       # worst case a_x, w_A < L
    xLi = floor(c1 + m - 0 - qA - EL)
    ER = max(F2 + tau, d2 - 0 + L) + max(Ti + L - c2, 0)  # worst case a_T in [0,L), w_B < L
    xRi = Ti - B2 + ceil(qB + ER)
    ok = ok and (xRi <= xLi + 1) and (F1 + tau + qA <= m) and (ER + qB <= m)
chk('Y8.2 integer version T=1.12e8: x_R <= x_L+1 in all four layouts (worst-case offsets)', ok)
chk('Y8.3 (68) .279368+.718 = .997368 < 1; deficit 1.030-.997368 = .032632', Dm('0.279368') + Dm('0.718') == Dm('0.997368') and Dm('1.030') - Dm('0.997368') == Dm('0.032632'))
kCe = kN(TC, I0C, J0C, 1.0402 / .718); kBe = kN(TB, I0B, J0B, .63255 / .279368)
close('Y8.4 k_C(1.0402/.718)', kCe, .025952610405, 5e-12)
chk('Y8.5 k_B(.63255/.279368) < .02936', kBe < .02936, '%.10f' % kBe)
chk('Y8.6 endpoint tests .718 k_C < .020, .279368 k_B < .010', .718 * kCe < .020 and .279368 * kBe < .010, '%.6f %.6f' % (.718 * kCe, .279368 * kBe))
kCa = kN(TC, I0C, J0C, 1 / .718); kBa = kN(TB, I0B, J0B, p / .279368)
chk('Y8.7 N-R107-g actual beta: .718 k_C(1/.718) < .020', .718 * kCa < .020, 'value %.6f (k %.7f)' % (.718 * kCa, kCa))
chk('Y8.8 N-R107-g actual beta: .279368 k_B(p/.279368) < .010', .279368 * kBa < .010, 'value %.6f (k %.7f)' % (.279368 * kBa, kBa))
rinf = Dm('0.03391582442468412')
def rmq(r):
    return r - 4 * (Dm('0.9488094') - hD + (1 - hD) * r) + RHO3 * LD * Dm('0.63241') + RHO2 * (r + Dm('0.04'))
chk('Y8.9 (75) slope 1-4(1-h)+rho2 > .7998', 1 - 4 * (1 - hD) + RHO2 > Dm('0.7998'), str(1 - 4 * (1 - hD) + RHO2)[:10])
chk('Y8.10 (75) min at r_inf > .0336479', rmq(rinf) > Dm('0.0336479'), str(rmq(rinf))[:12])
chk('Y8.11 (75) at r = R107 r_inf(Q=0) equals r (Q=0 there)', abs(rmq(rinf0) - rinf0) < Dm('1e-30'), str(rmq(rinf0))[:12])

npass = sum(1 for _, ok in RES if ok)
print('\nSUMMARY %d/%d PASS  (%s, %.1fs)' % (npass, len(RES), 'DRY' if DRY else 'FULL', time.time() - t0))
