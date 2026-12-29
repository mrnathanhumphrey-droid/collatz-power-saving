# vr141 -- independent machine check of Astra R106 (audit AUDIT_ASTRA_R106_2026_12_28.md).
# Our own formulas and code only; nothing from Astra is executed. Floats (double) for tables,
# Decimal(prec 50) for threshold/ledger inequalities. --dry: reduced random tests, no Q3 sweeps.
import sys, math, random, time
from decimal import Decimal as Dm, getcontext
from math import comb, floor, ceil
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
GAMMA = 0.000134

def lg(x):
    return math.log(x) / LN2

RES = []
def chk(name, ok, info=''):
    RES.append((name, bool(ok)))
    print(('PASS ' if ok else 'FAIL ') + name + (('  ' + info) if info else ''), flush=True)

def close(name, got, want, tol):
    chk(name, abs(got - want) <= tol, 'got %.13g want %.13g diff %.2e' % (got, want, got - want))

# ---------------------------------------------------------------- templates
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

CK = [(1, -0.006), (3, 0.011), (5, 0.015), (7, -0.015)]
def Omega(T):
    if not T['dual']:
        return 0.0
    tb = (T['r0'] - 1) / 2
    return LN2 / (4 * T['n']) * sum((t - tb) ** 2 for t in range(T['r0'])) * sum(k * c * c for k, c in CK)

def Ppoly(X): return 0.141 * X - 1.096 * X ** 3 + 1.92 * X ** 5 - 0.96 * X ** 7
def dPpoly(X): return 0.141 - 3.288 * X ** 2 + 9.6 * X ** 4 - 6.72 * X ** 6
def Phi(X): return 0.0705 * X ** 2 - 0.274 * X ** 4 + 0.32 * X ** 6 - 0.12 * X ** 8

def assign(T, beta, du, withP, nb=110):
    """Astra (35)-(36) by our own bisection/Newton: returns (M list, I, cuts)."""
    n = T['n']; J = T['j0']; s = beta / T['h0']; R = 0.63 * beta; c1 = T['h0'] * T['lga0']
    a = [j - (J - 1) / 2 for j in range(J)]
    d = [n * qj / 2 for qj in T['q']]
    def S(j, x):
        v = c1 * x + du * a[j]
        if withP: v -= Ppoly((x + a[j] * s) / R)
        return v
    def dS(j, x):
        v = c1
        if withP: v -= dPpoly((x + a[j] * s) / R) / R
        return v
    def Y(j, x):
        v = c1 * x * x / 2 + du * a[j] * x
        if withP: v -= R * Phi((x + a[j] * s) / R)
        return v
    def inv(j, kap):
        lo, hi = -d[j], d[j]
        if S(j, lo) >= kap: return lo
        if S(j, hi) <= kap: return hi
        if not withP:
            return (kap - du * a[j]) / c1
        x = (lo + hi) / 2
        for _ in range(200):
            fx = S(j, x) - kap
            if abs(fx) < 1e-16: return x
            if fx > 0: hi = x
            else: lo = x
            if hi - lo < 1e-17: return x
            xn = x - fx / dS(j, x)
            x = xn if lo < xn < hi else (lo + hi) / 2
        return x
    Smin = min(S(j, -d[j]) for j in range(J)); Smax = max(S(j, d[j]) for j in range(J))
    Ms, cuts = [], []
    Pk = 0.0
    for kb in range(1, T['r0']):
        Pk += T['p'][kb - 1]
        target = n * Pk
        lo, hi = Smin, Smax
        for _ in range(nb):
            mid = (lo + hi) / 2
            m = sum(inv(j, mid) + d[j] for j in range(J))
            if m < target: lo = mid
            else: hi = mid
        kap = (lo + hi) / 2
        xs = [inv(j, kap) for j in range(J)]
        Ms.append(-sum(Y(j, xs[j]) - Y(j, -d[j]) for j in range(J)) / n)
        cuts.append((kap, [xs[j] + d[j] for j in range(J)]))
    return Ms, 2 * sum(Ms), cuts

def assign_disc(T, beta, du, withP, Nc=20000):
    """Independent: discretize, sort scores, fill rows by quantile, return 2*sup int (t-tb) S."""
    n = T['n']; J = T['j0']; s = beta / T['h0']; R = 0.63 * beta; c1 = T['h0'] * T['lga0']
    xs, ms, sc = [], [], []
    for j in range(J):
        aj = j - (J - 1) / 2; dj = n * T['q'][j] / 2
        h = 2 * dj / Nc
        x = -dj + h * (np.arange(Nc) + 0.5)
        v = c1 * x + du * aj
        if withP: v = v - Ppoly((x + aj * s) / R)
        sc.append(v); ms.append(np.full(Nc, h / n))
    sc = np.concatenate(sc); ms = np.concatenate(ms)
    o = np.argsort(sc, kind='stable'); sc = sc[o]; ms = ms[o]
    ce = np.cumsum(ms); cs = ce - ms
    tb = (T['r0'] - 1) / 2
    bnd = np.concatenate([[0.0], np.cumsum(T['p'])])
    obj = 0.0
    for t in range(T['r0']):
        ov = np.clip(np.minimum(ce, bnd[t + 1]) - np.maximum(cs, bnd[t]), 0, None)
        obj += (t - tb) * float(np.sum(ov * sc))
    return 2 * obj, float(np.sum(ms * sc))

def J0f(T):
    q = T['q']; J = T['j0']; a = [j - (J - 1) / 2 for j in range(J)]
    Pk = 0.0; Js = []
    for kb in range(1, T['r0']):
        Pk += T['p'][kb - 1]; cum = 0.0; v = 0.0
        for j in range(J):
            v += -a[j] * min(q[j], max(0.0, Pk - cum)); cum += q[j]
        Js.append(v)
    return Js, 2 * sum(Js)

def J0_nw(T):
    """Independent: north-west-corner transport, rows ascending vs columns ascending."""
    rem_r = list(T['p']); rem_c = list(T['q']); t = j = 0; tot = 0.0
    tb = (T['r0'] - 1) / 2; jb = (T['j0'] - 1) / 2
    while t < T['r0'] and j < T['j0']:
        m = min(rem_r[t], rem_c[j]); tot += m * (t - tb) * (j - jb)
        rem_r[t] -= m; rem_c[j] -= m
        if rem_r[t] <= 1e-15: t += 1
        if j < T['j0'] and rem_c[j] <= 1e-15: j += 1
    return 2 * tot

def full_surplus(T, beta, u, v):
    _, I0, _ = assign(T, beta, 0.0, False)
    if T['dual']:
        _, IP, _ = assign(T, beta, u - v, True)
    else:
        _, IP, _ = assign(T, beta, u - v, False)
    J0 = J0f(T)[1]
    comb_ = (I0 + IP + J0 * (u + v)) / 2
    return V1(T) - B0(T, beta) + Qc(T, beta) - Omega(T) - comb_, dict(I0=I0, IP=IP, J0=J0, comb=comb_)

TPL = {
    'U':  (tmpl([61, 141, 141, 61], [128, 148, 128], 2, 1, True), (.59, .6305), .03847, .0843, 1e8),
    'E':  (tmpl([64, 129, 129, 64], [123, 140, 123], 2, 1, True), (.60, .81), .0494, .0494, 8e7),
    'E+': (tmpl([64, 129, 129, 64], [123, 140, 123], 2, 1, True), (.60, .85), .04705, .04705, 8e7),
    'A':  (tmpl([58, 149, 149, 58], [130, 154, 130], 2, 1, True), (.53, .557), .06965, .06965, 1e8),
    'B':  (tmpl([26, 57, 77, 84, 77, 57, 26], [53, 71, 78, 78, 71, 53], 2, 2, False), (.59, 3.422), .02594, .02594, 1e8),
    'C':  (tmpl([31, 61, 90, 106, 114, 106, 90, 61, 31], [153, 192, 192, 153], 3, 1, False), (.9, 1.5), .02545, .02545, 7e7),
}
AST = {  # Astra Â§10.2-10.5 at the band top
 'U': dict(P2=.2892118420, Q2=.3349671601, V=.4430134371, E=-2.5970165173, mu=-2.3320079906, B0=.1530488183, Q=.0005932071, Om=.0066462349,
           I0=.217736185124, IP=.197738061846, J0=1.237623762376, comb=.283708658138, raw=.00020293, cert=.00016293),
 'E': dict(P2=.2783564659, Q2=.3346264329, V=.4378106958, E=-2.3758149293, mu=-1.9705824532, B0=.1602983574, Q=.0003110615, Om=.0069561629,
           I0=.215977830506, IP=.197043713076, J0=1.300518134715, comb=.270756367646, raw=.00011086, cert=.00006086),
 'E+': dict(P2=.2783564659, Q2=.3346264329, V=.4378106958, E=-2.3295442305, mu=-1.9010415199, B0=.1629115021, Q=.0002824740, Om=.0069561629,
           I0=.215977830506, IP=.197850232406, J0=1.300518134715, comb=.268103409694, raw=.00012209, cert=.00007209),
 'A': dict(P2=.2983150132, Q2=.3355737590, V=.4427123879, E=-2.7082735687, mu=-2.5108270336, B0=.1490350930, Q=.0008279374, Om=.0064856978,
           I0=.216966307929, IP=.193363618381, J0=1.188405797101, comb=.287937426923, raw=.00008210, cert=.00004210),
 'B': dict(P2=.1639790217, Q2=.1707430644, V=.5481146865, E=.3769612227, mu=1.1056780779, B0=.2148156124, Q=.0000023500, Om=0.0,
           I0=.204947943957, IP=.204947943957, J0=4.945544554455, comb=.333235369699, raw=.00006605, cert=.00002605),
 'C': dict(P2=.1281915564, Q2=.2531947070, V=.5528996938, E=-.3434301121, mu=.2181611871, B0=.2355779899, Q=.0000312602, Om=0.0,
           I0=.209925362319, IP=.209925362319, J0=4.205797101449, comb=.316962898551, raw=.00039006, cert=.00033291),
}
CUTS = {  # first b, M1, M2 (ordinary), dual b, M1, M2
 'U': (.14898647507, .02762307170, .05362194916, .12999973046, .02552817350, .04781268392),
 'E': (.13630677506, .02840408834, .05118073858, .12305860800, .02600811522, .04650562610),
 'E+': (.13630677506, .02840408834, .05118073858, .12356759322, .02611153496, .04670204628),
 'A': (.15743960840, .02671721008, .05504873381, .13852127263, .02403794439, .04860592040),
}
LENS = {
 'U': ([.00575450270, .02839393346, .02685156384], [.05488732596, .074, .07311267404]),
 'E': ([.02427523193, .02768574931, .01203901876], [.06929606836, .07, .05370393164]),
 'E+': ([.02439152774, .02767171825, .01193675401], [.06925071476, .07, .05374928524]),
 'A': ([.01913953870, .02799979406, .01086066723], [.07324194202, .077, .05675805798]),
}

print('vr141 R106 check  mode=%s' % ('DRY' if DRY else 'FULL'))

# ---------------------------------------------------------------- Z1 polynomial / analytic pieces
print('\n== Z1 Chebyshev polynomial (26), |P\'|, Phi, H2 Taylor')
from numpy.polynomial import chebyshev as Ch, polynomial as Po
cc = np.zeros(8); cc[1] = -.006; cc[3] = .011; cc[5] = .015; cc[7] = -.015
pc = Ch.cheb2poly(cc)
want = np.array([0, .141, 0, -1.096, 0, 1.92, 0, -.96])
chk('Z1.1 (26) power form from T1,T3,T5,T7', np.max(np.abs(pc - want)) < 1e-12, str(np.round(pc, 6)))
X = np.linspace(-1, 1, 2000001)
dP = dPpoly(X)
chk('Z1.2 max|P\'| on [-1,1] = .267 (at endpoints)', abs(np.max(np.abs(dP)) - .267) < 1e-12, 'max %.9f' % np.max(np.abs(dP)))
crit = np.roots([40.32, -38.4, 6.576])
chk('Z1.3 interior critical P\' values', all(abs(dPpoly(math.sqrt(y))) < .267 for y in crit), str([round(dPpoly(math.sqrt(y)), 6) for y in crit]))
phid = Po.polyder(np.array([0, 0, .0705, 0, -.274, 0, .32, 0, -.12]))
chk('Z1.4 Phi\' = P', np.max(np.abs(phid - want)) < 1e-12)
chk('Z1.5 Omega coefficient sum k c_k^2 = .003099', abs(sum(k * c * c for k, c in CK) - .003099) < 1e-15)
z = lg(p / (1 - p)); cst = 2 / LN2
h = -(p * lg(p) + (1 - p) * lg(1 - p))
close('Z1.6 h = H2(p)', h, .94995552718833063481, 1e-14)
W = np.linspace(-p + 1e-9, 1 - p - 1e-9, 400001)
Hv = -((p + W) * np.log2(p + W) + (1 - p - W) * np.log2(1 - p - W))
chk('Z1.7 H2(p+w) <= h - z w - (2/ln2) w^2 on grid', np.all(Hv <= h - z * W - cst * W * W + 1e-12))

# ---------------------------------------------------------------- Z2 template tables
print('\n== Z2 template tables at band top (Â§10.2-10.5) and band sweep (Â§10.6)')
for key, (T, band, u, v, Dmin) in TPL.items():
    A_ = AST[key]; bt = band[1]
    close('Z2.%s P2' % key, P2(T), A_['P2'], 5e-11)
    close('Z2.%s Q2' % key, Q2(T), A_['Q2'], 5e-11)
    close('Z2.%s V(1)' % key, V1(T), A_['V'], 5e-11)
    close('Z2.%s E(beta_top)' % key, Efun(T, bt), A_['E'], 5e-10)
    close('Z2.%s mu0' % key, mu0(T, bt), A_['mu'], 5e-10)
    close('Z2.%s B0' % key, B0(T, bt), A_['B0'], 5e-10)
    close('Z2.%s Q' % key, Qc(T, bt), A_['Q'], 5e-11)
    close('Z2.%s Omega' % key, Omega(T), A_['Om'], 5e-11)
    sur, dd = full_surplus(T, bt, u, v)
    close('Z2.%s I0' % key, dd['I0'], A_['I0'], 2e-11)
    close('Z2.%s IP' % key, dd['IP'], A_['IP'], 2e-11)
    close('Z2.%s J0' % key, dd['J0'], A_['J0'], 2e-12)
    close('Z2.%s J0 (north-west transport, independent)' % key, J0_nw(T), A_['J0'], 1e-12)
    close('Z2.%s combined assignment' % key, dd['comb'], A_['comb'], 3e-11)
    chk('Z2.%s raw surplus > %.8f' % (key, A_['raw']), sur > A_['raw'], 'surplus %.10f' % sur)
    chk('Z2.%s certified = raw - 4000/Dmin > %.8f' % (key, A_['cert']), sur - 4000 / Dmin > A_['cert'], '%.10f' % (sur - 4000 / Dmin))
    Id, mean0 = assign_disc(T, bt, 0.0, False)
    close('Z2.%s I0 by discretized sort (independent)' % key, Id, dd['I0'], 2e-7)
    if T['dual']:
        Ipd, meanP = assign_disc(T, bt, u - v, True)
        close('Z2.%s IP by discretized sort (independent)' % key, Ipd, dd['IP'], 2e-7)
        chk('Z2.%s dual score has mean zero' % key, abs(meanP) < 1e-12, '%.2e' % meanP)
    zn = T['zeta'] * T['n']
    chk('Z2.%s omega <= zeta n <= 3 omega for omega in [.8,1]' % key, 1 <= zn <= 2.4, 'zeta n = %.6f' % zn)
    # band sweep: worst at top
    grid = np.linspace(band[0], band[1], 9 if DRY else 41)
    sv = [full_surplus(T, b, u, v)[0] for b in grid]
    chk('Z2.%s band sweep: min surplus at top, > 4000/Dmin' % key,
        min(sv) >= sv[-1] - 1e-12 and min(sv) > 4000 / Dmin, 'min %.10f at beta %.4f' % (min(sv), grid[int(np.argmin(sv))]))
    if T['dual']:
        ok = True; okS = True
        for b in grid:
            s = b / 2; R = .63 * b
            sup = max(abs((j - (T['j0'] - 1) / 2) * s) + T['n'] * T['q'][j] / 2 for j in range(T['j0']))
            ok = ok and sup + 12 / 7e7 <= R
            okS = okS and (2 * L - .267 / R) > 2.36
        chk('Z2.%s supports inside [-R,R], R=.63 beta, whole band' % key, ok)
        chk('Z2.%s scores increasing (2L - .267/R > 2.36), whole band' % key, okS)
    # monotonicity derivative inequality Â§10.6 (dual)
for key in ('U', 'E', 'E+', 'A'):
    T = TPL[key][0]; bt = TPL[key][1][1]
    Ms0, _, cut0 = assign(T, bt, 0.0, False)
    u, v = TPL[key][2], TPL[key][3]
    MsP, _, cutP = assign(T, bt, u - v, True)
    c = CUTS[key]
    close('Z2.%s first cut b' % key, -cut0[0][0], c[0], 2e-11)
    close('Z2.%s first M1' % key, Ms0[0], c[1], 2e-11)
    close('Z2.%s first M2' % key, Ms0[1], c[2], 2e-11)
    close('Z2.%s dual cut b' % key, -cutP[0][0], c[3], 2e-11)
    close('Z2.%s dual M1' % key, MsP[0], c[4], 2e-11)
    close('Z2.%s dual M2' % key, MsP[1], c[5], 2e-11)
    chk('Z2.%s dual cut list symmetric (-b,0,b), contributions (M1,M2,M1)' % key,
        abs(cutP[0][0] + cutP[2][0]) < 1e-11 and abs(MsP[0] - MsP[2]) < 1e-11 and abs(cutP[1][0]) < 1e-11,
        'k1+k3 %.2e  M1-M3 %.2e  k2 %.2e' % (cutP[0][0] + cutP[2][0], MsP[0] - MsP[2], cutP[1][0]))
    la, lb = LENS[key]
    chk('Z2.%s first/central dual cut lengths' % key,
        max(abs(x - y) for x, y in zip(cutP[0][1], la)) < 2e-11 and max(abs(x - y) for x, y in zip(cutP[1][1], lb)) < 2e-11,
        str([round(x, 11) for x in cutP[0][1]]) + ' ' + str([round(x, 11) for x in cutP[1][1]]))
TB = TPL['B'][0]; TC = TPL['C'][0]
Msb, _, cb = assign(TB, 3.422, 0.0, False)
chk('Z2.B negative cuts', max(abs(cb[i][0] - w_) for i, w_ in enumerate([-.09747519379435, -.06287017919527, -.02218947501010])) < 1e-12)
chk('Z2.B boundary integrals', max(abs(Msb[i] - w_) for i, w_ in enumerate([.00698423141562, .01807341109011, .02617934348345])) < 1e-12)
Msc, _, ccut = assign(TC, 1.5, 0.0, False)
chk('Z2.C negative cuts exact', max(abs(ccut[i][0] - w_) for i, w_ in enumerate([-.0805, -.06325, -.04075, -.01425])) < 1e-12)
chk('Z2.C boundary integrals', max(abs(Msc[i] - w_) for i, w_ in enumerate([.00396485507246, .01024221014493, .01702481884058, .02124945652174])) < 1e-12)
JK = {'U': [.150990099010, .316831683168], 'E': [.165803108808, .318652849741], 'A': [.140096618357, .314009661836],
      'B': [.160891089109, .439356435644, .636138613861], 'C': [.067391304348, .2, .353623188406, .430434782609]}
for key, wl in JK.items():
    Js = J0f(TPL[key][0])[0]
    chk('Z2.%s J_k list' % key, max(abs(Js[i] - wl[i]) for i in range(len(wl))) < 1e-11)
# Â§10.6 inequality
chk('Z2.mono Â§10.6: 2(.63)(.53)(.25-.09)/ln2 > 1.5(.267)(.36)', 2 * .63 * .53 * (.25 - .36 / 4) / LN2 > 1.5 * .267 * .36,
    '%.6f vs %.6f' % (2 * .63 * .53 * (.25 - .36 / 4) / LN2, 1.5 * .267 * .36))
# Â§8.6 finite pieces
chk('Z2.fin potential bound lg34 + 2/(.38 ln2) < 13', lg(34) + 2 / (.38 * LN2) < 13, '%.4f' % (lg(34) + 2 / (.38 * LN2)))
chk('Z2.fin diameter < 34 at B beta=13 and C beta=4.21',
    5 * 6.5 + TB['n'] * TB['q'][0] < 34 and 3 * 4.21 + TC['n'] * TC['q'][0] < 34)
chk('Z2.fin allowance total 3474 < 4000', 20 + 400 + 50 + 2500 + 4 + 500 == 3474)
chk('Z2.fin Laplace lg 9 < 4', lg(9) < 4)
chk('Z2.fin j0(r0-1) <= 36 all templates', all(T[0]['j0'] * (T[0]['r0'] - 1) <= 36 for T in TPL.values()))

# ---------------------------------------------------------------- Z3 Theorems 6, 7, 8 thresholds (Decimal)
print('\n== Z3 Theorems 6, 7, 8 (exact integer roundings, Decimal)')
def fl(x): return int(x.to_integral_value(rounding='ROUND_FLOOR'))
def ce(x): return int(x.to_integral_value(rounding='ROUND_CEILING'))
rgrid = [Dm('0.0341') + (Dm(1) / 26 - Dm('0.0341')) * Dm(i) / 60 for i in range(61)]
Ts = [Dm(110000000), Dm(110000001), Dm(10) ** 9, Dm(10) ** 10, Dm(10) ** 12]
w6 = dict(mD=0, vD=0, blo=9, bhi=0, Dmin=10 ** 30, incl=0)
w7 = dict(mD=0, bhi=0, blo=9, Dmin=10 ** 30); w7b = dict(mD=0, bhi=0, Dmin=10 ** 30)
w8 = dict(mD=0, blo=9, bhi=0)
for T in Ts:
    g = Dm(GAMMA) * T
    for r in rgrid:
        m = Dm(14 * fl(r * T / 14)); K = T + m
        # Thm 6: X = T
        D = Dm(1000 * fl(T / 1000))
        xlo = ce(K - Dm('0.084') * T)
        w6['mD'] = max(w6['mD'], m / D)
        w6['vD'] = max(w6['vD'], (K - xlo - g) / D)
        w6['blo'] = min(w6['blo'], ce(PD * (xlo - 1)) / D)
        w6['bhi'] = max(w6['bhi'], fl(PD * (T - m) + Dm('0.021') * T) / D)
        w6['Dmin'] = min(w6['Dmin'], D)
        w6['incl'] = max(w6['incl'], (2 * m + Dm('0.00035') * T) / T)
        # Thm 7 (39): x <= K - .782T
        xmax = fl(K - Dm('0.782') * T); D7 = Dm(1000 * fl((K - xmax) / 1000))
        w7['mD'] = max(w7['mD'], m / D7); w7['bhi'] = max(w7['bhi'], fl(Dm('0.633') * T) / D7)
        w7['blo'] = min(w7['blo'], ce(PD * (T - 1)) / Dm(1000 * fl((T - m) / 1000)))
        w7['Dmin'] = min(w7['Dmin'], D7)
        # Thm 8: X = T - m
        D8 = Dm(1000 * fl((T - m) / 1000))
        w8['mD'] = max(w8['mD'], m / D8)
        w8['blo'] = min(w8['blo'], ce(PD * (T - 1)) / D8); w8['bhi'] = max(w8['bhi'], fl(Dm('0.633') * T) / D8)
    # (40) r = .0341
    m = Dm(14 * fl(Dm('0.0341') * T / 14)); K = T + m
    xmax = fl(K - Dm('0.745') * T); D7 = Dm(1000 * fl((K - xmax) / 1000))
    w7b['mD'] = max(w7b['mD'], m / D7); w7b['bhi'] = max(w7b['bhi'], fl(Dm('0.633') * T) / D7); w7b['Dmin'] = min(w7b['Dmin'], D7)
chk('Z3.6a m/D < .03847', w6['mD'] < Dm('0.03847'), '%.9f' % w6['mD'])
chk('Z3.6b (K-x-g)/D < .0843', w6['vD'] < Dm('0.0843'), '%.9f' % w6['vD'])
chk('Z3.6c beta lower > .59', w6['blo'] > Dm('0.59'), '%.9f' % w6['blo'])
chk('Z3.6d beta upper < .6305 (Astra <.630421)', w6['bhi'] < Dm('0.6305') and w6['bhi'] < Dm('0.630421'), '%.9f' % w6['bhi'])
chk('Z3.6e D >= 1e8', w6['Dmin'] >= 10 ** 8, str(w6['Dmin']))
chk('Z3.6f inclusion 2m + .00035T < .084T', w6['incl'] < Dm('0.084'), '%.9f' % w6['incl'])
chk('Z3.6g N-R105-a asymptote p(.9659)+.021 = .630415048974', abs(PD * Dm('0.9659') + Dm('0.021') - Dm('0.630415048974')) < Dm('1e-12'))
chk('Z3.7a (39) m/D < .049185 < .0494', w7['mD'] < Dm('0.049185'), '%.9f' % w7['mD'])
chk('Z3.7b (39) beta < .81, > .60', w7['bhi'] < Dm('0.81') and w7['blo'] > Dm('0.60'), '%.9f %.9f' % (w7['bhi'], w7['blo']))
chk('Z3.7c (39) D > 8e7', w7['Dmin'] > 8 * 10 ** 7, str(w7['Dmin']))
chk('Z3.7d (40) m/D < .045773 < .04705, beta < .85, D > 8e7', w7b['mD'] < Dm('0.045773') and w7b['bhi'] < Dm('0.85') and w7b['Dmin'] > 8 * 10 ** 7,
    '%.9f %.9f %d' % (w7b['mD'], w7b['bhi'], w7b['Dmin']))
chk('Z3.8a m/D < .041', w8['mD'] < Dm('0.041'), '%.9f' % w8['mD'])
chk('Z3.8b .60 < beta < .66 (inside E band)', w8['blo'] > Dm('0.60') and w8['bhi'] < Dm('0.66'), '%.9f %.9f' % (w8['blo'], w8['bhi']))

# ---------------------------------------------------------------- Z4 Lemmas 1-3, (45): brute force on random small instances
print('\n== Z4 exact reach (Lemmas 1, 2), covering (Lemma 3), identity (45)')
rng = random.Random(14106)
def setup(T, r):
    m = 14 * (int(r * T) // 14)
    tau = 1 - lg(1 - 2.0 ** (2 - m))
    return m, tau, m - tau
def ux(x, T): return floor(p * x + (0.006 if x <= 0.08 * T else 0.021) * T)
def left_brute(T, m, H, g, B, C, F, lam):
    A = max(T - B, 0); K = T + m; out = set()
    for x in range(2 * m, T - m + 1):
        lo, hi = ceil(p * (x - 1)), ux(x, T)
        for s in range(lo, hi + 1):
            if F + A + L * max(s - C, 0) <= H and lam + A - L * min(s, C) <= K - x - g:
                out.add(x); break
    return out
def left_formula(T, m, tau, g, B, C, F, lam):
    A = max(T - B, 0); c = L * C; d = lam - T + g
    U = m - A - F - tau; V = m - A - d
    if U < 0: return set(), None
    eL = max(d, F + tau - 1 + U - L * floor(U / L))
    top = floor(c + m - A - eL)
    return {x for x in range(2 * m, T - m + 1) if x <= top and x - L * ux(x, T) <= V}, eL
def right_brute(T, m, H, g, B, C, F, lam):
    K = T + m; out = set(); lT = ceil(p * (T - 1)); S = floor(.633 * T)
    for x in range(2 * m, T - m + 1):
        Ax = max(K - x - B, 0)
        for s in range(lT, S + 1):
            if F + Ax + L * max(s - C, 0) <= H and lam + Ax - L * min(s, C) <= m - g:
                out.add(x); break
    return out
def right_formula(T, m, tau, g, B, C, F, lam):
    c = L * C; d = lam - T + g; lT = ceil(p * (T - 1)); S = floor(.633 * T)
    eR = max(F + tau + max(L * lT - c, 0), d + max(T - c, T - L * S))
    if eR > m: return set(), eR
    xs = T - B + ceil(eR)
    return {x for x in range(2 * m, T - m + 1) if x >= xs}, eR
NR = 150 if DRY else 1500
badL = badR = nzL = nzR = bad3 = bad13 = 0
for it in range(NR):
    T = rng.randint(800, 1500); r = rng.uniform(.0341, 1 / 26)
    m, tau, H = setup(T, r); g = rng.uniform(0, 6)
    # left point
    B = T - rng.randint(0, m + 5) + rng.choice([0, 0, rng.randint(0, 40)])
    C = rng.randint(0, int(1.1 * T / L)); F = rng.uniform(0, m); lam = T - g + rng.uniform(-10, m + 10)
    bs = left_brute(T, m, H, g, B, C, F, lam); fs, eL = left_formula(T, m, tau, g, B, C, F, lam)
    if bs != fs: badL += 1
    if bs: nzL += 1
    if eL is not None:
        eps = max(F, lam - T + g)
        if not (-1e-9 <= eL - eps < tau - 1 + L): bad3 += 1
    # right point
    B2 = rng.randint(int(.2 * T), T); C2 = rng.randint(0, int(1.1 * T / L)); F2 = rng.uniform(0, m)
    lam2 = T - g + rng.uniform(-m, m)
    bs = right_brute(T, m, H, g, B2, C2, F2, lam2); fs, eR = right_formula(T, m, tau, g, B2, C2, F2, lam2)
    if bs != fs: badR += 1
    if bs: nzR += 1
    c2 = L * C2; eps2 = max(F2, lam2 - T + g)
    if c2 <= T and not (-1e-9 <= eR - (eps2 + T - c2) < tau + L - 1): bad13 += 1
chk('Z4.1 Lemma 1 exact left set = brute force (%d cases, %d nonempty)' % (NR, nzL), badL == 0, 'mismatches %d' % badL)
chk('Z4.2 Lemma 1 (3): 0 <= e_L - eps < tau-1+L', bad3 == 0, 'violations %d' % bad3)
chk('Z4.3 Lemma 2 exact right suffix = brute force (%d cases, %d nonempty)' % (NR, nzR), badR == 0, 'mismatches %d' % badR)
chk('Z4.4 Lemma 2 (13): 0 <= theta_R < tau+L-1 when c <= T', bad13 == 0, 'violations %d' % bad13)
# Lemma 3: cover equivalence for oriented pairs
NP = 150 if DRY else 800; bad = pos = 0
for it in range(NP):
    T = rng.randint(800, 1400); r = rng.uniform(.0341, 1 / 26); m, tau, H = setup(T, r); g = rng.uniform(0, 4)
    B1 = T - rng.randint(0, 6); C1 = rng.randint(int(.5 * T / L), int(.9 * T / L)); F1 = rng.uniform(0, m / 3)
    lam1 = T - g + rng.uniform(0, m / 3)
    B2 = rng.randint(int(.2 * T), int(.5 * T)); C2 = rng.randint(int(.9 * T / L), int(1.05 * T / L)); F2 = rng.uniform(0, m / 3)
    lam2 = T - g + rng.uniform(0, m / 3)
    Ls = left_brute(T, m, H, g, B1, C1, F1, lam1); Rs = right_brute(T, m, H, g, B2, C2, F2, lam2)
    cover = all((x in Ls) or (x in Rs) for x in range(2 * m, T - m + 1))
    fL, eL1 = left_formula(T, m, tau, g, B1, C1, F1, lam1); fR, eR2 = right_formula(T, m, tau, g, B2, C2, F2, lam2)
    xR = T - B2 + ceil(eR2) if eR2 <= m else None
    if xR is None or not (2 * m < xR <= T - m) or eL1 is None:
        continue
    A1 = max(T - B1, 0); V1_ = m - A1 - (lam1 - T + g)
    gate = all(x - L * ux(x, T) <= V1_ for x in range(2 * m, xR))
    f16 = B2 + L * C1 >= T - m + A1 + eL1 + ceil(eR2) - 1
    if cover != (gate and f16): bad += 1
    if cover: pos += 1
chk('Z4.5 Lemma 3 cover <=> gate (15) and (16) (%d covering cases)' % pos, bad == 0 and pos > 0, 'mismatches %d' % bad)
# (45) identity
bad = 0
for it in range(2000):
    T = 10 ** 6; m = rng.uniform(3e4, 4e4); g = rng.uniform(0, 200)
    B1, B2, c1, c2 = (rng.uniform(.2, 1.1) * T for _ in range(4))
    if rng.random() < .1: B2 = B1
    e1, e2 = rng.uniform(0, 5e4), rng.uniform(0, 5e4); A1 = rng.uniform(0, 3e4)
    eL1 = e1 + rng.uniform(0, 2); eR2c = e2 + rng.uniform(0, 3)
    W_ = T - g + e1 + e2 + 1 - rng.uniform(0, 5)
    tie = 1 if B1 == B2 else 0
    Dd = min(B1, B2) + min(c1, c2) + tie
    sst = B2 + c1 - (T - m + A1 + eL1 + eR2c - 1); wst = T - g + e1 + e2 + 1 - W_
    rhs = m - g + 2 - A1 - sst - wst - (eL1 - e1) - (eR2c - e2) + max(B2 - B1, 0) + max(c1 - c2, 0) - tie
    if abs((W_ - Dd) - rhs) > 1e-6: bad += 1
chk('Z4.6 identity (45) on 2000 random instances', bad == 0)

# ---------------------------------------------------------------- Z5 Theorem 10 entropy discard
print('\n== Z5 Theorem 10')
c_ = cst
r = 1 / 26; t = .084 - r; Tm = 1.1e8
umin = (t - r + GAMMA - 2 / Tm) / L
close('Z5.1 t endpoint .084-1/26', t, .045538461538461, 1e-14)
chk('Z5.2 u_min > .00454957', umin > .00454957, '%.10f' % umin)
chk('Z5.3 regime: u_min <= z t/(2c*)', umin <= z * t / (2 * c_), '%.6f vs %.6f' % (umin, z * t / (2 * c_)))
sav = c_ * umin ** 2 / t
chk('Z5.4 saving c* u^2/t > .0013114', sav > .0013114, '%.10f' % sav)
chk('Z5.5 other regime z^2 t/(4c*) > .0023', z * z * t / (4 * c_) > .0023, '%.6f' % (z * z * t / (4 * c_)))
def minsave(u, t):
    vs = max(0.0, u - z * t / (2 * c_))
    return z * vs + c_ * u * u / (1 - t) + c_ * (vs - u) ** 2 / t
worst = 9
for r_ in np.linspace(.0341, 1 / 26, 31):
    for t_ in np.linspace(.084 - r_, .75, 400):
        u_ = (t_ - r_ + GAMMA - 2 / Tm) / L
        if u_ > .021 * 1.0 + 1: continue
        worst = min(worst, minsave(u_, t_))
chk('Z5.6 grid over (r,t): min saving >= .00130 (incl. dropped 1/(1-t) term)', worst >= .00130, '%.10f' % worst)
vv = np.linspace(0, .05, 20001)
chk('Z5.7 closed-form min over v matches numeric', abs(min(z * vv + c_ * (vv - umin) ** 2 / t) - c_ * umin ** 2 / t) < 1e-9)
hd = Dm(str(h))
chk('Z5.8 h - .0013 < .948656', hd - Dm('0.0013') < Dm('0.948656'), str(hd - Dm('0.0013')))
res = (Dm('0.9488094') - (hd - Dm('0.0013'))) * Dm(110000000) - Dm(lg(4 * (1.1e8 + 1) ** 3))
chk('Z5.9 discard reserve at 1.1e8 > 16000 bits', res > 16000, '%.2f' % res)

# ---------------------------------------------------------------- Z6 Theorem 11 variable bands, tangents
print('\n== Z6 Theorem 11')
_, I0B, _ = assign(TB, 1.0, 0.0, False); _, I0C, _ = assign(TC, 1.0, 0.0, False)
J0B = J0f(TB)[1]; J0C = J0f(TC)[1]
def kN(T, I0, J0, beta): return (V1(T) - B0(T, beta) + Qc(T, beta) - I0) / J0
def fC(t): return t * kN(TC, I0C, J0C, 1.0711 / t)
def fB(y): return y * kN(TB, I0B, J0B, .6332 / y)
def fprime(T, I0, J0, beta):
    n = T['n']; r0 = T['r0']; j0 = T['j0']; s = beta / T['h0']
    return kN(T, I0, J0, beta) + (2 * Qc(T, beta) + n / (2 * LN2) * ((1 - Q2(T)) / r0 + (P2(T) - 1 / r0) * (j0 - 1) * s / ((j0 - 1) * s + n * T['q'][0]))) / J0
AT = {'C': (.718, 1.0711, TC, I0C, J0C, fC, dict(E=-.349348596806, mu=.210497402096, B0=.235305953879, Q=.000031605584, k=.025607508064, f=.018386190790, fp=.037397051726, ic=-.008464892350)),
      'B': (.274, .6332, TB, I0B, J0B, fB, dict(E=-.092692089477, mu=.543588000838, B0=.198864535199, Q=.000005152860, k=.029179266021, f=.007995118890, fp=.037395439817, ic=-.002251231620))}
for key, (x0, cnum, T, I0, J0, f, w_) in AT.items():
    b = cnum / x0
    close('Z6.%s E' % key, Efun(T, b), w_['E'], 5e-11)
    close('Z6.%s mu0' % key, mu0(T, b), w_['mu'], 5e-11)
    close('Z6.%s B0' % key, B0(T, b), w_['B0'], 5e-11)
    close('Z6.%s Q' % key, Qc(T, b), w_['Q'], 5e-12)
    close('Z6.%s k' % key, kN(T, I0, J0, b), w_['k'], 5e-11)
    close('Z6.%s f' % key, f(x0), w_['f'], 5e-11)
    fp = fprime(T, I0, J0, b); hh = 1e-6
    close('Z6.%s f\' formula' % key, fp, w_['fp'], 5e-11)
    close('Z6.%s f\' numeric (independent)' % key, (f(x0 + hh) - f(x0 - hh)) / (2 * hh), fp, 1e-8)
    close('Z6.%s intercept' % key, f(x0) - x0 * fp, w_['ic'], 5e-11)
tg = np.linspace(1.0711 / 4.21, 1.0711 / .9, 3001 if not DRY else 401)
yg = np.linspace(.6332 / 13, .6332 / .59, 3001 if not DRY else 401)
fCv = np.array([fC(x) for x in tg]); fBv = np.array([fB(x) for x in yg])
chk('Z6.1 f3(t) >= .0373954 t - .0084650 on t in [.2544,1.19]', np.all(fCv >= .0373954 * tg - .0084650 - 1e-13), 'min gap %.3e' % np.min(fCv - (.0373954 * tg - .0084650)))
chk('Z6.2 f2(y) >= .0373954 y - .0022513 on y in [.0487,1.073]', np.all(fBv >= .0373954 * yg - .0022513 - 1e-13), 'min gap %.3e' % np.min(fBv - (.0373954 * yg - .0022513)))
chk('Z6.3 f3 convex (second differences)', np.all(np.diff(fCv, 2) > -1e-13))
chk('Z6.4 f2 convex (second differences)', np.all(np.diff(fBv, 2) > -1e-13))
kC = [kN(TC, I0C, J0C, b) for b in np.linspace(.9, 4.21, 400)]; kB = [kN(TB, I0B, J0B, b) for b in np.linspace(.59, 13, 400)]
chk('Z6.5 sup k_C, sup k_B < .05', max(kC) < .05 and max(kB) < .05, '%.6f %.6f' % (max(kC), max(kB)))
chk('Z6.6 bands cover 1.0711/.2549 and .6332/.04989', 1.0711 / .2549 <= 4.21 and .6332 / .04989 <= 13 and 1.0711 / 1.0 >= .9)
chk('Z6.7 (58) finite loss < 2000', 100 + 4000 / 4.2057971 + 4000 / 4.9455445 + 1 < 2000, '%.2f' % (100 + 4000 / 4.2057971 + 4000 / 4.9455445 + 1))
Tm = Dm(110000000)
v53 = (Dm('0.9659') - Dm('0.0107163') - 2000 / Tm) / Dm('0.9626046')
chk('Z6.8 (53) t+y > .99227192', v53 > Dm('0.99227192'), str(v53))
v69 = (Dm('0.9659') - Dm('0.0107163') + Dm('0.000010') - 2002 / Tm) / Dm('0.9626046')
chk('Z6.9 (69) t+y > .9922822', v69 > Dm('0.9922822'), str(v69))
chk('Z6.10 tangent intercept sum .0084650+.0022513 = .0107163, 1-.0373954 = .9626046', Dm('0.0084650') + Dm('0.0022513') == Dm('0.0107163'))
chk('Z6.11 rounded slopes below both exact slopes', .0373954 <= min(fprime(TC, I0C, J0C, 1.0711 / .718), fprime(TB, I0B, J0B, .6332 / .274)))
chk('Z6.12 R105 pair: .02545*.698 - .008 = .009764 margin', abs(.02545 * .698 - .008 - .0097641) < 1e-6)

# ---------------------------------------------------------------- Z7 Â§20 limiting configuration (leading order)
print('\n== Z7 Â§20 formal pair')
r = .0341; g_ = GAMMA
lam1, F1, B1, c1 = 1.020, .020134, 1.0, .718
lam2, F2, B2, c2 = 1.010, .010134, .278168, 1.0
d1 = lam1 - 1 + g_; d2 = lam2 - 1 + g_
xL = c1 + r - 0 - max(d1, F1); xR = 1 - B2 + max(F2, d2 - min(c2 - 1, .633 * L - 1))
close('Z7.1 x_L = .731966', xL, .731966, 1e-12)
close('Z7.2 x_R = .731966', xR, .731966, 1e-12)
chk('Z7.3 V1 = .013966 > 0, U1 > 0, e_R2 <= m', abs(r - d1 - .013966) < 1e-12 and r - F1 > 0 and max(F2, d2) <= r)
chk('Z7.4 B2 <= 1 - m (N-R106-d), B1 > B2, c1 < c2', B2 <= 1 - r and B1 > B2 and c1 < c2)
chk('Z7.5 reverse-prime tests pass: .020134 > f3(.718), .010134 > f2(.278168)', max(F1, lam1 - B1) > fC(.718) and max(F2, d2) > fB(.278168),
    '%.6f %.6f' % (fC(.718), fB(.278168)))
chk('Z7.6 sum .996168 > .99228', B2 + c1 > .99228)
Wd = max(lam1 + F2, lam2 + F1); Dd = min(B1, B2) + min(c1, c2)
close('Z7.7 deficit = r - gamma = .033966', Wd - Dd, r - g_, 1e-12)
mu1 = max(lam1 - F1, B1, c1); mu2 = max(lam2 - F2, B2, c2)
chk('Z7.8 (59) holds', min(B1 / mu1, B2 / mu2) + min(c1 / mu1, c2 / mu2) <= 1)
close('Z7.9 (64) coefficients -.02, -.01', (mu1 - lam1) + (mu2 - lam2), -.03, 1e-12)
chk('Z7.10 heights in EF range [.9625,1.071)', .9625 <= lam1 < 1.071 and .9625 <= lam2 < 1.071)

# ---------------------------------------------------------------- Z8 Theorem 13 random tests
print('\n== Z8 Theorem 13 random tests')
NT = 400 if DRY else 4000; bad = 0; tight = 0
for it in range(NT):
    mu1, mu2 = rng.uniform(.5, 2), rng.uniform(.5, 2)
    while True:
        Bw = [rng.uniform(0, mu1), rng.uniform(0, mu2)]; cw = [rng.uniform(0, mu1), rng.uniform(0, mu2)]
        if min(Bw[0] / mu1, Bw[1] / mu2) + min(cw[0] / mu1, cw[1] / mu2) <= 1: break
    d1, d2 = rng.randint(0, 5), rng.randint(0, 5)
    sup = {}
    k = rng.randint(1, (d1 + 1) * (d2 + 1))
    cells = [(i, j) for i in range(d1 + 1) for j in range(d2 + 1)]
    for (i, j) in rng.sample(cells, k):
        cv = rng.randint(-4, 4)
        if cv: sup[(i, j)] = cv
    if not sup: continue
    SQ = max(mu1 * i + mu2 * j for (i, j) in sup)
    O3 = min(cw[0] * i + cw[1] * j for (i, j) in sup)
    O2 = None
    for u_ in range(d1 + 1):
        for v_ in range(d2 + 1):
            ruv = sum(cv * comb(i, u_) * comb(j, v_) for (i, j), cv in sup.items())
            if ruv != 0:
                val = Bw[0] * u_ + Bw[1] * v_
                O2 = val if O2 is None else min(O2, val)
    if O2 + O3 > SQ + 1e-9: bad += 1
    if O2 + O3 > SQ - 1e-3: tight += 1
chk('Z8.1 (60) O2+O3 <= S_Q under (59), %d random polynomials (%d near-tight)' % (NT, tight), bad == 0, 'violations %d' % bad)

# ---------------------------------------------------------------- Z9 Â§23 ledger, Lemma 15
print('\n== Z9 Â§23 ledger')
e0 = Dm('0.948803641'); e1 = e0 + Dm('0.0000025')
chk('Z9.1 J^{1/2} charge = .000005/2 = .0000025; exponent .948806141', e1 == Dm('0.948806141'))
resv = Dm('0.9488094') - e1
chk('Z9.2 reserve .000003259', resv == Dm('0.000003259'))
bits = resv * Tm; pref = 50 + 11 * Dm(lg(1.1e8 + 2))
chk('Z9.3 reserve 358.49 bits, prefactor < 343.843', abs(bits - Dm('358.49')) < Dm('0.001') and pref < Dm('343.843'), '%s %s' % (bits, pref))
chk('Z9.4 margin after .5-bit coloring > 14.14', bits - pref - Dm('0.5') > Dm('14.14'), str(bits - pref - Dm('0.5')))
chk('Z9.5 margin increasing: .000003259 > 11/((T+2) ln2) at 1.1e8', 3.259e-6 > 11 / ((1.1e8 + 2) * LN2))
chk('Z9.6 q* window: .000005T - 1 < lg floor(2^{.000005T}) <= .000005T at 1.1e8', 550 - 1 < lg(math.floor(2.0 ** 550)) <= 550)

# ---------------------------------------------------------------- Z10 Q3 witnesses and sweeps
print('\n== Z10 Q3 (Â§24-25)')
def famA(N, a, c):
    return tmpl([a, N // 2 - a, N // 2 - a, a], [c, N - 2 * c, c], 2, 1, True)
def famB(N, a, b, c, d, e):
    return tmpl([a, b, c, N - 2 * (a + b + c), c, b, a], [d, e, N // 2 - d - e, N // 2 - d - e, e, d], 2, 2, False)
def kA_(T, beta, nb=110):
    _, I0, _ = assign(T, beta, 0.0, False, nb); _, IP, _ = assign(T, beta, 0.0, True, nb)
    return (V1(T) - B0(T, beta) + Qc(T, beta) - Omega(T) - (I0 + IP) / 2) / J0f(T)[1], I0, IP
def kB_(T, beta, nb=110):
    _, I0, _ = assign(T, beta, 0.0, False, nb)
    return (V1(T) - B0(T, beta) + Qc(T, beta) - I0) / J0f(T)[1], I0
for (args, beta, want) in [((414, 58, 130), .557, .0697190904282), ((412, 58, 130), .557, .0697171697377), ((414, 57, 130), .53, .0726182330613)]:
    close('Z10.A %s at %.3f' % (str(args), beta), kA_(famA(*args), beta)[0], want, 5e-12)
for (args, beta, want) in [((404, 26, 57, 77, 53, 71), 3.422, .0259533563371), ((402, 26, 56, 77, 53, 70), 3.422, .0259527603270),
                           ((416, 24, 54, 79, 51, 73), .59, .0419499894681)]:
    close('Z10.B %s at %.3f' % (str(args), beta), kB_(famB(*args), beta)[0], want, 5e-12)
TA2 = famA(412, 58, 130); kk, I0r, IPr = kA_(TA2, .557)
close('Z10.A runner V(1)', V1(TA2), .441809292649, 5e-12); close('Z10.A runner B0', B0(TA2, .557), .148639329880, 5e-12)
close('Z10.A runner Q', Qc(TA2, .557), .000810649774, 5e-12); close('Z10.A runner I0', I0r, .216011410333, 5e-12)
close('Z10.A runner IP', IPr, .192406482705, 5e-12); close('Z10.A runner J0', J0f(TA2)[1], 1.194174757282, 5e-12)
close('Z10.A runner Omega', Omega(TA2), .006517181774, 5e-12)
TB2 = famB(402, 26, 56, 77, 53, 70); kk, I0r = kB_(TB2, 3.422)
close('Z10.B runner V(1)', V1(TB2), .546000207297, 5e-12); close('Z10.B runner B0', B0(TB2, 3.422), .214190112074, 5e-12)
close('Z10.B runner Q', Qc(TB2, 3.422), .000002314989, 5e-12); close('Z10.B runner I0', I0r, .203598027103, 5e-12)
close('Z10.B runner J0', J0f(TB2)[1], 4.940298507463, 5e-12)
close('Z10 product .0259533563371(.0697190904282+.000134)', .0259533563371 * (.0697190904282 + .000134), .0018129221471, 1e-12)
close('Z10 certified product .02594(.06965+.000134)', .02594 * (.06965 + .000134), .00181019696, 1e-15)
chk('Z10 favourable-endpoint product < .003052', .04195 * (.072619 + .000134) < .003052)
if not DRY:
    tA = time.time(); bestA = []
    for N in range(380, 431, 2):
        for a in range(48, 73):
            for c in range(116, 136):
                bestA.append((kA_(famA(N, a, c), .557, 45)[0], (N, a, c)))
    bestA.sort(reverse=True)
    chk('Z10.SA family A sweep (13000): max = (414,58,130), runner (412,58,130)', len(bestA) == 13000 and bestA[0][1] == (414, 58, 130) and bestA[1][1] == (412, 58, 130),
        'top %s %.13f, %s %.13f  (%.0fs)' % (bestA[0][1], bestA[0][0], bestA[1][1], bestA[1][0], time.time() - tA))
    tB = time.time(); bestB = []
    for N in range(392, 417, 2):
        for a in range(24, 30):
            for b in range(54, 60):
                for c in range(74, 80):
                    for d in range(51, 56):
                        for e in range(68, 74):
                            bestB.append((kB_(famB(N, a, b, c, d, e), 3.422, 45)[0], (N, a, b, c, d, e)))
    bestB.sort(reverse=True)
    chk('Z10.SB family B sweep (84240): max = (404,26,57,77,53,71), runner (402,26,56,77,53,70)',
        len(bestB) == 84240 and bestB[0][1] == (404, 26, 57, 77, 53, 71) and bestB[1][1] == (402, 26, 56, 77, 53, 70),
        'top %s %.13f, %s %.13f  (%.0fs)' % (bestB[0][1], bestB[0][0], bestB[1][1], bestB[1][0], time.time() - tB))
    chk('Z10.SP sweep product < .00181293', bestB[0][0] * (bestA[0][0] + GAMMA) < .00181293, '%.12f' % (bestB[0][0] * (bestA[0][0] + GAMMA)))

npass = sum(1 for _, ok in RES if ok)
print('\nSUMMARY %d/%d PASS  (%s, %.1fs)' % (npass, len(RES), 'DRY' if DRY else 'FULL', time.time() - t0))
for nm, ok in RES:
    if not ok: print('  FAILED: ' + nm)
