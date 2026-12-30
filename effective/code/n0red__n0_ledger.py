# n0_ledger -- lower-N0 study with rho3 = .00055 (R109 Thm 1). Our own code; exact Decimal (prec 60) / Fraction.
# S1 terms that used the old rho3; S2 ledger margins as functions of T; S3 every T-dependent side condition:
#    exact margin f(T) (integer layout parameters) + uniform monotone lower bound g(T) (g <= f checked);
#    threshold = least T0' such that the condition holds for every T >= T0' (g-threshold, then exact downward scan).
# S4 tiers A/B/C; S5 values at T0 = 114400000 and at each tier threshold; S6 best exponent at fixed T0.
# --dry: short scan windows, fewer spot checks.
import sys, time, random
from decimal import Decimal as Dm, getcontext, ROUND_FLOOR, ROUND_CEILING
from fractions import Fraction as Fr
getcontext().prec = 60
DRY = '--dry' in sys.argv
WIN = 60 if DRY else 6000
t0 = time.time()
print('n0_ledger  mode=%s  window=%d' % ('DRY' if DRY else 'FULL', WIN))

LN2 = Dm(2).ln(); L = Dm(3).ln() / LN2; p = 1 / L
def lg(x): return Dm(x).ln() / LN2
h = -(p * lg(p) + (1 - p) * lg(1 - p)); z = lg(p / (1 - p))
def H2(x): x = Dm(x); return -(x * lg(x) + (1 - x) * lg(1 - x))
def d(s): return Dm(s)
def fd(f): return Dm(f.numerator) / Dm(f.denominator)
def ifloor(x): return int(Dm(x).to_integral_value(rounding=ROUND_FLOOR)) if not isinstance(x, Fr) else x.numerator // x.denominator
def iceil(x): return int(Dm(x).to_integral_value(rounding=ROUND_CEILING)) if not isinstance(x, Fr) else -((-x.numerator) // x.denominator)
PI = Dm('3.14159265358979323846264338327950288419716939937510582097494')
RHO2 = d('0.00000233'); R3OLD = d('0.0019321'); R3NEW = d('0.00055')
THETA = d('0.9488094'); T0 = 114400000
RES = []
def chk(name, ok, info=''):
    RES.append(bool(ok)); print(('PASS ' if ok else 'FAIL ') + name + (('  ' + info) if info else ''), flush=True)
def s(x, n=14): return str(x)[:n]

# ============================================================ S1 rho3 terms
print('\n== S1 terms using the ternary moment rate')
chk('S1.0 h, z, L match note/01 to 20 digits', abs(h - d('0.94995552718833063481')) < d('1e-20') and abs(z - d('0.77358395182831292807')) < d('1e-20')
    and abs(L - d('1.58496250072115618145')) < d('1e-20'))
def aIV(r, r3): return h - (1 - h) * r + (r3 * L * d('0.63241') + RHO2 * (r + d('0.04'))) / 4
rIV = d('0.032632')
a_old = aIV(rIV, R3OLD); a_new = aIV(rIV, R3NEW)
print('  ternary charge rho3*L*.63241/4: old %s  new %s' % (s(R3OLD * L * d('0.63241') / 4, 18), s(R3NEW * L * d('0.63241') / 4, 18)))
print('  alpha_IV old %s  new %s  drop %s' % (s(a_old, 16), s(a_new, 16), s(a_old - a_new, 12)))
chk('S1.1 alpha_IV(old) = .9488066765 (vr151 X1)', abs(a_old - d('0.9488066765')) < d('6e-11'), s(a_old, 16))
chk('S1.2 alpha_IV(new) = .9484603 (vr151 X2)', abs(a_new - d('0.9484603')) < d('6e-8'), s(a_new, 16))
# constant products, R107 Sec.9.4: pi^2*2*2*(c28*c29*(2*c17)^2)^(1/4)*32 ; c28 = D3 const, c29 = D2 const, c17 = mixed const
def cprod(c28, c29, c17): return PI ** 2 * 4 * (Dm(c28 * c29 * (2 * c17) ** 2)) ** (Dm(1) / 4) * 32
cp_old = cprod(3, 3, 9); cp_new = cprod(4, 3, 12); floorc = 14 * (1 - h)
print('  constant product old %s (lg %s), new %s (lg %s); floor cost 14(1-h) = %s bits' % (s(cp_old, 9), s(lg(cp_old), 7), s(cp_new, 9), s(lg(cp_new), 7), s(floorc, 7)))
chk('S1.3 constant products 9283.39 / 11518.89 (RA §5 X3)', abs(cp_old - d('9283.39')) < d('0.01') and abs(cp_new - d('11518.89')) < d('0.01'))
chk('S1.4 new product incl. floor: lg(11519)+.70 = %s > 14, < 15 -> honest recount prefactor 2^15 (2^14 recount fails with constant 4)' % s(lg(cp_new) + floorc, 8),
    14 < lg(cp_new) + floorc < 15)
chk('S1.4b old product incl. floor < 14 (the 2^14 recount held only with constant 3)', lg(cp_old) + floorc < 14, s(lg(cp_old) + floorc, 8))
kap = (1 - h) / 2 - RHO2 / 8
def anew(r3): return h - (1 - h) / 26 + r3 * L * d('0.63241') / 4 + RHO2 * (Dm(1) / 26 + d('0.072')) / 4 + kap * (Dm(1) / 26 - d('0.0131'))
def aI(r3): return h - (1 - h) / 26 + (r3 * L * d('0.63241') + RHO2 * (Dm(1) / 26 + d('0.04'))) / 4 + kap * (Dm(1) / 26 - d('0.0131'))
AN = anew(R3NEW); AI = aI(R3NEW); HD = H2('0.63241')
chk('S1.5 alpha_new (R109 (73)) already uses .00055 = .948803221734369', abs(AN - d('0.948803221734369')) < d('1e-15'), s(AN, 18))
chk('S1.6 alpha_I,II (R110 11.2) already uses .00055 = .948803203094', abs(AI - d('0.94880320309436920546')) < d('1e-19'), s(AI, 18))
print('  (for reference only, NOT in the chain) alpha_new with old rho3 would be %s' % s(anew(R3OLD), 16))
chk('S1.7 H2(.63241) = .948803640827858 (rho-free)', abs(HD - d('0.948803640827858')) < d('1e-15'), s(HD, 18))
chk('S1.8 rho3 > rho2 still (R107 (30) discards -(rho3-rho2)L(nA+nB))', R3NEW > RHO2)

# ============================================================ S2 ledger
print('\n== S2 ledger  M_i(T) = (theta - alpha_i)T - lg(prefactor_i);  need sum 2^-M_i < 1')
ALPH = {'disc': HD, 'IVold': a_old, 'IVnew': a_new, 'new': AN}
OUTW = {'disc': d('0.948803641'), 'IVold': d('0.948806677'), 'IVnew': d('0.9484604'), 'new': d('0.948803222')}
PREF = {'disc': (6, 3), 'IVold': (20, 10), 'IVnew': (20, 10), 'new': (80, 16)}
def M(key, T, th=THETA, outward=False, c_iv=None):
    a = OUTW[key] if outward else ALPH[key]; c, e = PREF[key]
    if c_iv is not None and key.startswith('IV'): c = c_iv
    return (th - a) * Dm(T) - c - e * lg(Dm(T) + 2)
def S(T, iv='IVnew', th=THETA, outward=False, c_iv=None):
    return sum(Dm(2) ** (-M(k, T, th, outward, c_iv)) for k in ('disc', iv, 'new'))
for T in (110000000, T0):
    print('  T=%d  M_disc %s  M_IV(old,2^20) %s  M_IV(new,2^20) %s  M_new %s' % (T, s(M('disc', T), 9), s(M('IVold', T), 9), s(M('IVnew', T), 9), s(M('new', T), 9)))
chk('S2.1 R109 outward ledger reproduced at T0: 572.52 / 23.81 / 198.45', abs(M('disc', T0, outward=True) - d('572.52')) < d('0.01')
    and abs(M('IVold', T0, outward=True) - d('23.81')) < d('0.01') and abs(M('new', T0, outward=True) - d('198.45')) < d('0.01'))
chk('S2.2 outward IV(old) at T0 = 23.816082 (vr151 X5 / RA §5); exact-alpha value printed', abs(M('IVold', T0, outward=True) - d('23.816082')) < d('1e-5'), 'outward %s exact %s' % (s(M('IVold', T0, outward=True), 12), s(M('IVold', T0), 12)))
def least_T(pred, lo, hi):   # pred monotone False..True on [lo, hi]
    assert not pred(lo) and pred(hi)
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if pred(mid): hi = mid
        else: lo = mid
    return hi
LED = {}
for lab, iv, outw, civ in (('ledger exact, IV new rho3, 2^20', 'IVnew', False, None), ('ledger R109-outward, IV new rho3, 2^20', 'IVnew', True, None),
                           ('ledger exact, IV OLD rho3, 2^20', 'IVold', False, None), ('ledger exact, IV OLD rho3, 2^14 recount', 'IVold', False, 14)):
    Tl = least_T(lambda T: S(T, iv, outward=outw, c_iv=civ) < 1, 10 ** 6, 3 * 10 ** 8)
    LED[lab] = Tl
    print('  %-44s least T with sum<1: %d   (sum at T %s; M_new %s, M_IV %s)' % (lab, Tl, s(S(Tl, iv, outward=outw, c_iv=civ), 8), s(M('new', Tl, outward=outw), 8), s(M(iv, Tl, outward=outw, c_iv=civ), 8)))
for k in ('disc', 'IVold', 'IVnew', 'new'):
    Tz = least_T(lambda T: M(k, T) > 0, 10 ** 5, 3 * 10 ** 8); print('  M_%s > 0 from T = %d' % (k, Tz))
# monotonicity of M_i beyond 4e6: dM/dT = (theta-a) - e/((T+2)ln2) > 0
chk('S2.3 every M_i increasing for T >= 1e7 (derivative > 0)', all((THETA - ALPH[k]) - PREF[k][1] / ((Dm(10 ** 7) + 2) * LN2) > 0 for k in ALPH))

# ============================================================ S3 conditions
def par(T):
    m = 14 * (T // 364); K = T + m; mIV = 14 * ifloor(Fr(32632, 1000000) * T / 14); KIV = T + mIV
    d0 = ifloor(Fr(131, 10000) * T); q0 = m - d0; b = iceil((d0 + 32) / L); l = ifloor(Fr(13, 100) * T)
    x1 = ifloor(K - Fr(782, 1000) * T); xe = iceil(K - Fr(84, 1000) * T); xs = iceil(K - Fr(79, 1000) * T)
    IVf = ifloor(KIV - Fr(745, 1000) * T); IVl = iceil(KIV - Fr(84, 1000) * T)
    return dict(T=T, m=m, K=K, mIV=mIV, KIV=KIV, d0=d0, q0=q0, b=b, l=l, x1=x1, xe=xe, xs=xs, IVf=IVf, IVl=IVl,
                XE=K - x1, XEp=KIV - IVf, XU=T - m + 1, B2=ifloor(Fr(84, 1000) * T) - mIV, DT=1000 * (T // 1000))
chk('S3.0 par(T0) = R110 §2 table', (lambda P: (P['m'], P['K'], P['mIV'], P['KIV'], P['d0'], P['q0'], P['b'], P['l'], P['x1'], P['xe'], P['xs'], P['IVf'], P['IVl'])
    == (4399990, 118799990, 3733100, 118133100, 1498640, 2901350, 945557, 14872000, 29339190, 109190390, 109762390, 32905100, 108523500))(par(T0)))
def D1000(X): return 1000 * (X // 1000)
DMIN_CERT = dict(U=10 ** 8, E=8 * 10 ** 7, Ep=8 * 10 ** 7, B=5 * 10 ** 6, C=28 * 10 ** 6)
DMIN_RE = dict(U=70 * 10 ** 6, E=55 * 10 ** 6, Ep=55 * 10 ** 6, B=35 * 10 ** 5, C=18 * 10 ** 6)   # re-certified by n0_t148 / n0_t149 / n0_t150
c15 = d('0.042') * L + d('0.0131') * (1 - p)
brk = Dm(1) / 26 + d('0.010') * L - d('0.000134') - (Dm(1) / 26 + d('0.0065')) * 26 / 25
# mixed (61'): R107 C tangent (.0376401, -.00839365) + R106 B tangent (.0373954, -.0022513): t+y >= RHS/(1-.0373954)
def v61m(T, c=1000): return (1 - d('0.032632') - d('0.00839365') - d('0.0022513') - Dm(c) / Dm(T)) / (1 - d('0.0373954'))
def coef12m(T): return d('0.0373954') * v61m(T) - d('0.0084650') - d('0.0022513')
T_ = lambda P: Dm(P['T'])
# (name, source, tiers, strict, f(P), g(T) or None)    tiers: 'A' as certified, 'B' re-certified floors, 'C' = B + mixed (61'), 'R' reference only
def floorconds(DM, tier, tier149):
    return [
     ('U direct: X=T >= Dmin_U=%d' % DM['U'], 'R106 Thm6 / R107 L6 left end / x_e; vr148 Dmin', tier, False, lambda P: Dm(P['T'] - DM['U']), lambda T: Dm(T - DM['U'])),
     ('U rescaled: X >= T-m+1 >= Dmin_U=%d' % DM['U'], 'R109 §1 F2 / R110 §8', tier, False, lambda P: Dm(P['XU'] - DM['U']), lambda T: Dm(T) * 25 / 26 + 1 - DM['U']),
     ('E at x1: X=K-x1 >= Dmin_E=%d' % DM['E'], 'R106 Thm7 via R109 Lemma 6 (left gate)', tier, False, lambda P: Dm(P['XE'] - DM['E']), lambda T: d('0.782') * T - DM['E']),
     ('E+ at IV first cut: X >= Dmin_E+=%d' % DM['Ep'], 'R107 Lemma 6 (right end, layout IV)', tier, False, lambda P: Dm(P['XEp'] - DM['Ep']), lambda T: d('0.745') * T - DM['Ep']),
     ('E in R106 Thm8: X=T-m >= Dmin_E=%d' % DM['E'], 'R106 Thm 8 (RA §2: checked in case used)', tier, False, lambda P: Dm(P['T'] - P['m'] - DM['E']), lambda T: Dm(T) * 25 / 26 - DM['E']),
     ('vr149/150 W4 DMIN_B=%d: B2 >= floor(.084T)-mIV' % DM['B'], 'vr149/vr150 W4 (r0+1)/D terms', tier149, False, lambda P: Dm(P['B2'] - DM['B']), lambda T: d('0.051368') * T - 1 - DM['B']),
     ('vr149/150 W4 DMIN_C=%d: c1 >= .255T-2' % DM['C'], 'vr149/vr150 W4 (r0+1)/D terms', tier149, False, lambda P: d('0.255') * T_(P) - 2 - DM['C'], lambda T: d('0.255') * T - 2 - DM['C']),
    ]
COND = floorconds(DMIN_CERT, 'Aa', 'A') + floorconds(DMIN_RE, 'BC', 'aBC') + [
 ('R106 Thm6 statement T >= 1.1e8 (literal)', 'R106 line 1073', 'R', False, lambda P: Dm(P['T'] - 110000000), None),
 ('U rescaled as stated: X >= 1.1e8-1000', 'R110 §8.1 (36)', 'R', False, lambda P: Dm(P['XU'] - 109999000), lambda T: Dm(T) * 25 / 26 + 1 - 109999000),
 # template side conditions
 ('U direct m/D < .03847', 'RA §2 D2', 'AaBC', True, lambda P: d('0.03847') * P['DT'] - P['m'], lambda T: d('0.03847') * (T - 999) - Dm(T) / 26),
 ('U direct (K-x)/D < .0843', 'RA §2 D2 (g not needed)', 'AaBC', True, lambda P: d('0.0843') * P['DT'] - ifloor(Fr(84, 1000) * P['T']), lambda T: d('0.0843') * (T - 999) - d('0.084') * T),
 ('U band low at IV last cut: p(x-1) >= .59D', 'RA §4 (s_x/D >= .59852)', 'AaBC', True, lambda P: p * (P['IVl'] - 1) - d('0.59') * P['DT'], lambda T: p * ((d('1.032632') - d('0.084')) * T - 15) - d('0.59') * T),
 ('U band high at x_e: px+.021T <= .6305D', 'RA §2 D2', 'AaBC', True, lambda P: d('0.6305') * P['DT'] - p * P['xe'] - d('0.021') * T_(P), lambda T: d('0.6305') * (T - 999) - p * ((1 + Dm(1) / 26 - d('0.084')) * T + 1) - d('0.021') * T),
 ('E m/D < .0494', 'RA §2 D3', 'AaBC', True, lambda P: d('0.0494') * D1000(P['XE']) - P['m'], lambda T: d('0.0494') * (d('0.782') * T - 999) - Dm(T) / 26),
 ('E band high .63241T <= .81D', 'RA §2 D3', 'AaBC', True, lambda P: d('0.81') * D1000(P['XE']) - d('0.63241') * T_(P), lambda T: d('0.81') * (d('0.782') * T - 999) - d('0.63241') * T),
 ('E band low p(T-1) >= .60D', 'RA §2 D3', 'AaBC', True, lambda P: p * (P['T'] - 1) - d('0.60') * D1000(P['XE']), None),
 ('E+ m_IV/D < .04705', 'RA §4', 'AaBC', True, lambda P: d('0.04705') * D1000(P['XEp']) - P['mIV'], lambda T: d('0.04705') * (d('0.745') * T - 999) - d('0.032632') * T),
 ('E+ band high .63241T <= .85D', 'RA §4', 'AaBC', True, lambda P: d('0.85') * D1000(P['XEp']) - d('0.63241') * T_(P), lambda T: d('0.85') * (d('0.745') * T - 999) - d('0.63241') * T),
 ('E Thm8 m/D < .0494 at X=T-m', 'RA §2 Thm 8', 'AaBC', True, lambda P: d('0.0494') * D1000(P['T'] - P['m']) - P['m'], lambda T: d('0.0494') * (Dm(T) * 25 / 26 - 999) - Dm(T) / 26),
 ('rescaled U (37a) (.03847-1/26)X-38.47', 'R110 §8.2', 'AaBC', True, lambda P: (d('0.03847') - Dm(1) / 26) * P['XU'] - d('38.47'), None),
 ('rescaled U (37b) .000434X-84.3', 'R110 §8.2', 'AaBC', True, lambda P: d('0.000434') * P['XU'] - d('84.3'), None),
 ('rescaled U band low', 'R110 §8.3', 'AaBC', True, lambda P: (p * (1 + Dm(1) / 26 - d('0.084')) - d('0.59')) * P['XU'] - 14 * p, None),
 ('rescaled U band high', 'R110 §8.3', 'AaBC', True, lambda P: d('0.6305') * (P['XU'] - 1000) - p * ((1 + Dm(1) / 26 - d('0.084')) * P['XU'] + 1) - d('0.010') * P['XU'], None),
 ('rescaled U numerator case 1: X/26-16-d0', 'R110 §8.5', 'AaBC', True, lambda P: Dm(P['XU']) / 26 - 16 - P['d0'], lambda T: (Dm(25) / 676 - d('0.0131')) * T - 16),
 ('rescaled U (41) .005T-L-4', 'R110 §8.5', 'AaBC', True, lambda P: d('0.005') * T_(P) - L - 4, None),
 ('rescaled U denominator case 1', 'R110 §8.6', 'AaBC', True, lambda P: (d('0.083866') * 25 / 26 - d('0.079')) * T_(P) - 1, None),
 ('rescaled U denominator case 2 (bracket .0074171634687)', 'R110 §8.6', 'AaBC', True, lambda P: brk * P['XU'] - 14 - L, None),
 # endpoints (53)-(54) and (11)
 ('R107 (54) C, chain form (R110 §5.2, B1<=1.0401T, 1585-bit rounding)', 'R110 lines 670-686', 'AaBC', True, lambda P: d('0.0001') * T_(P) - 1585 * d('1.0402') / (d('0.255') - 2 / T_(P)), None),
 ('R107 (54) C, printed ratio at t=.2549', 'R107 line 1719', 'R', True, lambda P: d('1.0402') - (d('1.0401') + 1 / T_(P)) / (1 - 1000 / (d('0.2549') * T_(P))), None),
 ('R107 (54) B, chain form (IV y>=.051368-1/T)', 'R110 lines 670-686', 'AaB', True, lambda P: d('0.00014') * T_(P) - 1000 * d('0.63255') / (d('0.051368') - 1 / T_(P)), None),
 ('R107 (54) B, printed ratio at y=.04989', 'R107 line 1725 / vr150 W3', 'R', True, lambda P: d('0.63255') - d('0.63241') / (1 - 1000 / (d('0.04989') * T_(P))), None),
 ('R106 (11) C, chain form', 'R110 lines 670-686', 'AaBC', True, lambda P: d('0.031') * T_(P) - 1585 * d('1.0711') / (d('0.255') - 2 / T_(P)), None),
 ('R106 (11) C, printed generic band t>=.0975, lambda<1.071T', 'vr149 W3 (not needed: chain t>=.255-2/T)', 'R', True, lambda P: d('1.0711') - (d('1.071') + 1 / T_(P)) / (1 - 1000 / (d('0.0975') * T_(P))), None),
 ('R106 (11) B, chain form', 'R110 lines 670-686', 'AaBC', True, lambda P: d('0.00079') * T_(P) - 1000 * d('0.6332') / (d('0.051368') - 1 / T_(P)), None),
 ('R106 (11) B, printed .0499T >= 3.17e6', 'RA §3', 'R', False, lambda P: d('0.0499') * T_(P) - d('3170000'), None),
 ('(53) t: .255-2/T > .2549', 'R110 §5.2 / RA §4', 'AaBC', True, lambda P: d('0.255') - 2 / T_(P) - d('0.2549'), None),
 ('(53) y: .051368-1/T > .04989', 'R110 §5.2 / RA §4', 'AaBC', True, lambda P: d('0.051368') - 1 / T_(P) - d('0.04989'), None),
 ('(61) IV: (1-.032632-.01071056-1000/T)/.9623599 > .99406', 'R107 (60)-(61)', 'AaB', True, lambda P: (1 - d('0.032632') - d('0.01071056') - 1000 / T_(P)) / d('0.9623599') - d('0.99406'), None),
 ("(61') mixed tangents: coef12' - .0262 > 0", 'new: R107 C + R106 B in (60)', 'C', True, lambda P: coef12m(P['T']) - d('0.0262'), None),
 ('(f) same-direction .00025697T-2034-L', 'R109 §13.1 / R110 (31)', 'AaB', True, lambda P: d('0.00025697') * T_(P) - 2034 - L, None),
 ("(f') same-direction with (61'): (coef12'-.0262)T-2034-L", 'new', 'C', True, lambda P: (coef12m(P['T']) - d('0.0262')) * T_(P) - 2034 - L, None),
 ('§14.2 tolerance .000256971324T-34-L minus c0=2000', 'R110 §14.2', 'AaB', True, lambda P: d('0.000256971324') * T_(P) - 34 - L - 2000, None),
 ('(e) .00025697T-2000', 'R110 (23)', 'AaB', True, lambda P: d('0.00025697') * T_(P) - 2000, None),
 ('(c) conservative .218T-3m-.0065T-3', 'R110 (14)', 'AaBC', True, lambda P: d('0.218') * T_(P) - 3 * P['m'] - d('0.0065') * T_(P) - 3, None),
 ('(c) IV height 1.0401T-(T+.0065T+mIV)', 'R110 (13)', 'AaBC', True, lambda P: d('1.0401') * T_(P) - (T_(P) + d('0.0065') * T_(P) + P['mIV']), None),
 ('(d) .084T-2m-2', 'R110 (16)', 'AaBC', True, lambda P: d('0.084') * T_(P) - 2 * P['m'] - 2, None),
 ('(f) independent l-3m-.0065T-2', 'R110 (28)', 'AaBC', True, lambda P: P['l'] - 3 * P['m'] - d('0.0065') * T_(P) - 2, None),
 ('(g) .218T-l-m-.021LT-3', 'R110 (33)', 'AaBC', True, lambda P: d('0.218') * T_(P) - P['l'] - P['m'] - d('0.021') * L * T_(P) - 3, None),
 ('(g) .218T-3m-.021LT-3', 'R110 (34)', 'AaBC', True, lambda P: d('0.218') * T_(P) - 3 * P['m'] - d('0.021') * L * T_(P) - 3, None),
 ('(i) Lb-d0-32 >= 0 (and < L)', 'R109 (53), R110 (48)', 'AaBC', False, lambda P: (L * P['b'] - P['d0'] - 32) if L * P['b'] - P['d0'] < 32 + L else Dm(-1), None),
 ('(26) .0065T-(1-p)(.0131T+32+L)', 'R110 (26)', 'AaBC', True, lambda P: d('0.0065') * T_(P) - (1 - p) * (d('0.0131') * T_(P) + 32 + L), None),
 ('(71) .072T-(.071403T+(1-p)(32+L)+3)', 'R109 (71)', 'AaBC', True, lambda P: d('0.072') * T_(P) - (c15 * T_(P) + (1 - p) * (32 + L) + 3), None),
 ('.04 allowance (.04-.0065-.021L)T-2', 'R110 (58) / R107 (31)', 'AaBC', True, lambda P: (d('0.04') - d('0.0065') - d('0.021') * L) * T_(P) - 2, None),
 ('R109 §2 left common .096115T-3', 'R109 Lemma 5', 'AaBC', True, lambda P: d('0.096115') * T_(P) - 3, None),
 ('R109 §2 right common T-x_max-m-1', 'R109 Lemma 5', 'AaBC', True, lambda P: T_(P) - P['xe'] - P['m'] - 1, None),
 ('R109 §13.1 L0 indep .008115T-3', 'R109 Thm 7', 'AaBC', True, lambda P: d('0.008115') * T_(P) - 3, None),
 ("R109 §13.2 A' indep .016254T-3", 'R109 Thm 7', 'AaBC', True, lambda P: d('0.016254') * T_(P) - 3, None),
 ('R109 §1 F2 case 1 .00164T-1', 'R109 audit §1', 'AaBC', True, lambda P: d('0.00164') * T_(P) - 1, None),
 ('W2 block B\' longer than m: T-x*-m', 'R109 §11', 'AaBC', True, lambda P: Dm(P['T'] - P['xs'] - P['m']), None),
 ('W2 u <= Lb+1 < m', 'R109 §11', 'AaBC', True, lambda P: P['m'] - (L * P['b'] + 1), None),
 ('IV W_B > m_IV: .084T-2mIV-1 (Lemma 2 collinearity)', 'RA §5', 'AaBC', True, lambda P: d('0.084') * T_(P) - 2 * P['mIV'] - 1, None),
 ('IV first cut > m (link (c))', 'R110 §4.3', 'AaBC', True, lambda P: Dm(P['IVf'] - P['m']), None),
 ('x1 < x_e (alternative I cut range)', 'R109', 'AaBC', True, lambda P: Dm(P['xe'] - P['x1']), None),
]
print('\n== S3 conditions: %d' % len(COND))
# spot check g <= f
rng = random.Random(1)
bad = 0
for (nm, src, tiers, strict, f, g) in COND:
    if g is None: continue
    for _ in range(20 if DRY else 300):
        T = rng.randrange(5 * 10 ** 7, 2 * 10 ** 8)
        if g(T) > f(par(T)) + d('1e-30'): bad += 1; print('   g>f', nm, T)
chk('S3.1 uniform bounds g <= exact f on random T in [5e7,2e8]', bad == 0, 'violations %d' % bad)
def ok(v, strict): return v > 0 if strict else v >= 0
def thresh(f, g, strict):
    gg = g if g is not None else (lambda T: f(par(T)))
    if ok(gg(10 ** 6), strict): Tg = 10 ** 6
    else: Tg = least_T(lambda T: ok(gg(T), strict), 10 ** 6, 10 ** 9)
    # g monotone: verify on a coarse grid above Tg
    for T in [Tg + k * 997 for k in range(0, 50)] + [int(Tg * (1 + k / 100)) for k in range(1, 100)]:
        if not ok(gg(T), strict): return None, 'g not monotone near %d' % T
    T = Tg - 1; n = 0
    while T >= 10 ** 6 and n < WIN and ok(f(par(T)), strict): T -= 1; n += 1
    if n >= WIN or T < 10 ** 6: return Tg - n, 'exact threshold <= this (window %d exhausted)' % WIN
    # also check exact f on [Tg, Tg+WIN]
    for T2 in range(Tg, Tg + min(WIN, 2000)):
        if not ok(f(par(T2)), strict): return None, 'exact f fails at %d above g-threshold' % T2
    return T + 1, 'exact'
TH = {}
for i, (nm, src, tiers, strict, f, g) in enumerate(COND):
    Tt, how = thresh(f, g, strict)
    TH[i] = Tt
    print('  [%s] %-70s thr %-11s (%s)  f(T0)=%s' % (tiers, nm[:70], Tt, how, s(f(par(T0)), 12)), flush=True)
chk('S3.2 every threshold determined', all(v is not None for v in TH.values()))

# ============================================================ S4 tiers
print('\n== S4 tiers (exponent .9488094 unchanged; ledger = exact, IV new rho3, prefactor 2^20(T+2)^10)')
TLED = LED['ledger exact, IV new rho3, 2^20']
TIER = {}
for tier in 'AaBC':
    idx = [i for i, c in enumerate(COND) if tier in c[2]]
    Tt = max([TLED] + [TH[i] for i in idx]); TIER[tier] = Tt
    binder = max(idx, key=lambda i: TH[i])
    print('  Tier %s: T0\' = %d   binding: %s (thr %d); ledger thr %d' % (tier, Tt, COND[binder][0] if TH[binder] >= TLED else 'LEDGER sum<1', TH[binder], TLED))
    P = par(Tt)
    allok = all(ok(COND[i][4](P), COND[i][3]) for i in idx) and S(Tt) < 1
    chk('S4.%s all tier-%s conditions and the ledger hold at T0\'=%d' % (tier, tier, Tt), allok)
    # second-least margins (normalized): print the five smallest threshold values
    order = sorted(idx, key=lambda i: -TH[i])[:6]
    for i in order: print('      next: %-66s thr %d  margin at T0\' %s' % (COND[i][0][:66], TH[i], s(COND[i][4](P), 12)))
    print('      ledger at T0\': M_disc %s  M_IV(new) %s  M_new %s  sum %s' % (s(M('disc', Tt), 9), s(M('IVnew', Tt), 10), s(M('new', Tt), 9), s(S(Tt), 9)))
    print('      layout parameters: m %d mIV %d XU %d XE %d XE+ %d B2min %d c1min %s' % (P['m'], P['mIV'], P['XU'], P['XE'], P['XEp'], P['B2'], s(d('0.255') * Tt - 2, 12)))
# reference conditions at tier thresholds
print('\n  reference-only (literal statements, not needed by the chain):')
for i, c in enumerate(COND):
    if c[2] == 'R': print('    %-66s thr %s; at A %s; at C %s' % (c[0][:66], TH[i], s(c[4](par(TIER['A'])), 12), s(c[4](par(TIER['C'])), 12)))
print("  (61') value at T0: %s, coef12' %s; at tier C: %s" % (s(v61m(T0), 12), s(coef12m(T0), 14), s(v61m(TIER['C']), 12)))

# ============================================================ S5 margin table
print('\n== S5 margin table (bits unless ratio) at T0 and the tiers')
COLS = [('T0', T0), ('A0', TIER['A']), ('A1', TIER['a']), ('B', TIER['B']), ('C', TIER['C'])]
print('  %-70s %s' % ('condition', '  '.join('%14s' % c for c, _ in COLS)))
print('  %-70s %s' % ('ledger M_disc', '  '.join('%14s' % s(M('disc', T), 12) for _, T in COLS)))
print('  %-70s %s' % ('ledger M_IV (old rho3, 2^20)', '  '.join('%14s' % s(M('IVold', T), 12) for _, T in COLS)))
print('  %-70s %s' % ('ledger M_IV (new rho3, 2^20)', '  '.join('%14s' % s(M('IVnew', T), 12) for _, T in COLS)))
print('  %-70s %s' % ('ledger M_IV (new rho3, 2^15 recount)', '  '.join('%14s' % s(M('IVnew', T, c_iv=15), 12) for _, T in COLS)))
print('  %-70s %s' % ('ledger M_new (alts I-III)', '  '.join('%14s' % s(M('new', T), 12) for _, T in COLS)))
print('  %-70s %s' % ('ledger sum 2^-M', '  '.join('%14s' % ('%.4e' % float(S(T))) for _, T in COLS)))
for i, c in enumerate(COND):
    print('  [%-3s] %-64s %s' % (c[2], c[0][:64], '  '.join('%14s' % s(c[4](par(T)), 12) for _, T in COLS)))

# ============================================================ S6 best exponent at fixed T0
print('\n== S6 best exponent at T0 = %d (sum 2^-M < 1)' % T0)
lo, hi = d('0.9488'), d('0.9489')
for _ in range(200):
    mid = (lo + hi) / 2
    if S(T0, th=mid) < 1: hi = mid
    else: lo = mid
print('  least theta with sum<1: %s' % s(hi, 16))
for k in ('disc', 'IVnew', 'new'):
    c, e = PREF[k]; print('  theta needed by %-6s alone: %s' % (k, s(ALPH[k] + (c + e * lg(Dm(T0) + 2)) / T0, 16)))
th7 = Dm(iceil(hi * 10 ** 7)) / 10 ** 7
print('  7-digit exponent: %s -> margins M_disc %s M_IV %s M_new %s sum %s' % (th7, s(M('disc', T0, th7), 9), s(M('IVnew', T0, th7), 10), s(M('new', T0, th7), 9), s(S(T0, th=th7), 9)))
chk('S6.1 the 7-digit exponent works at T0', S(T0, th=th7) < 1)
# alternatives I-III alone with old IV (to show what binds before the lever)
lo, hi = d('0.9488'), d('0.9489')
for _ in range(200):
    mid = (lo + hi) / 2
    if S(T0, iv='IVold', th=mid) < 1: hi = mid
    else: lo = mid
print('  (for comparison, with OLD layout IV: least theta %s)' % s(hi, 16))

print('\nSUMMARY %d/%d PASS  (%s, %.1fs)' % (sum(RES), len(RES), 'DRY' if DRY else 'FULL', time.time() - t0))
