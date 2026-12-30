# n0ext_conds -- how low can T0 go with the recounted I-III prefactor, extended sweep and lowered template floors.
# Our own code only. Ledger functions copied verbatim from recount74.py (sha256 f036e5af...); conditions from vr158 / vr157 / vr157b
# plus the extra T-dependent items found by reading R106 Sec.11-13, R107 Sec.11 + (53)-(54), R110 Sec.5.2 + Sec.8.
# Every condition has an EXACT form (with the floors m, m_IV, d0, l, B2) and a CONTINUOUS lower bound that is monotone increasing in T.
# Rigorous T0 = least T at which every continuous bound and the clean (monotone) ledger line hold; then all T >= T0 hold.
# Floors (certified in n0ext runs): U 4e7, E 3e7, E+ 3e7 (t148_floorsA), B 1e4, C 1e4 (t149_low/t150_low); template-U sweep X >= 44,000,000.
import sys, time
import mpmath as mp
DRY = '--dry' in sys.argv
mp.mp.dps = 30 if DRY else 40
t0 = time.time()
RES = []
def chk(name, ok, info=''):
    RES.append(bool(ok)); print(('PASS ' if ok else 'FAIL ') + name + (('  ' + info) if info else ''), flush=True)
def arg(k, d):
    for a in sys.argv[1:]:
        if a.startswith('--' + k + '='): return a.split('=', 1)[1]
    return d
FL = dict(U=float(arg('U', '4e7')), E=float(arg('E', '3e7')), Ep=float(arg('Ep', '3e7')), B=float(arg('B', '1e4')), C=float(arg('C', '1e4')))
SWEEP_LO = int(float(arg('sweeplo', '44000000')))
TMIN = int(float(arg('tmin', '46000000')))        # clean-form validity floor
AUDITED = 80987222                                # tier C (audited, R109 prefactor, old floors) holds for T >= this
print('n0ext_conds  mode=%s  dps=%d  floors %s  sweep X >= %d  clean-form Tmin %d' % ('DRY' if DRY else 'FULL', mp.mp.dps, FL, SWEEP_LO, TMIN))
F = mp.mpf; L = mp.log(3, 2); p = 1/L; PI = mp.pi
H2 = lambda u: -(u*mp.log(u, 2) + (1-u)*mp.log(1-u, 2))
lg2 = lambda x: mp.log(x, 2)
h = H2(p); z = lg2(p/(1-p)); GOAL0 = F('.9488094'); rho2 = F('.00000233'); rho3 = F('.00055')
kappa = (1-h)/2 - rho2/8
aIV = h - (1-h)*F('.032632') + (rho3*L*F('.63241') + rho2*(F('.032632') + F('.04')))/4
aDISC = H2(F('.63241')); aNEW_out = F('.948803222')
FLOOR = 14*(1-h) + 1
# ---------------- copied from recount74.py (unchanged) ----------------
def m_of(T): return 14*(T // 364)
def mIV_of(T): return 14*((32632*T // 1000000) // 14)
def d0_of(T): return (131*T) // 10000
def l_of(T): return (13*T) // 100
def ceil_div(a, b): return -((-a) // b)
def geom(T):
    m = m_of(T); K = T + m; d0 = d0_of(T); b = int(mp.ceil((d0 + 32)/L)); l = l_of(T)
    xs = ceil_div(1000*K - 79*T, 1000); xe = ceil_div(1000*K - 84*T, 1000); xlo = (1000*K - 782*T) // 1000
    return m, K, d0, b, l, xs, xe, xlo
def sum_cuts(T, m, xlo, xhi):
    a = 1 - m; c = T + 1
    S1 = lambda n: n*(n+1)//2; S2 = lambda n: n*(n+1)*(2*n+1)//6
    sx = S1(xhi) - S1(xlo-1); sxx = S2(xhi) - S2(xlo-1); n = xhi - xlo + 1
    return -sxx + (c - a)*sx + a*c*n
def factors(T):
    TT = F(T); m, K, d0, b, l, xs, xe, xlo = geom(T)
    rT = p*((F('.63241')*L - 1)*TT + 1) + 1
    rK = F('.63241')*TT + m - p*(K - 1) + 1
    r021 = F('.021')*TT + p + 1
    rm = p*(F('.0065')*TT + 1) + 1
    au = (L - 1)*b
    III = [('u', (L - 1)*b + 2), ('L0pos', F(l - b + 1)), ('L0cnt', p*(au + 1) + 1),
           ('s_l', r021), ('s_x*', r021), ('Apos', F(xs - l + 1)), ('Acnt', r021),
           ('Bpos', F(T - xs + 1)), ('Bcnt', rT), ('s_T', rT), ('s_K', rK), ('t1', rK), ('t2', rK)]
    I = [('cuts', F(sum_cuts(T, m, xlo, xe))), ('s_m', rm), ('s_x', r021), ('s_T', rT), ('s_K', rK),
         ('Acnt', rm), ('Bcnt', rT), ('t1', rK), ('t2', rK)]
    II = [('pos', F((xe - m + 1)*(T - xe + 1)))] + I[1:]
    return dict(III=III, I=I, II=II), dict(m=m, K=K, d0=d0, b=b, l=l, xs=xs, xe=xe, xlo=xlo)
def consts(T):
    TT = F(T)
    base = PI**2 * 2**(z/L) * 3**F('.5')
    cIII = base * 4**F('.25') * (12*(1 + 8*PI*TT))**F('.75')
    cI = base * (4*(2 + 8*PI*TT))**F('.25') * (12*(1 + 8*PI*TT))**F('.5')
    return cIII, cI
def prefactor(T):
    fac, g = factors(T); cIII, cI = consts(T)
    N = {k: mp.fprod([v for _, v in fac[k]]) for k in fac}
    P = 2**FLOOR * (cIII*N['III'] + cI*(N['I'] + N['II']))
    lgPert = lg2(N['III']) + lg2(PI**2 * 2**(z/L) * 4*PI*(L*g['b'] + 1)) + (h - 1)*g['K'] + g['m'] - 4
    return P, lgPert
# ---------------- clean form 2^A (T+2)^13.75 for T >= TMIN (recount74 Sec.2 with Tmin = TMIN) ----------------
q = 1 - p
lin = dict(u=(F('.0131')*q, 32*q + L + 1), L0pos=(F('.13'), F(0)), L0cnt=(F('.0131')*p*q, 32*p*q + 2), r021=(F('.021'), p + 1),
    Apos=(1 + F(1)/26 - F('.209'), F(3)), Bpos=(F('.079') - F(1)/26, F(15)), rT=(F('.63241') - p, p + 1),
    rK=(F('.63241') - p + q/26, p + 1), rm=(F('.0065')*p, p + 1), ncut=(F('.698'), F(3)), xpos=(F('.916'), F(2)),
    Ipos=(F('.782') - F(1)/26, F(16)), IIpos=(F('.084') - F(1)/26, F(15)))
cc = {k: a + b_/TMIN for k, (a, b_) in lin.items()}
cN3 = cc['u']*cc['L0pos']*cc['L0cnt']*cc['r021']**3*cc['Apos']*cc['Bpos']*cc['rT']**2*cc['rK']**3
cN1 = cc['ncut']*cc['xpos']*cc['Ipos']*cc['rm']**2*cc['r021']*cc['rT']**2*cc['rK']**3
cN2 = cc['xpos']*cc['IIpos']*cc['rm']**2*cc['r021']*cc['rT']**2*cc['rK']**3
base = PI**2 * 2**(z/L) * 3**F('.5')
c3 = base*4**F('.25')*(96*PI)**F('.75'); c1_ = base*(32*PI)**F('.25')*(96*PI)**F('.5')
tmin = F(TMIN) + 2
A_clean = lg2(2**FLOOR*(c3*cN3 + c1_*(cN1/tmin**2 + cN2/tmin**3)))
A_up = mp.ceil(A_clean*1000)/1000
print('clean form for T >= %d: P(T) <= 2^%s (T+2)^13.75 ; used A = %s' % (TMIN, mp.nstr(A_clean, 9), mp.nstr(A_up, 8)))
clean = lambda T: A_up + F('13.75')*lg2(F(T) + 2)
# ---------------- ledger ----------------
def ledger(T, mode):
    TT = F(T)
    Md = (GOAL0 - aDISC)*TT - lg2(64*(TT + 2)**3)
    Mi = (GOAL0 - aIV)*TT - (20 + 10*lg2(TT + 2))
    if mode == 'r109':
        Mn = (GOAL0 - aNEW_out)*TT - (80 + 16*lg2(TT + 2)); Mp = F(10)**9
    else:
        P, lgPert = prefactor(T)
        Mn = (GOAL0 - aNEW_out)*TT - (lg2(P) if mode == 'exact' else clean(T)); Mp = GOAL0*TT - lgPert
    return dict(Md=Md, Mi=Mi, Mn=Mn, Mp=Mp, U=1 - (2**(-Md) + 2**(-Mi) + 2**(-Mn) + 2**(-Mp)))
# ---------------- conditions: name -> (exact(T), continuous monotone lower bound(T)) ----------------
def B2_of(T): return (84*T // 1000) - mIV_of(T)
B2c = lambda T: F('.051368')*T - 1                      # floor(.084T) - m_IV >= .084T - 1 - .032632T
c1c = lambda T: F('.255')*T - 2
def s1(T): return (1 - F('.032632') - (F('.00839365') + F('.0022513')) - 1000/F(T))/max(1 - F('.0376401'), 1 - F('.0373954'))
def coef(T): return F('.0373954')*s1(T) - F('.0107163')
Xc = lambda T: F(25)*T/26                                # X = T - m (+1) >= 25T/26
CON = {}
def add(name, ex, co=None): CON[name] = (ex, co if co is not None else ex)
# tier-C specific (vr158)
add("E1' R106 B endpoint (B2>=801,519)", lambda T: F(T)*(F('.00079')*B2_of(T) - F('633.2')), lambda T: F(T)*(F('.00079')*B2c(T) - F('633.2')))
add('E2 R107 (54) C endpoint', lambda T: F('1.0402')*T*(c1c(T) - 1000) - (F('1.0401')*T + 1)*c1c(T))
add("(61') s' > 0", lambda T: s1(T))
add("(e') (coef)T - 2000 - 2 d0", lambda T: coef(T)*T - 2000 - 2*d0_of(T), lambda T: (coef(T) - F('.0262'))*T - 2000)
add("(f') same - 34 - L", lambda T: coef(T)*T - 2000 - 2*d0_of(T) - 34 - L, lambda T: (coef(T) - F('.0262'))*T - 2034 - L)
add('B band .6332/y <= 13', lambda T: 13 - F('.6332')*T/B2_of(T), lambda T: 13 - F('.6332')*T/B2c(T))
# template floors (certified Dmin) and sweep coverage
add('floor U rescaled D=1000floor((T-m+1)/1000) >= DminU', lambda T: 1000*((T - m_of(T) + 1)//1000) - F(FL['U']), lambda T: Xc(T) + 1 - 999 - F(FL['U']))
add('floor U direct D=1000floor(T/1000) >= DminU', lambda T: 1000*(T//1000) - F(FL['U']), lambda T: F(T) - 999 - F(FL['U']))
add('U rescaled X=T-m+1 inside swept range', lambda T: (T - m_of(T) + 1) - SWEEP_LO, lambda T: Xc(T) + 1 - SWEEP_LO)
add('floor E (.782T) >= DminE', lambda T: 1000*((782*T // 1000)//1000) - F(FL['E']), lambda T: F('.782')*T - 1000 - F(FL['E']))
add('floor E Thm 8 (X=T-m) >= DminE', lambda T: 1000*((T - m_of(T))//1000) - F(FL['E']), lambda T: Xc(T) - 1000 - F(FL['E']))
add('floor E+ (.745T) >= DminE+', lambda T: 1000*((745*T // 1000)//1000) - F(FL['Ep']), lambda T: F('.745')*T - 1000 - F(FL['Ep']))
add('B tangent floor B2-999 >= DminB', lambda T: B2_of(T) - 999 - F(FL['B']), lambda T: B2c(T) - 999 - F(FL['B']))
add('C tangent floor (trits) c1/L-999 >= DminC', lambda T: c1c(T)/L - 999 - F(FL['C']))
# R110 links (vr157b) and vr158 linear set
add('(c) IV height', lambda T: F('1.0401')*T - (T + F('.0065')*T + mIV_of(T)), lambda T: (F('1.0401') - 1 - F('.0065') - F('.032632'))*T)
add('(c) direction', lambda T: F('.218')*T - m_of(T) - F('.0065')*T - d0_of(T) - mIV_of(T) - 3,
    lambda T: (F('.218') - F(1)/26 - F('.0065') - F('.0131') - F('.032632'))*T - 3)
add('(c) conservative', lambda T: F('.218')*T - 3*m_of(T) - F('.0065')*T - 3, lambda T: (F('.218') - F(3)/26 - F('.0065'))*T - 3)
add('(d)', lambda T: F('.084')*T - 2*m_of(T) - 2, lambda T: (F('.084') - F(2)/26)*T - 2)
add('(e) tier-B form .00025697T-2000', lambda T: F('.00025697')*T - 2000)
add('(f) tier-B form', lambda T: F('.00025697')*T - 2034 - L)
add('(f) independent', lambda T: l_of(T) - 3*m_of(T) - F('.0065')*T - 2, lambda T: (F('.13') - F(3)/26 - F('.0065'))*T - 3)
add('(g)', lambda T: F('.218')*T - l_of(T) - m_of(T) - F('.021')*L*T - 3, lambda T: (F('.218') - F('.13') - F(1)/26 - F('.021')*L)*T - 3)
add('(g) conservative', lambda T: F('.218')*T - 3*m_of(T) - F('.021')*L*T - 3, lambda T: (F('.218') - F(3)/26 - F('.021')*L)*T - 3)
add('S5.2 C', lambda T: F('.031')*T - 1585*F('1.0711')/(F('.255') - F(2)/T))
add('S5.2 B', lambda T: F('.00079')*T - 1000*F('.6332')/(F('.051368') - F(1)/T))
add('(37a) at X=T-m', lambda T: (F('.03847') - F(1)/26)*(T - m_of(T)) - F('38.47'), lambda T: (F('.03847') - F(1)/26)*Xc(T) - F('38.47'))
add('S8.2 .0843(X-1000)-.083866X at X=T-m', lambda T: F('.000434')*(T - m_of(T)) - F('84.3'), lambda T: F('.000434')*Xc(T) - F('84.3'))
add('S8.3 lower band [p(1+1/26-.084)-.59]X-14p', lambda T: (p*(1 + F(1)/26 - F('.084')) - F('.59'))*(T - m_of(T)) - 14*p,
    lambda T: (p*(1 + F(1)/26 - F('.084')) - F('.59'))*Xc(T) - 14*p)
add('S8.3 upper band .6305(X-1000)-p((1+1/26-.084)X+1)-.010X', lambda T: (F('.6305') - p*(1 + F(1)/26 - F('.084')) - F('.010'))*(T - m_of(T)) - F('630.5') - p,
    lambda T: (F('.6305') - p*(1 + F(1)/26 - F('.084')) - F('.010'))*Xc(T) - F('630.5') - p)
add('S8.5 X/26-16-d0 at X=T-m', lambda T: F(T - m_of(T))/26 - 16 - d0_of(T), lambda T: Xc(T)/26 - 16 - F('.0131')*T)
add('S8.5 (41) .005T-L-4', lambda T: F('.005')*T - L - 4)
add('S8.6 a', lambda T: (F('.083866')*25/26 - F('.079'))*T - 1)
add('S8.6 b .0074171634687X-14-L', lambda T: F('.0074171634687')*(T - m_of(T)) - 14 - L, lambda T: F('.0074171634687')*Xc(T) - 14 - L)
add('(26)', lambda T: F('.0065')*T - (1-p)*(F('.0131')*T + 32 + L))
add('S11 .04 allowance', lambda T: (F('.04') - F('.0065') - F('.021')*L)*T - 2)
add('(71)', lambda T: F('.072')*T - (F('.042')*L + F('.0131')*(1-p))*T - (1-p)*(32 + L) - 3)
add('IV W_B > m_IV', lambda T: (84*T // 1000) - 2*mIV_of(T) - 1, lambda T: (F('.084') - 2*F('.032632'))*T - 2)
# template ratio / band conditions (R106 Thm 6-8, R107 Lemma 6), each increasing in T
add('E5 U m/D (D>T-1000)', lambda T: F('.03847') - (F(T)/26)/(T - 1000))
add('E5 U (K-x-g)/D', lambda T: F('.0843') - F('.084')*T/(T - 1000))
add('E5 U beta upper (Thm 6)', lambda T: F('.6305') - (p*(F('.9659')*T + 14) + F('.021')*T)/(T - 1000))
add('E5 U beta lower (Thm 6, r>=.0341)', lambda T: p*(F('.9501') - F(15)/T) - F('.59'))
add('R107 L6 latest cut beta lower (IV, x>=(1.032632-.084)T-14)', lambda T: p*(F('.948632') - F(15)/T) - F('.59'))
add('R107 L6 latest cut beta upper', lambda T: F('.6305') - (p*(F('.9501')*T + 1) + F('.021')*T)/(T - 1000))
add('E5 E m/D', lambda T: F('.0494') - (F(T)/26)/(F('.782')*T - 1000))
add('E5 E beta', lambda T: F('.81') - F('.63241')*T/(F('.782')*T - 1000))
add('E5 E/E+ beta lower .60 (s_T>=p(T-1), D<=T)', lambda T: p*(T - 1)/F(T) - F('.60'))
add('E5 E+ m/D (m<=.0341T)', lambda T: F('.04705') - F('.0341')*T/(F('.745')*T - 1000))
add('E5 E+ beta', lambda T: F('.85') - F('.63241')*T/(F('.745')*T - 1000))
add('Thm 8 E m/D at X=T-m', lambda T: F('.0494') - (F(T)/26)/(Xc(T) - 1000))
add('Thm 8 E beta at X=T-m', lambda T: F('.81') - F('.63241')*T/(Xc(T) - 1000))
add('R107 (53)/R110 (17) t: .255-2/T > .2549', lambda T: F('.255') - F(2)/T - F('.2549'))
add('R107 (53)/R110 (17) y: .051368-1/T > .04989', lambda T: F('.051368') - F(1)/T - F('.04989'))
add('used bands in allowance bands (C 1.0402/.2549<=4.21, B .6332/.04989<=13)', lambda T: min(F('4.21') - F('1.0402')/F('.2549'), 13 - F('.6332')/F('.04989')))
# not in the chain (record their own thresholds only)
INFO = {
 'R107 (54) B, tier-B form (replaced by E1\' in tier C)': lambda T: F('.63255')*T*(B2_of(T) - 1000) - F('.63241')*T*B2_of(T),
 'R107 (61) row I (R107 layout I, not in chain)': lambda T: (1 - F('.0341') + F('.000290') - F('.01071056') - 1000/F(T))/F('.9623599') - F('.99284'),
 'R107 (61) row II': lambda T: (1 - F('.03392') + F('.000250') - F('.01071056') - 1000/F(T))/F('.9623599') - F('.99298'),
 'R107 (61) row III': lambda T: (1 - F('.03265') + F('.000001') - F('.01071056') - 1000/F(T))/F('.9623599') - F('.99404'),
 'R107 (12) .99230 (N-R107-d: do not use)': lambda T: (F('.9659') + F('.000010') - F('.0107163') + F('.2549')*F('.0000321') - 1000/F(T))/F('.9626046') - F('.99230'),
 'R106 own C endpoint at t=.0975, B1<=1.071T+1 (vr149 W3)': lambda T: F('1.0711')*(F('.0975')*T - 1000) - F('.0975')*(F('1.071')*T + 1),
 'R107 ratio bound 1.040138 (intermediate)': lambda T: F('1.040138') - (F('1.0401') + F(1)/T)/(1 - 1000/(F('.2549')*T)),
 'R107 ratio bound .632526 (intermediate)': lambda T: F('.632526') - F('.63241')/(1 - 1000/(F('.04989')*T)),
}
def ledger_ok(T, mode):
    g = ledger(T, mode); return all(v > 0 for v in g.values())
def cont_ok(T): return all(co(T) > 0 for ex, co in CON.values())
def exact_ok(T): return all(ex(T) > 0 for ex, co in CON.values())
def least(pred, lo, hi):           # pred monotone false..true on [lo, hi]
    assert pred(hi) and not pred(lo)
    while hi - lo > 1:
        mid = (lo + hi)//2
        if pred(mid): hi = mid
        else: lo = mid
    return hi
HI = 80987222
# ---------------- 0. clean form validity on sample heights ----------------
import random
random.seed(74)
samp = [TMIN, TMIN + 1, 46225100, 47000000, 50000000, 55000000, 60000000, 65000000, 70000000, 75000000, 80911989, 82000000, 90000000, 114400000, 10**9, 10**10, 10**11]
samp += [random.randrange(TMIN, 81000000) for _ in range(40 if DRY else 400)]
worst = max(lg2(prefactor(T)[0]) - clean(T) for T in samp)
chk('exact recount <= 2^%s (T+2)^13.75 on %d heights in [%d, 1e11]' % (mp.nstr(A_up, 8), len(samp), TMIN), worst < 0, 'max(lg exact - lg clean) = %s' % mp.nstr(worst, 6))
# ---------------- 1. per-condition own thresholds (continuous bound) and margins ----------------
print('\n== own thresholds (least T with the continuous monotone bound > 0; exact form checked at that T and above in the scans)')
thr = {}
for k, (ex, co) in CON.items():
    lo = 100000                     # thresholds below 1e5 are reported as 100000 (denominators like T-1000 vanish near 1e3)
    if co(lo) > 0: thr[k] = lo
    else: thr[k] = least(lambda T: co(T) > 0, lo, HI) if co(HI) > 0 else None
print('  (listed in decreasing threshold)')
for k in sorted(CON, key=lambda k: -(thr[k] or 10**12)):
    print('  %-78s %s' % (k, thr[k]))
for k, f in INFO.items():
    t_ = least(lambda T: f(T) > 0, 10**4, 10**9) if f(10**9) > 0 and f(10**4) <= 0 else ('<=1e4' if f(10**4) > 0 else 'fails at 1e9')
    print('  INFO (not a tier-C condition) %-62s threshold %s' % (k, t_))
# ---------------- 2. least T0 ----------------
print('\n== least T0')
Tl_clean = least(lambda T: ledger_ok(T, 'clean'), TMIN - 1, HI) if not ledger_ok(TMIN, 'clean') else TMIN
Tc = max(v for v in thr.values() if v is not None)
T0 = max(Tl_clean, Tc)
chk('every continuous condition holds at T0 and is monotone (own thresholds <= T0)', all(v is not None and v <= T0 for v in thr.values()))
chk('rigorous T0 (clean ledger line + continuous bounds) = %d; ledger-clean threshold %d, largest other threshold %d (%s)' % (
    T0, Tl_clean, Tc, max(thr, key=lambda k: thr[k] or 0)), T0 >= TMIN, 'clean-form Tmin %d' % TMIN)
g = ledger(T0, 'clean'); g1 = ledger(T0 - 1, 'clean')
print('   at T0: discards %s, IV %s, I-III(clean) %s, perturbation %s bits; 1-sum %s ; at T0-1: I-III(clean) %s' % (
    mp.nstr(g['Md'], 7), mp.nstr(g['Mi'], 7), mp.nstr(g['Mn'], 7), mp.nstr(g['Mp'], 9), mp.nstr(g['U'], 6), mp.nstr(g1['Mn'], 6)))
TT = F(T0)
for nm, a, c in (('discards', aDISC, 3), ('IV', aIV, 10), ('I-III clean', aNEW_out, F('13.75'))):
    der = (GOAL0 - a) - c/((TT + 2)*mp.log(2))
    chk('ledger %s line increasing for T >= T0 (derivative %s)' % (nm, mp.nstr(der, 5)), der > 0)
Tl_exact = least(lambda T: ledger_ok(T, 'exact'), 40000000, HI)
chk('ledger with exact recount P(T): bisection least T = %d (recount74: 46,225,100)' % Tl_exact, abs(Tl_exact - 46225100) < 2000)
Tr = least(lambda T: ledger_ok(T, 'r109') and cont_ok(T), 40000000, HI + 1)
chk('R109 prefactor 2^80(T+2)^16: least T = %d (vr158: 80,987,222)' % Tr, Tr == 80987222, 'binding there: %s' % [k for k, v in ledger(Tr - 1, 'r109').items() if v <= 0])
# ---------------- 3. scans with the exact forms ----------------
W = 2000 if DRY else 150000
bad = None; worst_gap = None
for T in range(T0, T0 + W):
    if not (exact_ok(T) and ledger_ok(T, 'exact')): bad = T; break
chk('every T in [T0, T0+%d): all exact conditions + exact-P ledger' % W, bad is None, 'first failure %s' % bad)
lowpass = [T for T in range(T0 - (2000 if DRY else 60000), T0) if ledger_ok(T, 'exact') and exact_ok(T)]
print('   below T0: %d of the %d heights in [T0-%d, T0) also pass with exact P; largest failing height there: %s' % (
    len(lowpass), 2000 if DRY else 60000, 2000 if DRY else 60000, max(set(range(T0 - (2000 if DRY else 60000), T0)) - set(lowpass)) if len(lowpass) < (2000 if DRY else 60000) else None))
STEP = 99991 if DRY else 997
bad = None; mins = {}; lbviol = None
for T in range(T0, HI, STEP):
    for k, (ex, co) in CON.items():
        e = ex(T); c_ = co(T)
        if e <= 0 and bad is None: bad = (T, k)
        if c_ > e + F('1e-20') and lbviol is None: lbviol = (T, k)
        if k not in mins or e < mins[k][0]: mins[k] = (e, T)
    if not ledger_ok(T, 'exact') and bad is None: bad = (T, 'ledger exact')
    if ledger(T, 'exact')['Mn'] < ledger(T, 'clean')['Mn'] and lbviol is None: lbviol = (T, 'clean > exact ledger')
chk('coarse scan T in [T0, %d) step %d: every exact condition and the exact ledger hold' % (HI, STEP), bad is None, 'first failure %s' % (bad,))
chk('continuous bounds never exceed the exact forms on the scan (they are lower bounds)', lbviol is None, 'violation %s' % (lbviol,))
# ---------------- 4. margins at T0 ----------------
print('\n== margins at T0 = %d (exact forms), smallest relative first' % T0)
rows = []
for k, (ex, co) in CON.items():
    e = ex(T0); rows.append((k, e, co(T0)))
for k, e, c_ in rows:
    print('  %-78s exact %-16s cont %-16s own thr %s' % (k, mp.nstr(e, 8), mp.nstr(c_, 8), thr[k]))
ge = ledger(T0, 'exact')
print('  ledger (exact P) at T0: discards %s IV %s I-III %s pert %s 1-sum %s' % (mp.nstr(ge['Md'], 7), mp.nstr(ge['Mi'], 7), mp.nstr(ge['Mn'], 7), mp.nstr(ge['Mp'], 9), mp.nstr(ge['U'], 6)))
for TT_ in (46225100, 50000000, 60000000, 70000000, 80000000):
    gg = ledger(TT_, 'clean'); ge2 = ledger(TT_, 'exact')
    print('  T=%d: I-III clean %s / exact %s bits; discards %s; IV %s' % (TT_, mp.nstr(gg['Mn'], 7), mp.nstr(ge2['Mn'], 7), mp.nstr(gg['Md'], 7), mp.nstr(gg['Mi'], 7)))
print('\nSUMMARY %d/%d PASS  (%s, %.1fs)' % (sum(RES), len(RES), 'DRY' if DRY else 'FULL', time.time() - t0))
