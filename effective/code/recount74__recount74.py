# recount74 -- our own recount of the alternatives I-III prefactor (R109 (74)), and the tier-C threshold with it.
# Per-stratum bound (R109 (1)): pi^2 2^{hK-m} 2^{-z a_K/L} * Fourier sum; Fourier sum by (67)-(69) [III] / ordinary Hoelder [I, II].
# Strata are counted parameter by parameter with explicit ranges (survivor a_i >= -1; retained (3): s_T <= .63241T, a_m <= .0065T,
# s_j - pj <= .021T at the cut positions x, x_e, l, x*). Terminal split a = v2(u), d = (q0-a)+ is fixed by the stratum (R108 l.1550, R109 l.2534).
# Variant A = R109's own constants exactly. Variant B (side info, NOT audited) = deg P_I <= |I| 2^{W-1} and centred derivative bound.
import sys, time
import mpmath as mp
DRY = '--dry' in sys.argv
mp.mp.dps = 30 if DRY else 50
t0 = time.time()
RES = []
def chk(name, ok, info=''):
    RES.append(bool(ok)); print(('PASS ' if ok else 'FAIL ') + name + (('  ' + info) if info else ''), flush=True)
print('recount74  mode=%s  dps=%d' % ('DRY' if DRY else 'FULL', mp.mp.dps))
F = mp.mpf; L = mp.log(3, 2); p = 1/L; PI = mp.pi
H2 = lambda u: -(u*mp.log(u, 2) + (1-u)*mp.log(1-u, 2))
lg2 = lambda x: mp.log(x, 2)
h = H2(p); z = lg2(p/(1-p)); GOAL0 = F('.9488094'); rho2 = F('.00000233'); rho3 = F('.00055')
kappa = (1-h)/2 - rho2/8
aIV = h - (1-h)*F('.032632') + (rho3*L*F('.63241') + rho2*(F('.032632') + F('.04')))/4
aDISC = H2(F('.63241')); aNEW_out = F('.948803222')
aNEW_ex = h - (1-h)/26 + (rho3*L*F('.63241') + rho2*(F(1)/26 + F('.072')))/4 + kappa*(F(1)/26 - F('.0131'))
chk('alpha_new from (72)-(73) = .948803221734369..', abs(aNEW_ex - F('.948803221734369')) < F('1e-15'), mp.nstr(aNEW_ex, 18))
chk('kappa = .02502194515583468..', abs(kappa - F('.02502194515583468')) < F('1e-16'), mp.nstr(kappa, 18))
FLOOR = 14*(1-h) + 1          # R109 (73) text: m floor < 14(1-h) bits, d0 floor <= 1 charged bit
def m_of(T): return 14*(T // 364)
def mIV_of(T): return 14*((32632*T // 1000000) // 14)
def d0_of(T): return (131*T) // 10000
def l_of(T): return (13*T) // 100
def ceil_div(a, b): return -((-a) // b)
def geom(T):
    m = m_of(T); K = T + m; d0 = d0_of(T); b = int(mp.ceil((d0 + 32)/L)); l = l_of(T)
    xs = ceil_div(1000*K - 79*T, 1000); xe = ceil_div(1000*K - 84*T, 1000); xlo = (1000*K - 782*T) // 1000
    return m, K, d0, b, l, xs, xe, xlo
def sum_cuts(T, m, xlo, xhi):     # exact sum_{x=xlo}^{xhi} (x-m+1)(T-x+1)
    a = 1 - m; c = T + 1
    S1 = lambda n: n*(n+1)//2; S2 = lambda n: n*(n+1)*(2*n+1)//6
    sx = S1(xhi) - S1(xlo-1); sxx = S2(xhi) - S2(xlo-1); n = xhi - xlo + 1
    return -sxx + (c - a)*sx + a*c*n
def factors(T):
    """explicit range of every stratum parameter (upper bounds on the number of values); returns dict per alternative"""
    TT = F(T); m, K, d0, b, l, xs, xe, xlo = geom(T)
    rT = p*((F('.63241')*L - 1)*TT + 1) + 1          # s_T in [p(T-1), .63241T]; also a min count when a_min <= a_T
    rK = F('.63241')*TT + m - p*(K - 1) + 1          # s_K in [p(K-1), s_T+m]; also any terminal count s_i, T<=i<=K
    r021 = F('.021')*TT + p + 1                      # s_j at a cut j: [p(j-1), pj+.021T]; also a min count when a_min <= .021LT
    rm = p*(F('.0065')*TT + 1) + 1                   # s_m (a_m <= .0065T); also the A-min count (a_min <= a_m)
    au = (L - 1)*b                                    # a_u = Lb - u <= (L-1)b
    III = [('u (prefix end, b<=u<=Lb+1)', (L - 1)*b + 2), ('L0 min position (u..l)', F(l - b + 1)), ('L0 min count (a<=a_u)', p*(au + 1) + 1),
           ('s_l', r021), ('s_x*', r021), ('A\' min position (l..x*)', F(xs - l + 1)), ('A\' min count (a<=a_l)', r021),
           ('B\' min position (x*..T)', F(T - xs + 1)), ('B\' min count (a<=a_T)', rT), ('s_T', rT), ('s_K', rK),
           ('terminal count s_{K-a-d}', rK), ('terminal count s_{K-a}', rK)]
    I = [('cut x and the two min positions: sum_x (x-m+1)(T-x+1)', F(sum_cuts(T, m, xlo, xe))), ('s_m', rm), ('s_x', r021), ('s_T', rT), ('s_K', rK),
         ('A min count (a<=a_m)', rm), ('B min count (a<=a_T)', rT), ('terminal count 1', rK), ('terminal count 2', rK)]
    II = [('two min positions at x_e', F((xe - m + 1)*(T - xe + 1)))] + I[1:]
    return dict(III=III, I=I, II=II), dict(m=m, K=K, d0=d0, b=b, l=l, xs=xs, xe=xe, xlo=xlo, ncut=xe - xlo + 1)
def consts(T, variant='A'):
    TT = F(T); m, K, d0, b, l, xs, xe, xlo = geom(T)
    base = PI**2 * 2**(z/L) * 3**F('.5')             # Fejer/(1) pi^2; terminal 2^{z/L} (a_K >= -1); (3 * 3)^{1/4} terminal moments
    if variant == 'A':
        cIII = base * 4**F('.25') * (12*(1 + 8*PI*TT))**F('.75')                     # D3(b)^{1/4}; three E_I of (30)
    else:
        cIII = base * 4**F('.25') * 12**F('.75') * ((1 + 2*PI*(l - b))*(1 + 2*PI*(xs - l))*(1 + 2*PI*(T - xs)))**F('.25')
    cI = base * (4*(2 + 8*PI*TT))**F('.25') * (12*(1 + 8*PI*TT))**F('.5')           # E_L (R107 (28), D3 const 4), E_A, E_B
    return cIII, cI
def prefactor(T, variant='A'):
    fac, g = factors(T); cIII, cI = consts(T, variant)
    N = {k: mp.fprod([v for _, v in fac[k]]) for k in fac}
    P = 2**FLOOR * (cIII*N['III'] + cI*(N['I'] + N['II']))
    # perturbation (41): per III stratum, pi^2 2^{z/L} 2^{hK-m} * 4 pi u 2^{-K} sum_{|j|<R}|j|,  sum|j| < R^2 = 2^{2m-4},  u <= Lb+1
    lgPert = lg2(N['III']) + lg2(PI**2 * 2**(z/L) * 4*PI*(L*g['b'] + 1)) + (h - 1)*g['K'] + g['m'] - 4
    return P, lgPert, N, g
def ledger(T, aN, GOAL=GOAL0, mode='new', variant='A'):
    TT = F(T)
    Md = (GOAL - aDISC)*TT - lg2(64*(TT + 2)**3)
    Mi = (GOAL - aIV)*TT - (20 + 10*lg2(TT + 2))
    if mode == 'r109':
        Mn = (GOAL - aN)*TT - (80 + 16*lg2(TT + 2)); Mp = F(10)**9
    else:
        P, lgPert, _, _ = prefactor(T, variant)
        Mn = (GOAL - aN)*TT - lg2(P); Mp = GOAL*TT - lgPert
    return Md, Mi, Mn, Mp, 1 - (2**(-Md) + 2**(-Mi) + 2**(-Mn) + 2**(-Mp))
def conds(T, aN, mode='new', skip=()):
    TT = F(T); m = m_of(T); mIV = mIV_of(T); out = {}
    Md, Mi, Mn, Mp, U = ledger(T, aN, mode=mode)
    out['L1 discards'] = Md; out['L1 layout IV'] = Mi; out['L1 alt I-III'] = Mn; out['L1 perturbation (41)'] = Mp; out['L1 union 1-sum'] = U
    # ---- the remaining tier-C conditions, copied verbatim from vr158_tierC_check.py ----
    B2 = (84*T // 1000) - mIV
    out["E1' R106 B endpoint"] = F('.6332')*TT*(B2 - 1000) - F('.63241')*TT*B2
    c1 = F('.255')*TT - 2
    out['E2 (54) C'] = F('1.0402')*TT*(c1 - 1000) - (F('1.0401')*TT + 1)*c1
    s1 = (1 - F('.032632') - (F('.00839365') + F('.0022513')) - 1000/TT)/max(1 - F('.0376401'), 1 - F('.0373954'))
    coef = F('.0373954')*s1 - F('.0107163')
    out["(61') s' > 0 (recorded)"] = s1
    out["(e') (coef)T - 2000 - 2 d0"] = coef*TT - 2000 - 2*d0_of(T)
    out["(f') same - 34 - L"] = coef*TT - 2000 - 2*d0_of(T) - 34 - L
    out['floor U rescaled X >= 7e7'] = 1000*((T - m + 1)//1000) - F('7e7')
    out['U rescaled X inside sweep (>= 77,800,000)'] = (T - m + 1) - 77800000
    out['floor E (.782T) >= 5.5e7'] = 1000*((782*T // 1000)//1000) - F('5.5e7')
    out['floor E+ (.745T) >= 5.5e7'] = 1000*((745*T // 1000)//1000) - F('5.5e7')
    out['B allowance floor B2 >= 3.5e6'] = B2 - F('3.5e6')
    out['C allowance floor c1 >= 1.8e7'] = c1 - F('1.8e7')
    out['B band .6332/y <= 13 (vr149 allowance band)'] = 13 - F('.6332')*TT/B2
    out['(c) IV height'] = F('1.0401')*TT - (TT + F('.0065')*TT + mIV)
    out['(c) direction'] = F('.218')*TT - m - F('.0065')*TT - d0_of(T) - mIV - 3
    out['(d)'] = F('.084')*TT - 2*m - 2
    out['(f) independent'] = l_of(T) - 3*m - F('.0065')*TT - 2
    out['(g)'] = F('.218')*TT - l_of(T) - m - F('.021')*L*TT - 3
    out['§5.2 C'] = F('.031')*TT - 1585*F('1.0711')/(F('.255') - F(2)/TT)
    out['(37a)'] = (F('.03847') - F(1)/26)*(T - m) - F('38.47')
    out['§8.6 a'] = (F('.083866')*25/26 - F('.079'))*TT - 1
    out['(26)'] = F('.0065')*TT - (1-p)*(F('.0131')*TT + 32 + L)
    out['§11 .04'] = (F('.04') - F('.0065') - F('.021')*L)*TT - 2
    out['(71)'] = F('.072')*TT - (F('.042')*L + F('.0131')*(1-p))*TT - (1-p)*(32 + L) - 3
    D = TT - 1000; De = F('.782')*TT - 1000; Dp = F('.745')*TT - 1000
    out['E5 U m/D'] = F('.03847') - (TT/26)/D
    out['E5 U beta'] = F('.6305') - (p*(F('.9659')*TT + 14) + F('.021')*TT)/D
    out['E5 E m/D'] = F('.0494') - (TT/26)/De
    out['E5 E beta'] = F('.81') - F('.63241')*TT/De
    out['E5 E+ m/D'] = F('.04705') - F('.0341')*TT/Dp
    out['E5 E+ beta'] = F('.85') - F('.63241')*TT/Dp
    for k in skip: out.pop(k, None)
    return out
def least(pred, start):
    T = start
    assert pred(T), 'start point fails'
    step = 1 << 25
    while step:
        while T - step > 1000 and pred(T - step): T -= step
        step >>= 1
    return T
ok_all = lambda aN, mode='new', skip=(): (lambda T: all(v > 0 for v in conds(T, aN, mode, skip).values()))
# ---------------- 1. factor table ----------------
for T in (80911989, 82000000, 114400000):
    fac, g = factors(T); cIII, cI = consts(T); P, lgPert, N, _ = prefactor(T)
    print('\n== T = %d  (m=%d, d0=%d, b=%d, l=%d, x*=%d, x_e=%d, cuts in I=%d)' % (T, g['m'], g['d0'], g['b'], g['l'], g['xs'], g['xe'], g['ncut']))
    for k in ('III', 'I', 'II'):
        print('  alt %s: %d parameters, lg #strata = %s' % (k, {'III': 13, 'I': 11, 'II': 10}[k], mp.nstr(lg2(N[k]), 8)))
        for nm, v in fac[k]: print('      %-55s %14s  lg %s' % (nm, mp.nstr(v, 10), mp.nstr(lg2(v), 6)))
    print('  per-stratum constant III: lg %s  [pi^2 %s, 2^{z/L} %s, 4^{1/4}3^{1/2} %s, (12(1+8piT))^{3/4} %s]; floors %s bits' % (
        mp.nstr(lg2(cIII), 7), mp.nstr(lg2(PI**2), 5), mp.nstr(z/L, 5), mp.nstr(lg2(4**F('.25')*3**F('.5')), 5), mp.nstr(F('.75')*lg2(12*(1 + 8*PI*T)), 7), mp.nstr(FLOOR, 5)))
    print('  per-stratum constant I/II: lg %s' % mp.nstr(lg2(cI), 7))
    print('  lg P_recount = %s   (III share %s, I+II share %s)   vs lg 2^80(T+2)^16 = %s   saving %s bits' % (
        mp.nstr(lg2(P), 9), mp.nstr(lg2(2**FLOOR*cIII*N['III']), 9), mp.nstr(lg2(2**FLOOR*cI*(N['I'] + N['II'])), 9),
        mp.nstr(80 + 16*lg2(T + 2), 9), mp.nstr(80 + 16*lg2(T + 2) - lg2(P), 7)))
    PB, _, _, _ = prefactor(T, 'B')
    print('  variant B (unaudited sharpening of the sieve constant): lg P = %s (extra saving %s bits)' % (mp.nstr(lg2(PB), 9), mp.nstr(lg2(P) - lg2(PB), 5)))
    print('  perturbation (41) total over III strata: lg = %s  (vs main lg 2^{.9488094T} = %s)' % (mp.nstr(lgPert, 9), mp.nstr(GOAL0*T, 12)))
    chk('T=%d: recount below R109 (74)' % T, lg2(P) < 80 + 16*lg2(T + 2))
# ---------------- 2. clean form 2^a (T+2)^{13.75}, valid for T >= Tmin ----------------
Tmin = F('7e7'); q = (1-p)
lin = dict(  # (alpha, beta): each range <= alpha*T + beta  (hand derivations in the header comments / report)
    u=(F('.0131')*q, 32*q + L + 1), L0pos=(F('.13'), F(0)), L0cnt=(F('.0131')*p*q, 32*p*q + 2), r021=(F('.021'), p + 1),
    Apos=(1 + F(1)/26 - F('.209'), F(3)), Bpos=(F('.079') - F(1)/26, F(15)), rT=(F('.63241') - p, p + 1),
    rK=(F('.63241') - p + q/26, p + 1), rm=(F('.0065')*p, p + 1), ncut=(F('.698'), F(3)), xpos=(F('.916'), F(2)),
    Ipos=(F('.782') - F(1)/26, F(16)), IIpos=(F('.084') - F(1)/26, F(15)))
cc = {k: a + b_/Tmin for k, (a, b_) in lin.items()}
cN3 = cc['u']*cc['L0pos']*cc['L0cnt']*cc['r021']**3*cc['Apos']*cc['Bpos']*cc['rT']**2*cc['rK']**3
cN1 = cc['ncut']*cc['xpos']*cc['Ipos']*cc['rm']**2*cc['r021']*cc['rT']**2*cc['rK']**3
cN2 = cc['xpos']*cc['IIpos']*cc['rm']**2*cc['r021']*cc['rT']**2*cc['rK']**3
base = PI**2 * 2**(z/L) * 3**F('.5')
c3 = base*4**F('.25')*(96*PI)**F('.75'); c1 = base*(32*PI)**F('.25')*(96*PI)**F('.5')
tmin = Tmin + 2
A_clean = lg2(2**FLOOR*(c3*cN3 + c1*(cN1/tmin**2 + cN2/tmin**3)))
print('\nclean form, T >= 7e7:  P(T) <= 2^%s (T+2)^13.75   [III coefficient lg %s, I share x%s, II share x%s]' % (
    mp.nstr(A_clean, 8), mp.nstr(lg2(2**FLOOR*c3*cN3), 8), mp.nstr(c1*cN1/(c3*cN3*tmin**2), 4), mp.nstr(c1*cN2/(c3*cN3*tmin**3), 4)))
Aint = int(mp.ceil(A_clean))
clean = lambda T: Aint + F('13.75')*lg2(F(T) + 2)
samples = [70000000, 80911989, 82000000, 114400000, 10**9, 10**11] if DRY else [70000000, 75000000, 80911989, 82000000, 90000000, 114400000, 10**9, 10**10, 10**11, 10**12]
worst = max(lg2(prefactor(T)[0]) - clean(T) for T in samples)
chk('exact recount <= 2^%d (T+2)^13.75 on %d sample heights' % (Aint, len(samples)), worst < 0, 'max(lg exact - lg clean) = %s' % mp.nstr(worst, 6))
# ---------------- 3. least T0 with the full tier-C set ----------------
START = 87957781
for aN, nm in ((aNEW_out, 'outward .948803222'), (aNEW_ex, 'exact')):
    T = least(ok_all(aN), START)
    fl = [k for k, v in conds(T - 1, aN).items() if v <= 0]
    c = conds(T, aN)
    chk('least T0, full tier-C set, recounted prefactor, alpha_new %s: %d' % (nm, T), True, 'failing at T0-1: %s' % fl)
    print('   at T0: alt I-III margin %s bits; union 1-sum %s; perturbation margin %s bits; least other margin %s' % (
        mp.nstr(c['L1 alt I-III'], 8), mp.nstr(c['L1 union 1-sum'], 8), mp.nstr(c['L1 perturbation (41)'], 8),
        min(((mp.nstr(v, 6), k) for k, v in c.items() if not k.startswith('L1')), key=lambda t: F(t[0]))))
T0 = least(ok_all(aNEW_out), START)
NS = 2000 if DRY else 100000
bad = next((T for T in range(T0, T0 + NS) if not ok_all(aNEW_out)(T)), None)
chk('every T in [T0, T0+%d) passes' % NS, bad is None, 'first failure %s' % bad)
# monotone above: clean-form ledger line derivative, and linear conditions as in vr158
TT = F(T0)
chk('clean I-III ledger line increasing for T >= T0 (derivative %s)' % mp.nstr((GOAL0 - aNEW_out) - F('13.75')/((TT + 2)*mp.log(2)), 5),
    (GOAL0 - aNEW_out) - F('13.75')/((TT + 2)*mp.log(2)) > 0)
Mcl = (GOAL0 - aNEW_out)*TT - clean(T0)
chk('clean-form I-III margin at T0 positive: %s bits' % mp.nstr(Mcl, 8), Mcl > 0)
# ledger-only thresholds and what binds if the template-U sweep coverage were extended
Tl = least(lambda T: all(v > 0 for k, v in conds(T, aNEW_out).items() if k.startswith('L1')), START)
chk('ledger-only least T (all four ledger lines + union), recounted: %d' % Tl, True)
skipU = ('U rescaled X inside sweep (>= 77,800,000)',)
Tx = least(ok_all(aNEW_out, skip=skipU), START)
chk('least T without the sweep-coverage line: %d' % Tx, True, 'failing at T-1: %s' % [k for k, v in conds(Tx - 1, aNEW_out, skip=skipU).items() if v <= 0])
# reproduce the R109-line threshold as a control
Tr = least(ok_all(aNEW_out, mode='r109'), START)
chk('control: R109 2^80(T+2)^16 line gives T0 = %d (vr158: 80987222)' % Tr, abs(Tr - 80987222) < 2)
# ---------------- 4. least exponents ----------------
def least_goal(T, aN, mode='new', variant='A'):
    lo, hi = F('.9488'), F('.94882')
    for _ in range(80 if not DRY else 50):
        mid = (lo + hi)/2
        Md, Mi, Mn, Mp, U = ledger(T, aN, mid, mode, variant)
        if U > 0 and min(Md, Mi, Mn, Mp) > 0: hi = mid
        else: lo = mid
    return hi
for T in (80911989, 82000000, 114400000):
    out = []
    for aN, nm in ((aNEW_out, 'out'), (aNEW_ex, 'exact')):
        g_new = least_goal(T, aN); g_r = least_goal(T, aN, 'r109'); g_B = least_goal(T, aN, 'new', 'B')
        out.append('%s: recount %s (R109 line %s; variant B %s)' % (nm, mp.nstr(g_new, 11), mp.nstr(g_r, 11), mp.nstr(g_B, 11)))
    Md, Mi, Mn, Mp, U = ledger(T, aNEW_out)
    print('T=%d least exponent  %s' % (T, ' | '.join(out)))
    print('   margins at .9488094 (outward alpha_new): discards %s, IV %s, I-III %s, perturbation %s bits; 1-sum %s' % (
        mp.nstr(Md, 7), mp.nstr(Mi, 7), mp.nstr(Mn, 7), mp.nstr(Mp, 9), mp.nstr(U, 6)))
    ge = least_goal(T, aNEW_out)
    Md, Mi, Mn, Mp, U = ledger(T, aNEW_out, ge)
    print('   at the least exponent %s: discards %s, IV %s, I-III %s bits; 1-sum %s' % (mp.nstr(ge, 11), mp.nstr(Md, 6), mp.nstr(Mi, 6), mp.nstr(Mn, 6), mp.nstr(U, 4)))
print('\nSUMMARY %d/%d PASS  (%s, %.1fs)' % (sum(RES), len(RES), 'DRY' if DRY else 'FULL', time.time() - t0))
