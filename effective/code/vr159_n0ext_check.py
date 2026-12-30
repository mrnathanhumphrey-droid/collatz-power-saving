# vr159 -- our own audit check of the N0 extension: recounted I-III prefactor (our implementation from the audited factor
# list, REAUDIT_RECOUNT74) + extended floors (U 4e7 rescaled, E/E+ 3e7, B/C allowance floors 1e4) + sweep coverage X >= 44e6,
# with every tier-C condition (vr158) and the R110 links; least T by exact downward search.
import sys, time
import mpmath as mp
DRY = '--dry' in sys.argv
mp.mp.dps = 50
t0 = time.time()
RES = []
def chk(name, ok, info=''):
    RES.append(bool(ok)); print(('PASS ' if ok else 'FAIL ') + name + (('  ' + info) if info else ''), flush=True)
print('vr159 N0-extension check  mode=%s' % ('DRY' if DRY else 'FULL'))
F = mp.mpf; L = mp.log(3, 2); p = 1/L; LN2 = mp.log(2)
H2 = lambda u: -(u*mp.log(u, 2) + (1-u)*mp.log(1-u, 2))
h = H2(p); z = mp.log(p/(1-p), 2); GOAL = F('.9488094'); rho2 = F('.00000233'); rho3 = F('.00055')
aIV = h - (1-h)*F('.032632') + (rho3*L*F('.63241') + rho2*(F('.032632') + F('.04')))/4
aDISC = H2(F('.63241')); aNEW = F('.948803222')          # outward
def m_of(T): return 14*(T // 364)
def mIV_of(T): return 14*((32632*T // 1000000) // 14)
def d0_of(T): return (131*T) // 10000
def l_of(T): return (13*T) // 100
lg = lambda x: mp.log(x, 2)
def lgP_III(T):
    """our implementation of the recounted alternative-III strata count + per-stratum constants (REAUDIT_RECOUNT74)"""
    TT = F(T); m = m_of(T); K = T + m; d0 = d0_of(T); b = mp.ceil((d0 + 32)/L); l = l_of(T); xs = int(mp.ceil(K - F('.079')*TT))
    ranges = [
        (L - 1)*b + 2,                                   # u in [b, Lb+1]
        F('.021')*TT + p + 1, F('.021')*TT + p + 1,      # s_l, s_x*
        F('.63241')*TT - p*(TT - 1) + 1,                 # s_T
        F('.63241')*TT + m - p*(K - 1) + 1,              # s_K
        F('.63241')*TT + m - p*(K - 1) + 1,              # terminal count at K-a-d
        F('.63241')*TT + m - p*(K - 1) + 1,              # terminal count at K-a
        F(l) - b + 1, F(xs) - l + 1, TT - xs + 1,        # three minimum positions (L0, A', B')
        p*((L - 1)*b + 1) + 1,                           # count at the L0 minimum
        F('.021')*TT + p + 1,                            # count at the A' minimum
        p*(F('.002346')*TT + 1) + 1,                     # count at the B' minimum (a_T <= (.63241L-1)T)
    ]
    strata = sum(lg(r) for r in ranges)
    const = lg(mp.pi**2) + z/L + lg(F(4)**(F(1)/4)*mp.sqrt(3)) + F(3)/4*lg(12*(1 + 8*mp.pi*TT)) + F('1.70')
    return strata + const, strata
def lgP(T):
    v, s = lgP_III(T)
    return v + 1      # +1 bit covers alternatives I and II (about 2^-37 of III per the recount)
def ledger(T):
    TT = F(T)
    Md = (GOAL - aDISC)*TT - lg(64*(TT + 2)**3)
    Mi = (GOAL - aIV)*TT - (20 + 10*lg(TT + 2))
    Mn = (GOAL - aNEW)*TT - lgP(T)
    return Md, Mi, Mn, 1 - (2**(-Md) + 2**(-Mi) + 2**(-Mn))
def conds(T):
    TT = F(T); m = m_of(T); mIV = mIV_of(T); out = {}
    Md, Mi, Mn, U = ledger(T)
    out['L discards'] = Md; out['L IV'] = Mi; out['L I-III recounted'] = Mn; out['L union'] = U
    B2 = (84*T // 1000) - mIV; c1 = F('.255')*TT - 2
    out["E1' R106 B endpoint"] = F('.6332')*TT*(B2 - 1000) - F('.63241')*TT*B2
    out['E2 (54) C'] = F('1.0402')*TT*(c1 - 1000) - (F('1.0401')*TT + 1)*c1
    s1 = (1 - F('.032632') - F('.01064495') - 1000/TT)/F('.9626046'); coef = F('.0373954')*s1 - F('.0107163')
    out["(e')"] = coef*TT - 2000 - 2*d0_of(T); out["(f')"] = coef*TT - 2000 - 2*d0_of(T) - 34 - L
    out['floor U rescaled >= 4e7'] = 1000*((T - m + 1)//1000) - F('4e7')
    out['U rescaled X inside sweep (>= 44,000,000)'] = (T - m + 1) - 44000000
    out['floor E >= 3e7'] = 1000*((782*T // 1000)//1000) - F('3e7')
    out['floor E+ >= 3e7'] = 1000*((745*T // 1000)//1000) - F('3e7')
    out['floor E in Thm 8 (X=T-m) >= 3e7'] = 1000*((T - m)//1000) - F('3e7')
    out['B allowance floor B2-999 >= 1e4'] = B2 - 999 - F('1e4')
    out['C allowance floor c1/L-999 >= 1e4'] = c1/L - 999 - F('1e4')
    out['B band .6332/y <= 13'] = 13 - F('.6332')*TT/B2
    out['(c) IV height'] = F('1.0401')*TT - (TT + F('.0065')*TT + mIV)
    out['(c) direction'] = F('.218')*TT - m - F('.0065')*TT - d0_of(T) - mIV - 3
    out['(d)'] = F('.084')*TT - 2*m - 2
    out['(f) independent'] = l_of(T) - 3*m - F('.0065')*TT - 2
    out['(g)'] = F('.218')*TT - l_of(T) - m - F('.021')*L*TT - 3
    out['§5.2 C'] = F('.031')*TT - 1585*F('1.0711')/(F('.255') - F(2)/TT)
    out['§5.2 B'] = F('.00079')*TT - 1000*F('.6332')/(F('.051368') - F(1)/TT)
    out['(37a)'] = (F('.03847') - F(1)/26)*(T - m) - F('38.47')
    out['§8.6 a'] = (F('.083866')*25/26 - F('.079'))*TT - 1
    out['(26)'] = F('.0065')*TT - (1-p)*(F('.0131')*TT + 32 + L)
    out['§11 .04'] = (F('.04') - F('.0065') - F('.021')*L)*TT - 2
    out['(71)'] = F('.072')*TT - (F('.042')*L + F('.0131')*(1-p))*TT - (1-p)*(32 + L) - 3
    D = TT - 1000; De = F('.782')*TT - 1000; Dp = F('.745')*TT - 1000
    out['U m/D'] = F('.03847') - (TT/26)/D
    out['U beta upper'] = F('.6305') - (p*(F('.9659')*TT + 14) + F('.021')*TT)/D
    out['E m/D'] = F('.0494') - (TT/26)/De
    out['E beta'] = F('.81') - F('.63241')*TT/De
    out['E+ m/D'] = F('.04705') - F('.0341')*TT/Dp
    out['E+ beta'] = F('.85') - F('.63241')*TT/Dp
    return out
# 1. our P vs the recount's printed values and its clean form
for T, ref in ((80911989, '296.68'), (82000000, '296.95'), (114400000, '303.55')):
    v = lgP(T) - 1
    chk('our lg P_III at T=%d vs recount %s (within 2 bits)' % (T, ref), abs(v - F(ref)) < 2, mp.nstr(v, 7))
grid = [46000000 + k*2000000 for k in range(0, 40)] if not DRY else [46000000, 60000000, 82000000, 114400000]
worst = None
for T in grid:
    gap = (-F('64.431') + F('13.75')*lg(F(T) + 2)) - (lgP(T) - 1)
    if worst is None or gap < worst[0]: worst = (gap, T)
chk('recount clean form 2^-64.431 (T+2)^13.75 >= our P_III on T in [4.6e7, 1.24e8]', worst[0] >= 0, 'least gap %s bits at T=%d' % (mp.nstr(worst[0], 5), worst[1]))
# 2. least T with every condition (our P incl. +1 bit for I, II)
T = 80911990
assert all(v > 0 for v in conds(T).values())
step = 1 << 24
while step:
    while T - step > 1000000 and all(v > 0 for v in conds(T - step).values()): T -= step
    step >>= 1
fl = [k for k, v in conds(T - 1).items() if v <= 0]
chk('our least T0 = %d (subagent, exact P without the +1 bit: 46,225,100)' % T, abs(T - 46225100) < 300000, 'binding below it: %s' % fl)
cc = conds(T)
near = sorted(((v, k) for k, v in cc.items()), key=lambda x: x[0])[:6]
print('   smallest margins at T0: ' + '; '.join('%s %s' % (k, mp.nstr(v, 6)) for v, k in near))
NS = 3000 if DRY else 300000
bad = next((t for t in range(T, T + NS, 1 if DRY else 7) if not all(v > 0 for v in conds(t).values())), None)
chk('scan [T0, T0+%d) passes' % NS, bad is None, 'first failure %s' % bad)
for Tpub in (47000000, 48000000):
    Md, Mi, Mn, U = ledger(Tpub)
    chk('public candidate %d: all conditions hold; I-III margin %s bits' % (Tpub, mp.nstr(Mn, 6)), all(v > 0 for v in conds(Tpub).values()))
der = (GOAL - aNEW) - F('13.75')/((F(T) + 2)*LN2) - F(3)/4/(F(T)*LN2)
chk('I-III ledger margin increasing above T0 (derivative %s)' % mp.nstr(der, 5), der > 0)
print('\nSUMMARY %d/%d PASS  (%s, %.1fs)' % (sum(RES), len(RES), 'DRY' if DRY else 'FULL', time.time() - t0))
