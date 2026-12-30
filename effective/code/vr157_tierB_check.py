# vr157 -- our own independent check of the tier-B threshold for lowering N0 (audit of the n0red subagent's tier B).
# Re-derives each T-dependent condition from the proof statements (not from the subagent's code) and finds, by exact
# integer arithmetic, the least T0' such that every condition holds for all T >= T0' (monotone forms + an exact scan).
# Conditions (T = floor(lg N); m = 14 floor(T/364); m_IV = 14 floor(.032632 T/14); K = T + m; K_IV = T + m_IV):
#  L1 ledger: discards, layout IV (new rho3), alternatives I-III; also the union sum of 2^-M < 1
#  E1 R107 (54) B endpoint, chain form: .63241 T/(B2 - 1000) <= .63255 T/B2 at B2 = floor(.084T) - m_IV (a lower bound; (38) even gives +2)
#  E2 R107 (54) C endpoint: (1.0401T + 1)/(c1 - 1000) <= 1.0402 T/c1 at the least c1 = .255T - 2
#  E3 (61) layout IV: (1 - .032632 - .01071056 - 1000/T)/.9623599 > .99406
#  E4 template floors at the recertified Dmin (U 7e7 rescaled X >= T - m + 1; E 5.5e7 at X >= .782T; E+ 5.5e7 at X >= .745T)
#  E5 template ratio / band conditions with their 1000/T terms (R106 Thm 6, 7; R107 Lemma 6)
#  E6 (f) tolerance .00025697T - 2034 - L > 0, and R110 identification surplus .218T - 3m - .0065T - 3 > 0, (d) .084T - 2m - 2 > 0
import sys, time
import mpmath as mp
DRY = '--dry' in sys.argv
mp.mp.dps = 50
t0 = time.time()
RES = []
def chk(name, ok, info=''):
    RES.append(bool(ok)); print(('PASS ' if ok else 'FAIL ') + name + (('  ' + info) if info else ''), flush=True)
print('vr157 tier-B threshold check  mode=%s' % ('DRY' if DRY else 'FULL'))
F = mp.mpf; L = mp.log(3, 2); p = 1/L
H2 = lambda u: -(u*mp.log(u, 2) + (1-u)*mp.log(1-u, 2))
h = H2(p); GOAL = F('.9488094')
rho2 = F('.00000233'); rho3 = F('.00055')
aIV = h - (1-h)*F('.032632') + (rho3*L*F('.63241') + rho2*(F('.032632') + F('.04')))/4
aNEW = F('.948803221734369')       # R109 (73), exact value .948803221734369205 (vr156)
aDISC = H2(F('.63241'))
chk('alpha_IV with rho3 = .00055 = .94846034085', abs(aIV - F('.94846034085325')) < F('1e-13'), mp.nstr(aIV, 15))
def m_of(T): return 14*(T // 364)
def mIV_of(T): return 14*((32632*T // 1000000) // 14)
def margins(T):
    TT = F(T); lg2 = lambda x: mp.log(x, 2)
    Md = (GOAL - aDISC)*TT - lg2(64*(TT + 2)**3)
    Mi = (GOAL - aIV)*TT - (20 + 10*lg2(TT + 2))
    Mn = (GOAL - aNEW)*TT - (80 + 16*lg2(TT + 2))
    return Md, Mi, Mn, 2**(-Md) + 2**(-Mi) + 2**(-Mn)
def conds(T):
    TT = F(T); m = m_of(T); mIV = mIV_of(T)
    out = {}
    Md, Mi, Mn, S = margins(T)
    out['L1 discards'] = Md; out['L1 layout IV'] = Mi; out['L1 alt I-III'] = Mn; out['L1 union 1 - sum 2^-M'] = 1 - S
    B2 = (84*T // 1000) - mIV          # (38): B2 >= T - x_R + ceil(E2) with x_R <= ceil(K_IV - .084T), E2 > 1; we use the weaker floor(.084T) - m_IV
    out['E1 (54) B'] = F('.63255')*TT*(B2 - 1000) - F('.63241')*TT*B2          # >= 0 means OK
    c1 = F('.255')*TT - 2
    out['E2 (54) C'] = F('1.0402')*TT*(c1 - 1000) - (F('1.0401')*TT + 1)*c1
    out['E3 (61)'] = (1 - F('.032632') - F('.01071056') - 1000/TT)/F('.9623599') - F('.99406')
    out['E4 U floor (X >= T - m + 1)'] = 1000*((T - m + 1)//1000) - F('7e7')
    out['E4 E floor (X >= .782T)'] = 1000*((782*T // 1000)//1000) - F('5.5e7')
    out['E4 E+ floor (X >= .745T)'] = 1000*((745*T // 1000)//1000) - F('5.5e7')
    D = TT - 1000
    out['E5 U m/D < .03847'] = F('.03847') - (TT/26)/D
    out['E5 U (K-x-g)/D < .0843'] = F('.0843') - F('.084')*TT/D
    out['E5 U beta < .6305 (Thm 6 full range)'] = F('.6305') - (p*(F('.9659')*TT + 14) + F('.021')*TT)/D
    De = F('.782')*TT - 1000
    out['E5 E m/D < .0494'] = F('.0494') - (TT/26)/De
    out['E5 E beta < .81'] = F('.81') - F('.63241')*TT/De
    Dp = F('.745')*TT - 1000
    out['E5 E+ m/D < .04705'] = F('.04705') - F('.0341')*TT/Dp
    out['E5 E+ beta < .85'] = F('.85') - F('.63241')*TT/Dp
    out['E6 (f) tolerance'] = F('.00025697')*TT - 2034 - L
    out['E6 R110 (c) surplus'] = F('.218')*TT - 3*m - F('.0065')*TT - 3
    out['E6 R110 (d) surplus'] = F('.084')*TT - 2*m - 2
    return out
T0 = 114400000; TB = 87957781
c0 = conds(T0); cB = conds(TB); cB1 = conds(TB - 1)
print('\n== conditions at T0 = %d and at tier-B T0\' = %d (value > 0 means it holds)' % (T0, TB))
for k in c0:
    print('  %-40s  T0: %-22s  T0\': %-22s  T0\'-1: %s' % (k, mp.nstr(c0[k], 10), mp.nstr(cB[k], 10), mp.nstr(cB1[k], 10)))
chk('every condition holds at T0 = 114,400,000', all(v > 0 for v in c0.values()))
chk('every condition holds at T0\' = 87,957,781', all(v > 0 for v in cB.values()))
fails = [k for k, v in cB1.items() if v <= 0]
# our own least threshold: scan down from T0' until some condition fails; the least T with all conditions is one above
Tl = TB
while all(v > 0 for v in conds(Tl - 1).values()):
    Tl -= 1
    if TB - Tl > 5000: break
fl = [k for k, v in conds(Tl - 1).items() if v <= 0]
chk('our own least T (downward scan from 87,957,781) is within 1,000 of the subagent\'s', TB - Tl < 1000,
    'least T = %d (subagent 87,957,781); first failure below it: %s' % (Tl, fl))
# exact scan above T0' (all conditions are monotone in T up to floor effects; scan a window to cover the floors)
NS = 3000 if DRY else 200000
bad = None
for T in range(TB, TB + NS):
    cc = conds(T) if (T - TB) % (1 if DRY else 50) == 0 else None
    if cc is None: continue
    if any(v <= 0 for v in cc.values()): bad = T; break
chk('exact check on T in [T0\', T0\' + %d) (every %s-th T)' % (NS, 1 if DRY else 50), bad is None, 'first failure %s' % bad)
# the binding one, by its own closed form
B2need = F('632.55')/F('.00014')
chk('E1 closed form: B2 >= 632.55/.00014 = 4,518,214.3', abs(B2need - F('4518214.2857142857')) < F('1e-6'), mp.nstr(B2need, 12))
# monotonicity for large T: each L1 margin has derivative reserve - c/((T+2) ln 2) > 0 beyond tiny T
for nm, a, c in (('discards', aDISC, 3), ('layout IV', aIV, 10), ('alt I-III', aNEW, 16)):
    TT = F(TB); der = (GOAL - a) - c/((TT + 2)*mp.log(2))
    chk('L1 %s margin increasing for T >= T0\' (derivative %s > 0)' % (nm, mp.nstr(der, 6)), der > 0)
print('\nSUMMARY %d/%d PASS  (%s, %.1fs)' % (sum(RES), len(RES), 'DRY' if DRY else 'FULL', time.time() - t0))
