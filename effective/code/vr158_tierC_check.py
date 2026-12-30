# vr158 -- our own check of tier C for lowering N0: the new step (61') = R107's C tangent + R106's B tangent inside R107 (60).
# Conditions as vr157 (tier B) and vr157b (R110 links), with:
#  E1' R106 B endpoint .6332/y valid: .63241T/(B2-1000) <= .6332T/B2  (B2 >= 633.2/.00079), B2 >= floor(.084T) - m_IV
#  (61') t+y >= s' = (1 - .032632 - (.00839365 + .0022513) - 1000/T)/max(1-.0376401, 1-.0373954)
#  (12') H1+H2' >= (.0373954 s' - .0107163) T - c0; downstream (e') (coef - .0262)T - c0 - 2(d0-.0131T) > 0, (f') ... - 34 - L, with c0 = 2000
#  ledger with R109's OUTWARD alpha_new = .948803222 (and exact .948803221734369 for reference); union sum < 1
#  floors at tier C: U rescaled X >= T-m+1 >= 7e7 and inside the sweep range X >= 77,800,000; E, E+ >= 5.5e7; B2 >= 3.5e6; c1 >= 1.8e7
import sys, time
import mpmath as mp
DRY = '--dry' in sys.argv
mp.mp.dps = 50
t0 = time.time()
RES = []
def chk(name, ok, info=''):
    RES.append(bool(ok)); print(('PASS ' if ok else 'FAIL ') + name + (('  ' + info) if info else ''), flush=True)
print('vr158 tier-C check  mode=%s' % ('DRY' if DRY else 'FULL'))
F = mp.mpf; L = mp.log(3, 2); p = 1/L
H2 = lambda u: -(u*mp.log(u, 2) + (1-u)*mp.log(1-u, 2))
h = H2(p); GOAL = F('.9488094'); rho2 = F('.00000233'); rho3 = F('.00055')
aIV = h - (1-h)*F('.032632') + (rho3*L*F('.63241') + rho2*(F('.032632') + F('.04')))/4
aDISC = H2(F('.63241')); aNEW_out = F('.948803222'); aNEW_ex = F('.948803221734369205')
def m_of(T): return 14*(T // 364)
def mIV_of(T): return 14*((32632*T // 1000000) // 14)
def d0_of(T): return (131*T) // 10000
def l_of(T): return (13*T) // 100
def ledger(T, aN):
    TT = F(T); lg2 = lambda x: mp.log(x, 2)
    Md = (GOAL - aDISC)*TT - lg2(64*(TT + 2)**3)
    Mi = (GOAL - aIV)*TT - (20 + 10*lg2(TT + 2))
    Mn = (GOAL - aN)*TT - (80 + 16*lg2(TT + 2))
    return Md, Mi, Mn, 1 - (2**(-Md) + 2**(-Mi) + 2**(-Mn))
def conds(T, aN):
    TT = F(T); m = m_of(T); mIV = mIV_of(T); out = {}
    Md, Mi, Mn, U = ledger(T, aN)
    out['L1 discards'] = Md; out['L1 layout IV'] = Mi; out['L1 alt I-III'] = Mn; out['L1 union 1-sum'] = U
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
    # the R110 linear links (vr157b), unchanged by (61')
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
    return out
def least(aN, start, label):
    T = start
    assert all(v > 0 for v in conds(T, aN).values()), label + ': start point fails'
    step = 1 << 20
    while step:
        while all(v > 0 for v in conds(T - step, aN).values()): T -= step
        step >>= 1
    return T, [k for k, v in conds(T - 1, aN).items() if v <= 0]
for aN, nm, ref in ((aNEW_out, 'outward .948803222', 80987222), (aNEW_ex, 'exact .948803221734369', 80983572)):
    T, fl = least(aN, 87957781, nm)
    chk('least T with every condition (alpha_new %s): %d (subagent %d)' % (nm, T, ref), abs(T - ref) < 1000, 'binding below it: %s' % fl)
    cc = conds(T, aN)
    print('   at T = %d: alt I-III margin %s bits; union 1-sum %s; (e\') %s; E1\' %s; s\' %s' % (T, mp.nstr(cc['L1 alt I-III'], 6), mp.nstr(cc['L1 union 1-sum'], 6),
          mp.nstr(cc["(e') (coef)T - 2000 - 2 d0"], 8), mp.nstr(cc["E1' R106 B endpoint"], 6), mp.nstr(cc["(61') s' > 0 (recorded)"], 10)))
# exact scan upward from the outward threshold (floors make the conditions step; check every T in a window)
Tc, _ = least(aNEW_out, 87957781, 'out')
NS = 2000 if DRY else 100000
bad = next((T for T in range(Tc, Tc + NS) if not all(v > 0 for v in conds(T, aNEW_out).values())), None)
chk('every T in [Tc, Tc+%d) passes (outward alpha_new)' % NS, bad is None, 'first failure %s' % bad)
# monotone above: ledger derivatives positive; linear conditions increasing
TT = F(Tc)
for nm, a, c in (('discards', aDISC, 3), ('IV', aIV, 10), ('alt I-III', aNEW_out, 16)):
    chk('ledger %s increasing at Tc (derivative %s)' % (nm, mp.nstr((GOAL - a) - c/((TT + 2)*mp.log(2)), 5)), (GOAL - a) - c/((TT + 2)*mp.log(2)) > 0)
# (61') arithmetic: intercept sum and max coefficient
chk("(61') pieces: .00839365 + .0022513 = .01064495; max(.9623599, .9626046) = .9626046",
    F('.00839365') + F('.0022513') == F('.01064495') and max(1 - F('.0376401'), 1 - F('.0373954')) == F('.9626046'))
print('\nSUMMARY %d/%d PASS  (%s, %.1fs)' % (sum(RES), len(RES), 'DRY' if DRY else 'FULL', time.time() - t0))
