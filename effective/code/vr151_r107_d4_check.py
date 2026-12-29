# vr151 -- independent machine check of R107 Sec.8-9 (Lemma 3, Theorem 4) layout counting ledger (re-audit D4). Our own code only.
# X1 alpha(r,Q) of (26) for layouts I-IV with the banked rho3 = .0019321; reserves at T = 1.1e8 (vs Astra) and T0 = 1.144e8
# X2 the same with R109 Theorem 1's rho3 = .00055 (constant 4), reproduced by vr145
# X3 Hoelder/constant products for both moment constants; 8*pi*(T+1) >= 2+8*pi*T; floor-in-m cost; z/L > 1/4
# X4 Lemma 3 entropy savings, H2(.63241), and the .04 moment allowance (R107 .006 and R109 .0065 discards)
# X5 R109 ledger row for layout IV: prefactor 2^20 (T+2)^10, margins at 1.1e8 and T0
import sys, time
import mpmath as mp
DRY = '--dry' in sys.argv
t0 = time.time()
mp.mp.dps = 30 if DRY else 50
RES = []
def chk(name, ok, info=''):
    RES.append(bool(ok)); print(('PASS ' if ok else 'FAIL ') + name + (('  ' + info) if info else ''), flush=True)
print('vr151 R107 D4 check  mode=%s  dps=%d' % ('DRY' if DRY else 'FULL', mp.mp.dps))
F = mp.mpf; LN2 = mp.log(2); L = mp.log(3, 2); p = 1 / L
H2 = lambda u: -(u*mp.log(u, 2) + (1-u)*mp.log(1-u, 2))
h = H2(p); z = mp.log(p/(1-p), 2)
chk('h = H2(1/L) = .94995552718833063481', abs(h - F('.94995552718833063481')) < F('1e-20'), mp.nstr(h, 22))
chk('z = lg(p/(1-p)) = .77358395182831292807', abs(z - F('.77358395182831292807')) < F('1e-20'), mp.nstr(z, 22))
GOAL = F('.9488094'); T1 = F(110000000); T0 = F(114400000)
RHO2 = F('.00000233')

def alpha(r, Q, rho3):
    return h - (1-h)*F(r) + (rho3*L*F('.63241') + RHO2*(F(r) + F('.04')) + F(Q)) / 4

# ---------------------------------------------------------------- X1
print('\n== X1 alpha(r,Q), banked rho3 = .0019321')
ROWS = [('I', '.0341', '.000290', '.948805713', '405.57'), ('II', '.03392', '.000250', '.948804720', '514.80'),
        ('III', '.03265', '.000001', '.948806026', '371.14'), ('IV', '.032632', '0', '.948806677', '299.53')]
tern = F('.0019321')*L*F('.63241')/4
chk('ternary charge rho3*L*.63241/4 = .0004841582418975', abs(tern - F('.0004841582418975')) < F('1e-16'), mp.nstr(tern, 18))
for nm, r, Q, ast, res in ROWS:
    a = alpha(r, Q, F('.0019321'))
    chk('layout %s alpha <= Astra outward %s (within 3e-9)' % (nm, ast), a <= F(ast) and F(ast) - a < F('3e-9'), mp.nstr(a, 14))
    rv = (GOAL - F(ast)) * T1
    chk('layout %s reserve at 1.1e8 with outward alpha = %s bits' % (nm, res), abs(rv - F(res)) < F('.006'), mp.nstr(rv, 8))
    print('    exact-alpha reserve at 1.1e8 %s; at T0 %s' % (mp.nstr((GOAL - a)*T1, 8), mp.nstr((GOAL - a)*T0, 8)))

# ---------------------------------------------------------------- X2
print('\n== X2 layout IV with R109 Theorem 1 rho3 = .00055 (constant 4)')
a4 = alpha('.032632', '0', F('.00055'))
drop = alpha('.032632', '0', F('.0019321')) - a4
chk('alpha_IV(.00055) < alpha_IV(.0019321) - .000345', drop > F('.000345'), 'alpha %s, drop %s' % (mp.nstr(a4, 14), mp.nstr(drop, 8)))

# ---------------------------------------------------------------- X3
print('\n== X3 constants')
base = mp.pi**2 * 2 * 2 * 32
c_old = base * (F(3)*3*18**2) ** (F(1)/4)
c_new = base * (F(4)*3*24**2) ** (F(1)/4)
chk('pi^2*2*2*(3*3*18^2)^(1/4)*32 < 2^14', c_old < 2**14, mp.nstr(c_old, 8))
chk('pi^2*2*2*(4*3*24^2)^(1/4)*32 < 2^14 (D3 <= 4*3^(.00055n); mixed 3*4 = 12, 2J*12 = 24)', c_new < 2**14, mp.nstr(c_new, 8))
chk('8*pi < 32 and 8*pi*(T+1) >= 2 + 8*pi*T', 8*mp.pi < 32 and 8*mp.pi*(T1 + 1) >= 2 + 8*mp.pi*T1)
chk('floor in m: 14(1-h) < 1 bit', 14*(1 - h) < 1, mp.nstr(14*(1-h), 8))
chk('final-block factor: z/L > 1/4 and 2^(z/L) < 2', z/L > F('.25') and 2**(z/L) < 2, 'z/L %s' % mp.nstr(z/L, 10))

# ---------------------------------------------------------------- X4
print('\n== X4 discards and allowance')
k2 = 2 / LN2
s21 = k2 * (F('.006')/L)**2 / F('.0341')
chk('(21) saving (2/ln2)(.006/L)^2/.0341 > .00121259', s21 > F('.00121259'), mp.nstr(s21, 10))
s21iv = k2 * (F('.006')/L)**2 / F('.032632')
chk('(21) saving at layout IV larger', s21iv > s21, mp.nstr(s21iv, 10))
s109 = k2 * (F('.0065')*p)**2 * 26
chk('R109 a_m discard (2/ln2)(.0065p)^2*26 > .00126173', s109 > F('.00126173'), mp.nstr(s109, 10))
s22 = k2 * F('.021')**2
chk('(22) saving 2(.021)^2/ln2 > .00127245', s22 > F('.00127245'), mp.nstr(s22, 10))
hh = H2(F('.63241'))
chk('H2(.63241) = .948803640827858 < .948803641', hh < F('.948803641') and abs(hh - F('.948803640827858')) < F('1e-15'), mp.nstr(hh, 18))
need = h - GOAL
chk('min saving .00121259 exceeds h - .9488094 by > .00006646', F('.00121259') - need > F('.00006646'), mp.nstr(F('.00121259') - need, 10))
chk('moment allowance: .006 + .021L < .04 (R107) and .0065 + .021L < .04 (R109)', F('.006') + F('.021')*L < F('.04') and F('.0065') + F('.021')*L < F('.04'),
    '%s, %s' % (mp.nstr(F('.006') + F('.021')*L, 10), mp.nstr(F('.0065') + F('.021')*L, 10)))

# ---------------------------------------------------------------- X5
print('\n== X5 R109 ledger row, layout IV')
aIV_out = F('.948806677')
for TT, want in ((T1, F('12.40')), (T0, F('23.81'))):
    pref = 20 + 10*mp.log(TT + 2, 2)
    res = (GOAL - aIV_out) * TT
    chk('T = %s: reserve %s - prefactor lg(2^20 (T+2)^10) %s > %s' % (mp.nstr(TT, 6), mp.nstr(res, 7), mp.nstr(pref, 7), want), res - pref > want, 'margin %s' % mp.nstr(res - pref, 8))
pref14 = 14 + 10*mp.log(T0 + 2, 2)
print('  with our 2^14 recount at T0: margin %s bits' % mp.nstr((GOAL - aIV_out)*T0 - pref14, 8))

print('\nSUMMARY %d/%d PASS  (%s, %.1fs)' % (sum(RES), len(RES), 'DRY' if DRY else 'FULL', time.time() - t0))
