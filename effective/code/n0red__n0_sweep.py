# n0_sweep -- R110 §8.7 template-U side-condition sweep (rescaled application) over every integer X in [LO, HI].
# Our own integer/Fraction implementation, modelled on vr147 Y1 (not run, not edited). --dry: every 97th X.
# Quantities (all must be > 0):  m: .03847D - m'   v: .0843D - (K'-x'-g')   lo: ceil(px') - .59D   hi: .6305D - floor(px' + .010X)
# with D = 1000 floor(X/1000), m' = 14 floor(X/364), K' = X+m', x' = ceil(K'-.084X), g' = .000134X.
import sys, time
from decimal import Decimal as Dm, getcontext
from fractions import Fraction as Fr
getcontext().prec = 60
DRY = '--dry' in sys.argv
args = [a for a in sys.argv[1:] if not a.startswith('--')]
LO = int(args[0]) if len(args) > 0 else 77800000
HI = int(args[1]) if len(args) > 1 else 110000009
t0 = time.time()
LD = Dm(3).ln() / Dm(2).ln(); PD = 1 / LD
SC = 10 ** 40
pn = int((PD * SC).to_integral_value(rounding='ROUND_FLOOR'))   # p in (pn/SC, (pn+1)/SC)
step = 97 if DRY else 1
print('n0_sweep  mode=%s  X in [%d, %d] step %d' % ('DRY' if DRY else 'FULL', LO, HI, step), flush=True)
# integer-scaled quantities (exact): m*100000, v*1000000, lo*100, hi*10000
best = {}
amb = 0; n = 0
for X in range(LO, HI + 1, step):
    D = 1000 * (X // 1000); m = 14 * (X // 364); K = X + m
    x = K - (84 * X) // 1000                       # ceil(K - .084X) = K - floor(.084X)
    a, r_ = divmod(x * pn, SC)
    if r_ == 0 or r_ + x >= SC: amb += 1
    smin = a + 1
    c_, r2 = divmod(x * pn + X * SC // 100, SC)
    if r2 + x >= SC: amb += 1
    smax = c_
    vals = (('m', 3847 * D - 100000 * m), ('v', 84300 * D - 1000000 * (K - x) + 134 * X), ('lo', 100 * smin - 59 * D), ('hi', 6305 * D - 10000 * smax))
    for k_, v in vals:
        if k_ not in best or v < best[k_][0]: best[k_] = (v, X)
    n += 1
SCALE = {'m': 100000, 'v': 1000000, 'lo': 100, 'hi': 10000}
ok = amb == 0
print('rounding ambiguities: %d' % amb)
for k_ in ('m', 'v', 'lo', 'hi'):
    v, X = best[k_]
    print('%-3s minimum %s at X = %d   %s' % (k_, str(Dm(v) / Dm(SCALE[k_])), X, 'PASS' if v > 0 else 'FAIL'))
    ok = ok and v > 0
print('\nSUMMARY %s  (%d values of X, %s, %.1fs)' % ('PASS' if ok else 'FAIL', n, 'DRY' if DRY else 'FULL', time.time() - t0))
