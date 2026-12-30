# vr149 -- independent machine check of R106 Sec.16-17 opposite-prime tangents (re-audit D6). Our own code only.
# W1 regenerate the tangent witness table (E, mu0, B0, Q, k, f, f' by formula and by difference, intercept) for C (t=.718) and B (y=.274)
# W2 f >= rounded tangent on a wide grid (x in [.01, 1.1]); convexity by second differences; k decreasing in beta
# W3 beta-endpoint validity: (1.071T+1)/(c1-1000) <= 1.0711/t and .633T/(B2-1000) <= .6332/y at T = 1.1e8 on the used ranges
# W4 explicit finite allowance (vr148 Z4 formulas) over the variable bands B [.59,13], C [.9,4.21]; (58) with Astra's 4000 and with ours; (12)
import sys, math, time
import mpmath as mp
DRY = '--dry' in sys.argv
t0 = time.time()
mp.mp.dps = 25 if DRY else 40
NG = 400 if DRY else 4000
RES = []
def chk(name, ok, info=''):
    RES.append(bool(ok)); print(('PASS ' if ok else 'FAIL ') + name + (('  ' + info) if info else ''), flush=True)
print('vr149 R106 D6 check  mode=%s  dps=%d  grid=%d' % ('DRY' if DRY else 'FULL', mp.mp.dps, NG))
F = mp.mpf; LN2 = mp.log(2); L = mp.log(3, 2); lg = lambda x: mp.log(x, 2)
c0 = 3 / (2 * LN2)
TPL = {'B': (2, [26,57,77,84,77,57,26], [53,71,78,78,71,53], 2), 'C': (3, [31,61,90,106,114,106,90,61,31], [153,192,192,153], 1)}

def base(name):
    pr, rows, cols, l0 = TPL[name]
    r0, j0 = len(rows), len(cols); n = F(sum(rows)) / 1000
    p = [F(x) / sum(rows) for x in rows]; q = [F(x) / sum(cols) for x in cols]
    if pr == 2: a0lg, h0, l, w, q0 = L, 2, F(1), 3, 2
    else: a0lg, h0, l, w, q0 = F(1), 1, L, 1, 3
    zeta = l * (w + sum(F(1) / q0**k for k in range(1, l0 + 1)))
    P2 = sum(x*x for x in p); Q2 = sum(x*x for x in q); zn = zeta * n
    V1 = zn/4 + F(1)/2 - 1/(4*zn) - l*(w + l0)*n*P2/2
    d = [n*q[j]/2 for j in range(j0)]; aj = [F(j) - F(j0-1)/2 for j in range(j0)]
    T = dict(r0=r0, j0=j0, n=n, p=p, q=q, a0lg=a0lg, h0=h0, P2=P2, Q2=Q2, V1=V1, d=d, aj=aj, tb=F(r0-1)/2)
    # I0: sup assignment of score h0*lg(a0)*x (P = 0, u = v, so I_P = I0); quantile cuts by bisection
    k1 = h0 * a0lg
    def mass(kap): return sum(min(max(kap/k1, -d[j]), d[j]) + d[j] for j in range(j0)) / n
    A = F(0); Pk = F(0)
    for k in range(1, r0):
        Pk += p[k-1]; lo, hi = -k1*max(d) - 1, k1*max(d) + 1
        for _ in range(4 * mp.mp.dps):
            mid = (lo + hi) / 2
            if mass(mid) < Pk: lo = mid
            else: hi = mid
        x = [min(max((lo + hi)/2/k1, -d[j]), d[j]) for j in range(j0)]
        A += -sum(k1*(x[j]**2 - d[j]**2)/2 for j in range(j0)) / n
    T['I0'] = 2*A
    J = F(0); Pk = F(0)
    for k in range(1, r0):
        Pk += p[k-1]; cum = F(0)
        for j in range(j0):
            J -= aj[j] * min(q[j], max(F(0), Pk - cum)); cum += q[j]
    T['J0'] = 2*J
    return T

def at(T, beta):
    r0, j0, n, q, P2, Q2 = T['r0'], T['j0'], T['n'], T['q'], T['P2'], T['Q2']
    s = F(beta) / T['h0']
    E = sum(q[j]**2 * (lg(n*q[j]) - c0) for j in range(j0)) + 2*sum(q[j]*q[k]*lg((j-k)*s) for j in range(j0) for k in range(j))
    R = ((j0-1)*s + n*q[0]) / 2
    mu0 = lg(R/2)
    B0 = n/2 * (E/r0 + (P2 - F(1)/r0)*mu0 + sum(pt**2 * (c0 - lg(n*pt)) for pt in T['p']))
    Q = n**3 / (24*r0*LN2) * sum(q[j]*q[k]*(q[j]**2 + q[k]**2) / ((j-k)*s)**2 for j in range(j0) for k in range(j))
    k = (T['V1'] - B0 + Q - T['I0']) / T['J0']
    return dict(E=E, mu0=mu0, B0=B0, Q=Q, k=k, R=R, s=s)

TB = {n_: base(n_) for n_ in TPL}
CC = {'C': F('1.0711'), 'B': F('.6332')}
X0 = {'C': F('.718'), 'B': F('.274')}
SLOPE = F('.0373954'); ICPT = {'C': F('-.0084650'), 'B': F('-.0022513')}
AST = {'C': dict(E='-.349348596806', mu0='.210497402096', B0='.235305953879', Q='.000031605584', k='.025607508064', f='.018386190790', fp='.037397051726', ic='-.008464892350'),
       'B': dict(E='-.092692089477', mu0='.543588000838', B0='.198864535199', Q='.000005152860', k='.029179266021', f='.007995118890', fp='.037395439817', ic='-.002251231620')}
def f(name, x): return x * at(TB[name], CC[name] / x)['k']
def fp_formula(name, x):
    T = TB[name]; b = CC[name] / x; W = at(T, b); s = W['s']; j0 = T['j0']; n = T['n']
    return W['k'] + (2*W['Q'] + n/(2*LN2) * ((1 - T['Q2'])/T['r0'] + (T['P2'] - F(1)/T['r0']) * ((j0-1)*s) / ((j0-1)*s + n*T['q'][0]))) / T['J0']

# ---------------------------------------------------------------- W1
print('\n== W1 tangent witness table')
for name in ('C', 'B'):
    x = X0[name]; W = at(TB[name], CC[name] / x); A = AST[name]
    fv = f(name, x); fpf = fp_formula(name, x)
    h = mp.mpf(10) ** (-(mp.mp.dps // 3)); fpd = (f(name, x + h) - f(name, x - h)) / (2*h)
    ic = fv - x*fpf
    for key, got in (('E', W['E']), ('mu0', W['mu0']), ('B0', W['B0']), ('Q', W['Q']), ('k', W['k']), ('f', fv), ('fp', fpf), ('ic', ic)):
        chk('%s %s' % (name, key), abs(got - F(A[key])) <= F('6e-13'), 'got %s  Astra %s' % (mp.nstr(got, 14), A[key]))
    chk('%s f\' formula = numerical difference' % name, abs(fpf - fpd) < F('1e-10'), 'diff %s' % mp.nstr(fpf - fpd, 3))
    chk('%s rounding: slope %s <= f\'; intercept %s <= exact' % (name, SLOPE, ICPT[name]), SLOPE <= fpf and ICPT[name] <= ic)
    print('  %s: I0 %s  J0 %s  V(1) %s' % (name, mp.nstr(TB[name]['I0'], 13), mp.nstr(TB[name]['J0'], 13), mp.nstr(TB[name]['V1'], 11)))

# ---------------------------------------------------------------- W2
print('\n== W2 tangent below f on x in [.01, 1.1]; convexity; k decreasing')
for name in ('C', 'B'):
    xs = [F('.01') + (F('1.1') - F('.01')) * i / NG for i in range(NG + 1)]
    fv = [f(name, x) for x in xs]
    gaps = [fv[i] - (SLOPE*xs[i] + ICPT[name]) for i in range(len(xs))]
    mi = min(range(len(gaps)), key=lambda i: gaps[i])
    chk('%s f(x) >= .0373954x %s on grid' % (name, ICPT[name]), gaps[mi] >= 0, 'min gap %s at x = %s' % (mp.nstr(gaps[mi], 6), mp.nstr(xs[mi], 6)))
    sd = [fv[i-1] - 2*fv[i] + fv[i+1] for i in range(1, len(fv) - 1)]
    chk('%s convex (second differences > 0)' % name, min(sd) > 0, 'min %s' % mp.nstr(min(sd), 4))
    lo, hi = (F('.59'), F(13)) if name == 'B' else (F('.9'), F('4.21'))
    bs = [lo + (hi - lo) * i / NG for i in range(NG + 1)]
    ks = [at(TB[name], b)['k'] for b in bs]
    chk('%s k decreasing on [%s, %s]; sup k = k(%s) < .05' % (name, lo, hi, lo), all(ks[i+1] < ks[i] for i in range(len(ks) - 1)) and ks[0] < F('.05'),
        'k(lo) %s  k(hi) %s' % (mp.nstr(ks[0], 8), mp.nstr(ks[-1], 8)))

# ---------------------------------------------------------------- W3
print('\n== W3 beta endpoint validity at T = 1.1e8')
T = F(110000000)
ok = True; worst = None
for i in range(NG + 1):
    t = F('.0975') + (F('1.1') - F('.0975')) * i / NG
    lhs = (F('1.071')*T + 1) / (t*T - 1000); rhs = F('1.0711') / t
    if lhs > rhs: ok = False
    m_ = rhs - lhs
    if worst is None or m_ < worst[0]: worst = (m_, t)
chk('C: (1.071T+1)/(c1-1000) <= 1.0711/t for t in [.0975, 1.1]', ok, 'least margin %s at t = %s' % (mp.nstr(worst[0], 5), mp.nstr(worst[1], 5)))
ok = True; worst = None
for i in range(NG + 1):
    y = F('.0499') + (F('1.1') - F('.0499')) * i / NG
    lhs = F('.633')*T / (y*T - 1000); rhs = F('.6332') / y
    if lhs > rhs: ok = False
    m_ = rhs - lhs
    if worst is None or m_ < worst[0]: worst = (m_, y)
chk('B: .633T/(B2-1000) <= .6332/y for y in [.0499, 1.1]', ok, 'least margin %s at y = %s' % (mp.nstr(worst[0], 5), mp.nstr(worst[1], 5)))

# ---------------------------------------------------------------- W4
print('\n== W4 explicit finite allowance over the variable bands (vr148 Z4 formulas)')
delta1 = 1/(4*LN2) - (2*LN2 - F('1.25'))/LN2
A1 = 2*(delta1 + (mp.pi**2/6 - 1) / (9*LN2))
DMIN = {'B': F('5e6'), 'C': F('2.8e7')}
for _a in sys.argv[1:]:
    if _a.startswith('--dmin='):
        for _kv in _a[7:].split(','):
            _k, _v = _kv.split('='); DMIN[_k] = F(_v)
print('  n0red copy: DMIN used', {k: mp.nstr(v, 10) for k, v in DMIN.items()})     # D > B2 - 1000 > .0499T - 1000; D > c1 - 1000 > .2549T - 1000 (only enters (r0+1)/D terms)
CERR = {}
for name in ('B', 'C'):
    Tm = TB[name]; r0, j0, n = Tm['r0'], Tm['j0'], Tm['n']
    lo, hi = (F('.59'), F(13)) if name == 'B' else (F('.9'), F('4.21'))
    epsD = F(j0*(2*r0 + 1)) / n
    Rhi = at(Tm, hi)['R']; Rlo = at(Tm, lo)['R']
    supU = 2*max(F(0), lg(2*(Rhi + F(r0 + 1)/DMIN[name]))) + 4/(n*LN2)
    A2 = n/(2*r0) * epsD * supU
    A3 = n/2 * (Tm['P2'] - F(1)/r0) * (r0 + 1) / (Rlo * LN2)
    tmax = F(r0 - 1)/2; k1 = Tm['h0']*Tm['a0lg']; dmax = max(Tm['d']) + F(r0 + 1)/DMIN[name]; half = F(j0 - 1)/2
    ksup = at(Tm, lo)['k']
    sc = [(k1*dmax, k1), (ksup*half, 0), (ksup*half, 0), (k1*dmax, k1), (F('.2')*half, 0)]
    A4 = sum(2*epsD*tmax*sm + tmax*lip/2 for sm, lip in sc)
    A5 = lg(r0)
    CERR[name] = A1 + A2 + A3 + A4 + A5
    chk('%s allowance over beta in [%s, %s] < 4000' % (name, lo, hi), CERR[name] < 4000,
        'A1 %.2f A2 %.1f A3 %.3f A4 %.1f A5 %.2f -> %.1f' % (float(A1), float(A2), float(A3), float(A4), float(A5), float(CERR[name])))
kB = at(TB['B'], F('.59'))['k']; kC = at(TB['C'], F('.9'))['k']
ast58 = 100 + 4000/TB['C']['J0'] + 4000/TB['B']['J0'] + 1
our58 = 1000*(kB + kC) + CERR['C']/TB['C']['J0'] + CERR['B']/TB['B']['J0'] + 1
chk('(58) with Astra\'s 4000/D: 100 + 4000/J_C + 4000/J_B + 1 < 2000', ast58 < 2000, mp.nstr(ast58, 8))
chk('(58) with our allowances and 1000*sup k: < 2000', our58 < 2000, '%s  (1000 sup k = %s)' % (mp.nstr(our58, 8), mp.nstr(1000*(kB + kC), 6)))
v12 = SLOPE*F('.99406') + ICPT['C'] + ICPT['B']
chk('(12): .0373954*.99406 - .0084650 - .0022513 = .026456971324', abs(v12 - F('.026456971324')) < F('1e-15'), mp.nstr(v12, 14))

print('\nSUMMARY %d/%d PASS  (%s, %.1fs)' % (sum(RES), len(RES), 'DRY' if DRY else 'FULL', time.time() - t0))
