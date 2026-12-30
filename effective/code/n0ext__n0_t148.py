# vr148 -- independent machine check of R106 Lemmas 4-5 certificate tables (re-audit D1, note N-RA-1). Our own code only.
# Z1 recompute every Sec.10 table entry from the formulas (22),(24),(25),(28),(35)-(37) at the band's upper endpoint
# Z2 sweep each beta band: surplus > 0 everywhere and minimal at the upper endpoint (Sec.10.6)
# Z3 side conditions: zeta*n in [1,2.4], J0 > 1/2, disjoint starts, nonnegative shifts, |P'| <= .267, score monotonicity, support in [-R,R]
# Z4 explicit finite-error allowance per template (smoothing, total-energy TV, radius, coupling, Laplace) vs raw surplus * Dmin
import sys, math, time
import mpmath as mp
# n0red copy: Dmin overrides via --dmin NAME=VALUE (only change vs vr148)
DRY = '--dry' in sys.argv
t0 = time.time()
mp.mp.dps = 25 if DRY else 40
NB = 5 if DRY else 41
RES = []
def chk(name, ok, info=''):
    RES.append(bool(ok)); print(('PASS ' if ok else 'FAIL ') + name + (('  ' + info) if info else ''), flush=True)
print('vr148 R106 D1 check  mode=%s  dps=%d  beta samples=%d' % ('DRY' if DRY else 'FULL', mp.mp.dps, NB))

CK = {1: -.006, 3: .011, 5: .015, 7: -.015}            # Chebyshev coefficients of (26)
# name: prime, rows, cols, l0, band, u, v, dual, Dmin
TPL = {
 'U':  (2, [61,141,141,61], [128,148,128], 1, ('.59', '.6305'), '.03847', '.0843', True, 10**8),
 'E':  (2, [64,129,129,64], [123,140,123], 1, ('.60', '.81'), '.0494', '.0494', True, 8*10**7),
 'E+': (2, [64,129,129,64], [123,140,123], 1, ('.60', '.85'), '.04705', '.04705', True, 8*10**7),
 'A':  (2, [58,149,149,58], [130,154,130], 1, ('.53', '.557'), '.06965', '.06965', True, 10**8),
 'B':  (2, [26,57,77,84,77,57,26], [53,71,78,78,71,53], 2, ('.59', '3.422'), '.02594', '.02594', False, 10**8),
 'C':  (3, [31,61,90,106,114,106,90,61,31], [153,192,192,153], 1, ('.9', '1.5'), '.02545', '.02545', False, 7*10**7),
}
for _a in sys.argv[1:]:
    if _a.startswith('--dmin='):
        for _kv in _a[7:].split(','):
            _k, _v = _kv.split('='); _t = list(TPL[_k]); _t[8] = int(float(_v)); TPL[_k] = tuple(_t)
print('Dmin used:', {k: TPL[k][8] for k in TPL})
# Astra's printed values (R106 Sec.10)
AST = {
 'U': dict(P2='.2892118420', Q2='.3349671601', V1='.4430134371', E='-2.5970165173', mu0='-2.3320079906', B0='.1530488183', Q='.0005932071', BQ='.1524556112', Om='.0066462349',
           fb='.14898647507', fM1='.02762307170', fM2='.05362194916', db='.12999973046', dM1='.02552817350', dM2='.04781268392',
           I0='.217736185124', IP='.197738061846', J0='1.237623762376', CA='.283708658138', raw='.00020293', Jk=['.150990099010', '.316831683168']),
 'E': dict(P2='.2783564659', Q2='.3346264329', V1='.4378106958', E='-2.3758149293', mu0='-1.9705824532', B0='.1602983574', Q='.0003110615', BQ='.1599872959', Om='.0069561629',
           fb='.13630677506', fM1='.02840408834', fM2='.05118073858', db='.12305860800', dM1='.02600811522', dM2='.04650562610',
           I0='.215977830506', IP='.197043713076', J0='1.300518134715', CA='.270756367646', raw='.00011086', Jk=['.165803108808', '.318652849741']),
 'E+': dict(P2='.2783564659', Q2='.3346264329', V1='.4378106958', E='-2.3295442305', mu0='-1.9010415199', B0='.1629115021', Q='.0002824740', BQ='.1626290281', Om='.0069561629',
           fb='.13630677506', fM1='.02840408834', fM2='.05118073858', db='.12356759322', dM1='.02611153496', dM2='.04670204628',
           I0='.215977830506', IP='.197850232406', J0='1.300518134715', CA='.268103409694', raw='.00012209', Jk=['.165803108808', '.318652849741']),
 'A': dict(P2='.2983150132', Q2='.3355737590', V1='.4427123879', E='-2.7082735687', mu0='-2.5108270336', B0='.1490350930', Q='.0008279374', BQ='.1482071557', Om='.0064856978',
           fb='.15743960840', fM1='.02671721008', fM2='.05504873381', db='.13852127263', dM1='.02403794439', dM2='.04860592040',
           I0='.216966307929', IP='.193363618381', J0='1.188405797101', CA='.287937426923', raw='.00008210', Jk=['.140096618357', '.314009661836']),
 'B': dict(P2='.1639790217', Q2='.1707430644', V1='.5481146865', E='.3769612227', mu0='1.1056780779', B0='.2148156124', Q='.0000023500', BQ='.2148132624', Om='0',
           cuts=['-.09747519379435', '-.06287017919527', '-.02218947501010'], Ms=['.00698423141562', '.01807341109011', '.02617934348345'],
           I0='.204947943957', IP='.204947943957', J0='4.945544554455', CA='.333235369699', raw='.00006605', Jk=['.160891089109', '.439356435644', '.636138613861']),
 'C': dict(P2='.1281915564', Q2='.2531947070', V1='.5528996938', E='-.3434301121', mu0='.2181611871', B0='.2355779899', Q='.0000312602', BQ='.2355467297', Om='0',
           cuts=['-.0805', '-.06325', '-.04075', '-.01425'], Ms=['.00396485507246', '.01024221014493', '.01702481884058', '.02124945652174'],
           I0='.209925362319', IP='.209925362319', J0='4.205797101449', CA='.316962898551', raw='.00039006', Jk=['.067391304348', '.2', '.353623188406', '.430434782609']),
}

class Num:
    def __init__(s, hp):
        s.hp = hp
        s.F = mp.mpf if hp else float
        s.lg = (lambda x: mp.log(x, 2)) if hp else math.log2
        s.ln2 = mp.log(2) if hp else math.log(2)
        s.L = mp.log(3, 2) if hp else math.log2(3)
        s.it = 4 * mp.mp.dps if hp else 70

def Pp(N, X):   # P(X) of (26)
    return N.F('.141')*X - N.F('1.096')*X**3 + N.F('1.92')*X**5 - N.F('.96')*X**7
def Phi(N, X):  # antiderivative
    return N.F('.0705')*X**2 - N.F('.274')*X**4 + N.F('.32')*X**6 - N.F('.12')*X**8

def setup(N, name, beta):
    pr, rows, cols, l0, band, u, v, dual, Dmin = TPL[name]
    F = N.F
    r0, j0 = len(rows), len(cols)
    n = F(sum(rows)) / 1000
    p = [F(x) / sum(rows) for x in rows]; q = [F(x) / sum(cols) for x in cols]
    if pr == 2: a0lg, h0, l, w, q0 = N.L, 2, F(1), 3, 2
    else: a0lg, h0, l, w, q0 = F(1), 1, N.L, 1, 3
    zeta = l * (w + sum(F(1) / q0**k for k in range(1, l0 + 1)))
    P2 = sum(x*x for x in p); Q2 = sum(x*x for x in q)
    zn = zeta * n
    V1 = zn/4 + F(1)/2 - 1/(4*zn) - l*(w + l0)*n*P2/2
    s = F(beta) / h0
    c0 = 3 / (2 * N.ln2)
    E = sum(q[j]**2 * (N.lg(n*q[j]) - c0) for j in range(j0)) + 2*sum(q[j]*q[k]*N.lg((j-k)*s) for j in range(j0) for k in range(j))
    R = F('.63')*F(beta) if dual else ((j0-1)*s + n*q[0]) / 2
    mu0 = N.lg(R/2)
    B0 = n/2 * (E/r0 + (P2 - F(1)/r0)*mu0 + sum(p[t]**2 * (c0 - N.lg(n*p[t])) for t in range(r0)))
    Q = n**3 / (24*r0*N.ln2) * sum(q[j]*q[k]*(q[j]**2 + q[k]**2) / ((j-k)*s)**2 for j in range(j0) for k in range(j))
    tb = F(r0-1)/2
    Om = N.ln2/(4*n) * sum((t-tb)**2 for t in range(r0)) * sum(k*F(c)**2 for k, c in CK.items()) if dual else F(0)
    d = [n*q[j]/2 for j in range(j0)]
    aj = [F(j) - F(j0-1)/2 for j in range(j0)]
    return dict(pr=pr, r0=r0, j0=j0, n=n, p=p, q=q, a0lg=a0lg, h0=h0, l=l, w=w, l0=l0, zeta=zeta, zn=zn, P2=P2, Q2=Q2, V1=V1, s=s, E=E, R=R,
                mu0=mu0, B0=B0, Q=Q, Om=Om, d=d, aj=aj, tb=tb, u=F(u), v=F(v), dual=dual, Dmin=Dmin, beta=F(beta))

def scores(N, T, comb):
    """return per-group (S_j, Y_j)"""
    out = []
    for j in range(T['j0']):
        k1 = T['h0'] * T['a0lg']
        if comb and T['dual']:
            c1 = (T['u'] - T['v']) * T['aj'][j]; sh = T['aj'][j] * T['s']; R = T['R']
            S = (lambda x, k1=k1, c1=c1, sh=sh, R=R: k1*x + c1 - Pp(N, (x + sh)/R))
            Y = (lambda x, k1=k1, c1=c1, sh=sh, R=R: k1*x*x/2 + c1*x - R*Phi(N, (x + sh)/R))
        else:
            S = (lambda x, k1=k1: k1*x); Y = (lambda x, k1=k1: k1*x*x/2)
        out.append((S, Y))
    return out

def assign(N, T, comb):
    """sup_pi int (t - tbar) S dpi via quantile cuts (35)-(36); returns (A, cuts, Ms)"""
    F = N.F; SY = scores(N, T, comb); d = T['d']; n = T['n']
    def xinv(j, kap):
        S = SY[j][0]; lo, hi = -d[j], d[j]
        if kap <= S(lo): return lo
        if kap >= S(hi): return hi
        for _ in range(N.it):
            mid = (lo + hi) / 2
            if S(mid) < kap: lo = mid
            else: hi = mid
        return (lo + hi) / 2
    def mass(kap): return sum(xinv(j, kap) + d[j] for j in range(T['j0'])) / n
    klo = min(SY[j][0](-d[j]) for j in range(T['j0'])) - 1
    khi = max(SY[j][0](d[j]) for j in range(T['j0'])) + 1
    cuts, Ms = [], []
    Pk = F(0)
    for k in range(1, T['r0']):
        Pk += T['p'][k-1]
        lo, hi = klo, khi
        for _ in range(N.it):
            mid = (lo + hi) / 2
            if mass(mid) < Pk: lo = mid
            else: hi = mid
        kap = (lo + hi) / 2
        M = -sum(SY[j][1](xinv(j, kap)) - SY[j][1](-d[j]) for j in range(T['j0'])) / n
        cuts.append(kap); Ms.append(M)
    intS = sum(SY[j][1](d[j]) - SY[j][1](-d[j]) for j in range(T['j0'])) / n
    return sum(Ms) + T['tb'] * intS, cuts, Ms, intS

def Jassign(N, T):
    F = N.F; Jk = []; Pk = F(0)
    for k in range(1, T['r0']):
        Pk += T['p'][k-1]; acc = F(0); cum = F(0)
        for j in range(T['j0']):
            acc -= T['aj'][j] * min(T['q'][j], max(F(0), Pk - cum)); cum += T['q'][j]
        Jk.append(acc)
    return Jk

def surplus(N, T):
    A0, c0_, M0_, i0 = assign(N, T, False)
    AP, cP, MP, iP = assign(N, T, True)
    Jk = Jassign(N, T)
    I0, IP, J0 = 2*A0, 2*AP, 2*sum(Jk)
    CA = (I0 + IP + J0*(T['u'] + T['v'])) / 2
    S = T['V1'] - T['B0'] + T['Q'] - T['Om'] - CA
    return S, dict(I0=I0, IP=IP, J0=J0, CA=CA, Jk=Jk, c0=c0_, M0=M0_, cP=cP, MP=MP, i0=i0, iP=iP)

HP = Num(True); LP = Num(False)
def near(name, got, ref, tol, extra=''):
    g = mp.mpf(got); r = mp.mpf(ref)
    chk(name, abs(g - r) <= tol, 'got %s  Astra %s%s' % (mp.nstr(g, 14), ref, extra))

# ---------------------------------------------------------------- Z1
print('\n== Z1 Sec.10 tables recomputed at the upper band endpoint (dps %d)' % mp.mp.dps)
RAW = {}
for name in TPL:
    T = setup(HP, name, TPL[name][4][1]); A = AST[name]
    S, X = surplus(HP, T); RAW[name] = (S, T, X)
    t10 = mp.mpf('6e-11'); t11 = mp.mpf('6e-12'); t12 = mp.mpf('6e-13')
    near(name + ' P2', T['P2'], A['P2'], t10); near(name + ' Q2', T['Q2'], A['Q2'], t10); near(name + ' V(1)', T['V1'], A['V1'], t10)
    near(name + ' E', T['E'], A['E'], t10); near(name + ' mu0', T['mu0'], A['mu0'], t10); near(name + ' B0', T['B0'], A['B0'], t10)
    near(name + ' Q', T['Q'], A['Q'], t10); near(name + ' B0-Q', T['B0'] - T['Q'], A['BQ'], t10); near(name + ' Omega', T['Om'], A['Om'], t10)
    if T['dual']:
        near(name + ' first b', -X['c0'][0], A['fb'], t11); near(name + ' first M1', X['M0'][0], A['fM1'], t11); near(name + ' first M2', X['M0'][1], A['fM2'], t11)
        near(name + ' dual b', -X['cP'][0], A['db'], t11); near(name + ' dual M1', X['MP'][0], A['dM1'], t11); near(name + ' dual M2', X['MP'][1], A['dM2'], t11)
    else:
        for i, (c, m) in enumerate(zip(A['cuts'], A['Ms'])):
            near(name + ' cut %d' % (i+1), X['c0'][i], c, mp.mpf('6e-15')); near(name + ' M%d' % (i+1), X['M0'][i], m, mp.mpf('6e-15'))
    for i, jv in enumerate(A['Jk']): near(name + ' J_%d' % (i+1), X['Jk'][i], jv, t12)
    near(name + ' I0', X['I0'], A['I0'], t12); near(name + ' I_P', X['IP'], A['IP'], t12); near(name + ' J0', X['J0'], A['J0'], t12)
    near(name + ' combined', X['CA'], A['CA'], t12)
    chk(name + ' mean-zero scores', abs(X['i0']) < mp.mpf(10)**(-mp.mp.dps + 8) and abs(X['iP']) < mp.mpf(10)**(-mp.mp.dps + 8), 'intS %s %s' % (mp.nstr(X['i0'], 3), mp.nstr(X['iP'], 3)))
    r = mp.mpf(A['raw'])
    chk(name + ' raw surplus > Astra floor (and within 1e-8)', r < S < r + mp.mpf('1e-8'), 'got %s' % mp.nstr(S, 15))

# ---------------------------------------------------------------- Z2
print('\n== Z2 beta sweep (double precision, %d points per band)' % NB)
for name in TPL:
    lo, hi = float(TPL[name][4][0]), float(TPL[name][4][1])
    vals = []
    for i in range(NB):
        b = lo + (hi - lo) * i / (NB - 1)
        T = setup(LP, name, repr(b) if i < NB - 1 else TPL[name][4][1])
        vals.append(surplus(LP, T)[0])
    mn = min(vals)
    chk(name + ' surplus > 0 on band, min at upper endpoint', mn > 0 and vals[-1] <= mn + 1e-15,
        'min %.10f at i=%d of %d; endpoint %.10f; lower end %.10f' % (mn, vals.index(mn), NB - 1, vals[-1], vals[0]))

# ---------------------------------------------------------------- Z3
print('\n== Z3 side conditions')
xs = [mp.mpf(-1) + mp.mpf(2) * i / 200000 for i in range(200001)] if not DRY else [mp.mpf(-1) + mp.mpf(2) * i / 20000 for i in range(20001)]
dP = lambda X: mp.mpf('.141') - mp.mpf('3.288')*X**2 + mp.mpf('9.6')*X**4 - mp.mpf('6.72')*X**6
# critical points of dP in y = X^2: -3.288 + 19.2 y - 20.16 y^2 = 0
disc = mp.sqrt(mp.mpf('19.2')**2 - 4*mp.mpf('20.16')*mp.mpf('3.288'))
crit = [(mp.mpf('19.2') - disc)/(2*mp.mpf('20.16')), (mp.mpf('19.2') + disc)/(2*mp.mpf('20.16'))]
cv = [abs(dP(mp.sqrt(y))) for y in crit] + [abs(dP(mp.mpf(0))), abs(dP(mp.mpf(1)))]
chk('Z3 max|P\'| on [-1,1] <= .267 (critical values + endpoints)', max(cv) <= mp.mpf('.267') + mp.mpf('1e-20'), 'values %s' % [mp.nstr(c, 8) for c in cv])
chk('Z3 grid max|P\'| <= .267', max(abs(dP(x)) for x in xs) <= mp.mpf('.267') + mp.mpf('1e-20'))
chk('Z3 max|P| on [-1,1] <= .047 (= sum|c_k|)', max(abs(Pp(HP, x)) for x in xs) <= mp.mpf('.047'))
chk('Z3 four-row score monotonicity 2L - .267/(.63*.53) > 2.36', 2*HP.L - mp.mpf('.267')/(mp.mpf('.63')*mp.mpf('.53')) > mp.mpf('2.36'),
    mp.nstr(2*HP.L - mp.mpf('.267')/(mp.mpf('.63')*mp.mpf('.53')), 8))
for name in TPL:
    T = setup(HP, name, TPL[name][4][0]); Dm_ = TPL[name][8]
    gap = T['beta'] / T['h0'] - max((T['n']*(T['q'][j] + T['q'][j+1]))/2 for j in range(T['j0']-1)) - mp.mpf(1)/Dm_
    shifts = min(T['h0']*(2 - T['n']*x/2) for x in T['q'])
    ok = 1 <= T['zn'] <= mp.mpf('2.4') and gap > 0 and shifts > 0
    info = 'zeta*n %s, start gap %s D, min shift %s D' % (mp.nstr(T['zn'], 6), mp.nstr(gap, 5), mp.nstr(shifts, 5))
    if T['dual']:
        ext = max(T['d'][j] + abs(T['aj'][j])*T['s'] for j in range(T['j0'])) + mp.mpf(T['r0'] + 1)/Dm_
        ok = ok and ext <= T['R']; info += ', support %s <= R %s at band low end' % (mp.nstr(ext, 6), mp.nstr(T['R'], 6))
    chk('Z3 ' + name + ' zeta*n in [1,2.4], disjoint starts, shifts >= 0' + (', support' if T['dual'] else ''), ok, info)
    chk('Z3 ' + name + ' J0 > 1/2', RAW[name][2]['J0'] > mp.mpf('.5'), mp.nstr(RAW[name][2]['J0'], 8))

# ---------------------------------------------------------------- Z4
print('\n== Z4 explicit finite-error allowance (units of 1/D)')
ln2 = HP.ln2
delta1 = 1/(4*ln2) - (2*ln2 - mp.mpf('1.25'))/ln2          # |E lg|1+Z||, Z triangular on [-1,1]
tail = (mp.pi**2/6 - 1) / (9*ln2)                            # sum_{d>=2} 1/(9 d^2 ln2)
A1 = 2*(delta1 + tail)
print('  smoothing per point: |E lg|1+Z|| = %s, tail %s; A1 = %s' % (mp.nstr(delta1, 8), mp.nstr(tail, 8), mp.nstr(A1, 8)))
for name in TPL:
    S, T, X = RAW[name]; Dm_ = T['Dmin']; r0, j0, n = T['r0'], T['j0'], T['n']
    epsD = mp.mpf(j0*(2*r0 + 1)) / n                         # ||mu - mu*||_TV * D
    ext = T['R'] if T['dual'] else T['R'] + mp.mpf(r0 + 1)/Dm_
    diam = 2*ext
    supU = 2*max(mp.mpf(0), mp.log(diam, 2)) + 4/(n*ln2)
    A2 = n/(2*r0) * epsD * supU
    if T['dual']: A3 = mp.mpf(0)
    else:
        Tlo = setup(HP, name, TPL[name][4][0])
        A3 = n/2 * (T['P2'] - mp.mpf(1)/r0) * (r0 + 1) / (Tlo['R'] * ln2)
    tmax = mp.mpf(r0 - 1)/2; k1 = T['h0']*T['a0lg']; dmax = max(T['d']) + mp.mpf(r0 + 1)/Dm_; half = mp.mpf(j0 - 1)/2
    Rlo = setup(HP, name, TPL[name][4][0])['R']
    sc = [(k1*dmax, k1),                                                    # a0-power minimum
          (T['u']*half, 0), (T['v']*half, 0),                               # U and V minima
          (k1*dmax + abs(T['u'] - T['v'])*half + (mp.mpf('.047') if T['dual'] else 0), k1 + (mp.mpf('.267')/Rlo if T['dual'] else 0)),  # combined sup
          (mp.mpf('.2')*half, 0)]                                           # a-saving J0 a/D, a <= .2D
    A4 = sum(2*epsD*tmax*sm + tmax*lip/2 for sm, lip in sc)
    A5 = mp.log(r0, 2)
    Cerr = A1 + A2 + A3 + A4 + A5
    cert = S - Cerr/Dm_
    chk('Z4 ' + name + ' allowance < 4000 (R106 Sec.8.6 claim) and raw - Cerr/Dmin > 0', Cerr < 4000 and cert > 0,
        'A1 %.2f A2 %.1f A3 %.3f A4 %.1f A5 %.2f -> Cerr %.1f/D; tolerance raw*Dmin %.0f; certified surplus %s' %
        (float(A1), float(A2), float(A3), float(A4), float(A5), float(Cerr), float(S*Dm_), mp.nstr(cert, 8)))

npass = sum(RES)
print('\nSUMMARY %d/%d PASS  (%s, %.1fs)' % (npass, len(RES), 'DRY' if DRY else 'FULL', time.time() - t0))
