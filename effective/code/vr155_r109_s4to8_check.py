# vr155 -- brute-force checks of R109 Sec.4-8 (re-audit B7). Our own code only.
# T1 Lemma 2: retained words (2*3^{s_j} >= 2^j after each bit); A distinct per (u,b); A <= 2u 3^b; fibers mod 3^b <= 2u+1;
#    Astra's table of retained counts and largest fibers; residue masses dominated pointwise by nu_{3,b}; (21) and (22)
# T2 the example 011011 / 111001 -> A = 170, 89, both 8 mod 81
# T3 Lemma 3 mixed injectivity on random progressions (and a collision one step past the capacity)
# T4 (25)-(26): the smallest step by brute force over multipliers t
# T5 (27): D_I by direct enumeration vs the closed form
# T6 (32)-(34): nested complete-grid bound on small terminal blocks (exact D_2)
# T7 (35) <= (36) on random admissible parameters
import sys, time, math, random
import numpy as np
DRY = '--dry' in sys.argv
t0 = time.time()
UMAX = 12 if DRY else 16
NR = 200 if DRY else 3000
p = 1 / math.log2(3); L = math.log2(3)
h = -(p*math.log2(p) + (1-p)*math.log2(1-p)); z = math.log2(p/(1-p))
rng = random.Random(15509)
RES = []
def chk(name, ok, info=''):
    RES.append(bool(ok)); print(('PASS ' if ok else 'FAIL ') + name + (('  ' + info) if info else ''), flush=True)
print('vr155 R109 Sec.4-8 check  mode=%s  u <= %d  random %d' % ('DRY' if DRY else 'FULL', UMAX, NR))

# ternary laws (unit-cycle recursion)
NT = 10
nu3 = {0: np.array([1.0])}
for n in range(1, NT + 1):
    mod = 3**n; P = 2 * 3**(n-1); prev = nu3[n-1]
    cyc = [1] * P
    for k in range(1, P): cyc[k] = (cyc[k-1] * 2) % mod
    bv = [(prev[(cyc[(k+1) % P] - 1) // 3] if cyc[(k+1) % P] % 3 == 1 else 0.0) for k in range(P)]
    s = 0.0; f = 1.0
    for m_ in range(1, P + 1): s += f * p * bv[m_-1]; f *= (1 - p)
    v0 = s / (1 - (1 - p)**P)
    new = np.zeros(mod); new[cyc[0]] = v0; nxt = v0
    for k in range(P - 1, 0, -1): nxt = p * bv[k] + (1 - p) * nxt; new[cyc[k]] = nxt
    nu3[n] = new
D3 = [float(np.sum(np.abs(np.fft.fft(nu3[n]))**4)) for n in range(NT + 1)]
nu2 = {0: np.array([1.0])}
for n in range(1, 14):
    prev = nu2[n-1]; M = 1 << (n-1); new = np.zeros(1 << n); a_ = np.arange(M)
    new[2*a_] = (1-p) * prev[a_]; new[2*a_+1] = p * prev[(3*a_+2) % M]; nu2[n] = new
D2 = [float(np.sum(np.abs(np.fft.fft(nu2[n]))**4)) for n in range(14)]

# ---------------------------------------------------------------- T1
print('\n== T1 Lemma 2')
def retained(u):
    out = []
    for word in range(1 << u):
        s = 0; ok = True
        for j in range(u):
            s += (word >> j) & 1
            if 2 * 3**s < 2**(j + 1): ok = False; break
        if ok: out.append(word)
    return out
AST = {4: (8, 1), 5: (13, 2), 6: (19, 2), 8: (64, 2), 10: (196, 2), 12: (674, 2), 14: (1994, 2), 16: (7105, 2)}
inj = rng_ok = fib_ok = dom_ok = True; tab = {}; e21 = 0.0; e22 = 0.0
for u in range(1, UMAX + 1):
    words = retained(u)
    byb = {}
    for wd in words:
        pos = [k for k in range(u) if (wd >> k) & 1]; b = len(pos)
        A = sum((1 << pos[j]) * 3**(b - 1 - j) for j in range(b))
        byb.setdefault(b, []).append(A)
    big = 0
    for b, As in byb.items():
        if len(set(As)) != len(As): inj = False
        if max(As) > 2*u*3**b: rng_ok = False
        if b == 0: continue
        fib = {}
        for A in As: fib[A % 3**b] = fib.get(A % 3**b, 0) + 1
        mf = max(fib.values()); big = max(big, mf)
        if mf > 2*u + 1: fib_ok = False
        if b <= NT:
            mod = 3**b; mu = np.zeros(mod); w = p**b * (1-p)**(u-b); inv = pow(pow(2, u, mod), -1, mod)
            for A in As: mu[(A * inv) % mod] += w
            if np.any(mu > nu3[b] * (1 + 1e-12) + 1e-300): dom_ok = False
            # (21), (22) at a random translation and unit, with a random subset
            sub = rng.sample(As, rng.randint(1, len(As))) if len(As) > 1 else As
            th0 = rng.random(); c = rng.choice([x for x in range(1, mod) if x % 3]) if mod > 1 else 1
            js = np.arange(mod)
            th = th0 + c * js / mod
            Pv = np.zeros(mod, dtype=complex)
            for A in sub: Pv += w * np.exp(2j * np.pi * A * th)
            e21 = max(e21, float(np.sum(np.abs(Pv)**4)) / D3[b])
            e22 = max(e22, float(np.sum(np.abs(Pv)**2)) / ((2*u + 1) * mod * len(sub) * w * w))
    tab[u] = (len(words), big)
chk('A_I distinct for fixed (u,b), u <= %d' % UMAX, inj)
chk('0 <= A_I <= 2u 3^b', rng_ok)
chk('fibers mod 3^b have size <= 2u+1', fib_ok)
mism = [(u, tab[u], AST[u]) for u in AST if u <= UMAX and tab[u] != AST[u]]
chk('retained counts and largest fibers equal Astra\'s table (u in %s)' % [u for u in AST if u <= UMAX], not mism, str(mism) if mism else
    ' '.join('%d:%s' % (u, tab[u]) for u in AST if u <= UMAX))
chk('residue masses of 2^-u A_I dominated by nu_{3,b} pointwise (b <= %d)' % NT, dom_ok)
chk('(21): translated unit grid sum of |P_I|^4 <= D_3(b)', e21 <= 1 + 1e-12, 'max ratio %.6f' % e21)
chk('(22): translated grid sum of |P_I|^2 <= (2u+1) 3^b sum w^2', e22 <= 1 + 1e-12, 'max ratio %.6f' % e22)

# ---------------------------------------------------------------- T2
def Aval(bits):
    pos = [k for k, x in enumerate(bits) if x]; b = len(pos)
    return sum((1 << pos[j]) * 3**(b-1-j) for j in range(b))
a1 = Aval([0,1,1,0,1,1]); a2 = Aval([1,1,1,0,0,1])
chk('T2 example: A(011011) = 170, A(111001) = 89, both 8 mod 81', (a1, a2, a1 % 81, a2 % 81) == (170, 89, 8, 8), '%d %d' % (a1, a2))

# ---------------------------------------------------------------- T3
print('\n== T3 Lemma 3')
bad = 0; sharp = 0; tested = 0
for _ in range(NR):
    u0 = rng.choice([-1, 1]) * rng.randint(1, 5000); a = (u0 & -u0).bit_length() - 1
    t = 0; x = abs(u0)
    while x % 3 == 0: x //= 3; t += 1
    b = rng.randint(0, 6); d = rng.randint(0, 6)
    cap = 3**max(b - t, 0) * 2**d
    j0 = rng.randint(-10**6, 10**6)
    seen = {}
    for k in range(cap + 1):
        j = j0 + k * u0
        key = (j % 3**b, (j >> a) % 2**d)     # floor(j/2^a) for negative j via arithmetic shift
        if k < cap and key in seen: bad += 1
        if k == cap and key in seen: sharp += 1
        seen.setdefault(key, k)
    tested += 1
chk('mixed injectivity on %d random progressions of length = capacity' % tested, bad == 0, 'collisions %d' % bad)
chk('capacity is exact: one more term collides in every instance', sharp == tested, '%d of %d' % (sharp, tested))

# ---------------------------------------------------------------- T4, T5
print('\n== T4 smallest step (25)-(26), T5 D_I (27)')
bad4 = 0; bad5 = 0; n45 = 0
while n45 < NR:
    Mexp = rng.randint(4, 22); s = rng.randint(1, 9)
    Y = rng.randint(1, 3**8) * rng.choice([1, -1]); e = rng.randint(1, 3**6)
    if math.gcd(Y, e) != 1 or e % 2 == 0 or e % 3 == 0: continue
    B = ((Y - e) & -(Y - e)).bit_length() - 1 if Y != e else 99
    C = 0; yy = abs(Y)
    while yy % 3 == 0: yy //= 3; C += 1
    if B <= 0 or C <= 0: continue
    n45 += 1
    t_formula = 2**max(Mexp - B, 0) * 3**max(s - C, 0)
    def adm(tt): return (tt * Y) % 3**s == 0 and (tt * (Y - e)) % 2**Mexp == 0
    # admissible multipliers form the ideal of multiples of the minimal one: t_formula admissible, and neither t/2 nor t/3 is
    minimal = adm(t_formula) and not (t_formula % 2 == 0 and adm(t_formula // 2)) and not (t_formula % 3 == 0 and adm(t_formula // 3))
    # plus a direct scan when the search space is small
    if t_formula <= 20000:
        tmin = next(tt for tt in range(1, t_formula + 1) if adm(tt))
        minimal = minimal and tmin == t_formula
    if not minimal: bad4 += 1
    uI = e * t_formula; vI = (t_formula * Y) // 3**s
    # (26)
    v2u = (uI & -uI).bit_length() - 1; v3u = 0; q = uI
    while q % 3 == 0: q //= 3; v3u += 1
    if v2u != max(Mexp - B, 0) or v3u != max(s - C, 0): bad4 += 1
    # T5: D = largest l with l*uI <= 2R-2 and l*|vI| <= 2^X, with X an arbitrary integer bound; closed form floor(2^min(lg((2R-2)/uI), X - lg|vI|))
    m = rng.randint(3, 30); R = 2**(m - 2); X = rng.randint(0, 40)
    Dbrute = min((2*R - 2) // uI, (2**X) // abs(vI))
    lg1 = math.log2((2*R - 2) / uI); lg2 = X - math.log2(abs(vI))
    Dform = math.floor(2**min(lg1, lg2) + 1e-12)
    if Dbrute != Dform: bad5 += 1
chk('T4: smallest admissible multiplier t = 2^{(M-B)+} 3^{(s-C)+}; v2, v3 of u_I as (26) (%d cases)' % n45, bad4 == 0, 'mismatches %d' % bad4)
chk('T5: D_I by enumeration = floor(2^min(gates)) (%d cases)' % n45, bad5 == 0, 'mismatches %d' % bad5)

# ---------------------------------------------------------------- T6
print('\n== T6 nested complete-grid bound (34)')
def block_poly_vals(length, cnt, freqs_den, js, offset_unit):
    # tilted fixed-count block polynomial evaluated at theta = j*unit/2^freqs_den
    vals = np.zeros(len(js), dtype=complex)
    w = p**cnt * (1-p)**(length - cnt)
    for word in range(1 << length):
        bits = [(word >> k) & 1 for k in range(length)]
        if sum(bits) != cnt: continue
        s_ = 0; A = 0
        for k in range(length):
            s_ += bits[k]
            if bits[k]: A += (1 << k) * 3**(cnt - s_)
        vals += w * np.exp(2j * np.pi * A * offset_unit * js / 2**freqs_den)
    return vals
worst6 = 0.0; n6 = 0
for _ in range(25 if DRY else 120):
    a = rng.randint(1, 4); d = rng.randint(1, 4); r0 = rng.randint(1, 4); m = r0 + d + a
    cV = rng.randint(0, a); cS = rng.randint(0, d); cR = rng.randint(0, r0)
    js = np.arange(2**m)
    # phases: V is the last a bits, S the middle d, R0 the first; unit multipliers (odd) for each piece
    uV, uS, uR = [rng.choice(range(1, 2**m, 2)) for _ in range(3)]
    PV = block_poly_vals(a, cV, a, js, uV); PS = block_poly_vals(d, cS, a + d, js, uS); PR = block_poly_vals(r0, cR, m, js, uR)
    lhs = float(np.sum(np.abs(PR)**4 * np.abs(PS)**2 * np.abs(PV)**4))
    XS = (1-h)*d + z*(cS - p*d); XV = (1-h)*a + z*(cV - p*a)
    rhs = D2[r0] * 2**XS * min(D2[a], 2**(4*XV))
    worst6 = max(worst6, lhs / rhs); n6 += 1
chk('T6: sum over 2^m grid |P_R0|^4 |P_S|^2 |P_V|^4 <= D2(m-a-d) 2^X_S min(D2(a), 2^{4X_V}) (%d cases)' % n6, worst6 <= 1 + 1e-9, 'max ratio %.6f' % worst6)

# ---------------------------------------------------------------- T7
print('\n== T7 (35) <= (36)')
rho2 = .00000233; bad7 = 0
for _ in range(NR * 10):
    a = rng.randint(0, 200); d = rng.randint(0, 200)
    aK = rng.uniform(-1, 60); aKad = rng.uniform(-1, aK + 5)
    dsdv = (aK - aKad) / L
    dV = rng.uniform(-a, a) if a else 0.0; dS = dsdv - dV
    XS = (1-h)*d + z*dS; XV = (1-h)*a + z*dV
    e35 = XS/2 + min(rho2*a/4, XV) - rho2*(a + d)/4 - z*aK/L
    e36 = ((1-h)/2 - rho2/4)*d + ((1-h)/2 - rho2/8)*a + z/L
    if e35 > e36 + 1e-9: bad7 += 1
kap = (1-h)/2 - rho2/8; kapd = (1-h)/2 - rho2/4
chk('T7: (35) <= (36) on %d random admissible cases' % (NR*10), bad7 == 0, 'violations %d' % bad7)
chk('kappa = .02502194515583468, kappa_d = .02502165390583468', abs(kap - .02502194515583468) < 1e-15 and abs(kapd - .02502165390583468) < 1e-15,
    '%.17f %.17f' % (kap, kapd))

print('\nSUMMARY %d/%d PASS  (%s, %.1fs)' % (sum(RES), len(RES), 'DRY' if DRY else 'FULL', time.time() - t0))
