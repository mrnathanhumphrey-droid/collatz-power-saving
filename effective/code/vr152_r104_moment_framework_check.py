# vr152 -- brute-force check of the R104 fourth-moment framework on small cases (re-audit B2 + B5). Our own code only.
# V1 binary law: recursion (4) vs direct shortcut-map enumeration of starting residues; compatibility mod 2^(n-1)
# V2 ternary law: nu_{3,n} built from X = 2^{-G1}(1 + 3Y) (geometric G1, Y ~ nu_{3,n-1}); compatibility; support in units
# V3 D_q(n) = q^n Pr(X1+X2-X3-X4 = 0 mod q^n) (direct convolution, small n) vs Fourier sum; J_q(n) = D_q(n) - D_q(n-1) >= 0
# V4 Lemma 1 recurrence D_q(n) <= D_q(n-1) + J_q(w) D_q(n-w) for every 1 <= w <= n, q = 2, 3
# V5 waiting-time identity 2^{-u}A(w) = sum_j 3^j 2^{-(G1+..+G_{j+1})} mod 3^s on every word, and Pr(word) <= geometric weight
# V6 block energy (14)-(15): sum_v r(v)^2 <= 2^{-u} D_2(u) and <= 3^{-s} D_3(s) on random blocks and random word subsets
import sys, time, random, math
import numpy as np
DRY = '--dry' in sys.argv
t0 = time.time()
NB = 10 if DRY else 16          # binary levels
NT = 6 if DRY else 8            # ternary levels
UW = 10 if DRY else 12          # word length for V5/V6
NBLK = 20 if DRY else 200       # random blocks
p = 1 / math.log2(3)
rng = random.Random(15204)
RES = []
def chk(name, ok, info=''):
    RES.append(bool(ok)); print(('PASS ' if ok else 'FAIL ') + name + (('  ' + info) if info else ''), flush=True)
print('vr152 R104 moment framework check  mode=%s  binary n<=%d  ternary n<=%d  words u<=%d  blocks %d' % ('DRY' if DRY else 'FULL', NB, NT, UW, NBLK))

def fourier_D(nu):
    f = np.fft.fft(nu)
    return float(np.sum(np.abs(f)**4))

# ---------------------------------------------------------------- V1
print('\n== V1 binary law')
nu2 = {0: np.array([1.0])}
for n in range(1, NB + 1):
    prev = nu2[n-1]; M = 1 << (n-1); new = np.zeros(1 << n)
    a = np.arange(M)
    new[2*a] = (1 - p) * prev[a]
    new[2*a + 1] = p * prev[(3*a + 2) % M]
    nu2[n] = new
worst = 0.0
for n in range(1, min(NB, 14) + 1):
    direct = np.zeros(1 << n)
    for x in range(1 << n):
        t = x; j = 0
        for _ in range(n):
            if t & 1: j += 1; t = (3*t + 1) // 2
            else: t //= 2
        direct[x] = p**j * (1-p)**(n-j)
    worst = max(worst, float(np.max(np.abs(direct - nu2[n]))))
chk('recursion (4) = direct enumeration of starting residues, n <= %d' % min(NB, 14), worst < 1e-15, 'max diff %.2e' % worst)
cw = max(float(np.max(np.abs(nu2[n].reshape(2, -1).sum(axis=0) - nu2[n-1]))) for n in range(1, NB + 1))
chk('compatibility: nu_{2,n} mod 2^(n-1) = nu_{2,n-1}', cw < 1e-14, 'max diff %.2e' % cw)

# ---------------------------------------------------------------- V2
print('\n== V2 ternary law')
nu3 = {0: np.array([1.0])}
for n in range(1, NT + 1):
    mod = 3**n; per = 2 * 3**(n-1)
    prev = nu3[n-1]
    base = np.zeros(mod)                         # law of 1 + 3Y mod 3^n
    for y in range(3**(n-1)):
        base[(1 + 3*y) % mod] += prev[y]
    inv2 = pow(2, -1, mod)
    new = np.zeros(mod)
    xs = np.arange(mod)
    c = 1.0 / (1 - (1-p)**per)
    mult = 1
    for e in range(1, per + 1):                  # G1 = e (mod per), weight p(1-p)^(e-1)/(1-(1-p)^per)
        mult = (mult * inv2) % mod               # 2^{-e}
        new[(xs * mult) % mod] += c * p * (1-p)**(e-1) * base
    nu3[n] = new
tot = max(abs(float(nu3[n].sum()) - 1) for n in range(NT + 1))
chk('ternary laws have mass 1', tot < 1e-12, 'max |mass-1| %.2e' % tot)
cw3 = max(float(np.max(np.abs(nu3[n].reshape(3, -1).sum(axis=0) - nu3[n-1]))) for n in range(1, NT + 1))
chk('compatibility: nu_{3,n} mod 3^(n-1) = nu_{3,n-1}', cw3 < 1e-13, 'max diff %.2e' % cw3)
sup = max(float(nu3[n][np.arange(0, 3**n, 3)].sum()) for n in range(1, NT + 1))
chk('support of nu_{3,n} in the units mod 3^n', sup < 1e-15, 'mass on multiples of 3: %.1e' % sup)

# ---------------------------------------------------------------- V3
print('\n== V3 D_q(n) = q^n Pr(S = 0) and J_q(n) >= 0')
D2 = [fourier_D(nu2[n]) for n in range(NB + 1)]
D3 = [fourier_D(nu3[n]) for n in range(NT + 1)]
def direct_D(nu, q, n):
    mod = q**n
    conv = np.zeros(mod)                          # law of X1 + X2
    for x in range(mod):
        if nu[x]: conv += nu[x] * np.roll(nu, x)
    return mod * float(np.sum(conv * conv))       # Pr(X1+X2 = X3+X4)
dd = max(abs(direct_D(nu2[n], 2, n) - D2[n]) / D2[n] for n in range(1, min(NB, 9) + 1))
dt = max(abs(direct_D(nu3[n], 3, n) - D3[n]) / D3[n] for n in range(1, min(NT, 5) + 1))
chk('D_2(n) Fourier = 2^n Pr(S=0) directly (n <= %d)' % min(NB, 9), dd < 1e-11, 'max rel diff %.1e' % dd)
chk('D_3(n) Fourier = 3^n Pr(S=0) directly (n <= %d)' % min(NT, 5), dt < 1e-11, 'max rel diff %.1e' % dt)
J2 = [None] + [D2[n] - D2[n-1] for n in range(1, NB + 1)]
J3 = [None] + [D3[n] - D3[n-1] for n in range(1, NT + 1)]
chk('J_2(n) >= 0 and J_3(n) >= 0', min(J2[1:]) > -1e-12 and min(J3[1:]) > -1e-12)
# J as the primitive-frequency sum, independently
jp = max(abs(float(np.sum(np.abs(np.fft.fft(nu2[n]))[1::2]**4)) - J2[n]) for n in range(1, NB + 1))
chk('J_2(n) = sum over odd frequencies of |nu^|^4', jp < 1e-11, 'max diff %.1e' % jp)
print('  D_2: ' + ' '.join('%.6f' % x for x in D2))
print('  D_3: ' + ' '.join('%.6f' % x for x in D3))

# ---------------------------------------------------------------- V4
print('\n== V4 Lemma 1 recurrence for every w')
for q, D, J, N in ((2, D2, J2, NB), (3, D3, J3, NT)):
    worst = None; worstp = None; cnt = 0; eqw = 0.0
    for n in range(1, N + 1):
        for w in range(1, n + 1):
            slack = D[n-1] + J[w]*D[n-w] - D[n]
            cnt += 1
            if worst is None or slack < worst[0]: worst = (slack, n, w)
            if w < n:
                rel = slack / (J[w]*D[n-w])            # slack relative to the charged term
                if worstp is None or rel < worstp[0]: worstp = (rel, n, w)
            else:
                eqw = max(eqw, abs(slack))             # w = n is an exact identity
    chk('q=%d: D(n) <= D(n-1) + J(w) D(n-w), all 1<=w<=n<=%d (%d cases)' % (q, N, cnt), worst[0] > -1e-12 * max(D),
        'w=n is an identity (max |slack| %.1e); least slack over w<n: %.4f of the charge J(w)D(n-w) at n=%d w=%d' % (eqw, worstp[0], worstp[1], worstp[2]))

# ---------------------------------------------------------------- V5
print('\n== V5 waiting-time identity and the probability bound')
bad = 0; nw = 0; badp = 0
for u in range(1, UW + 1):
    for word in range(1 << u):
        bits = [(word >> a) & 1 for a in range(u)]
        s = sum(bits)
        if s == 0: continue
        nw += 1
        mod = 3**s
        A = 0; sc = 0
        for a in range(u):                         # A = sum_{odd a} 2^a 3^{s - s_{a+1}}
            sc += bits[a]
            if bits[a]: A += (1 << a) * 3**(s - sc)
        lhs = (A * pow(pow(2, u, mod), -1, mod)) % mod
        odd = [a for a in range(u) if bits[a]][::-1]   # from the right
        G = [u - odd[0]] + [odd[k-1] - odd[k] for k in range(1, s)]
        rhs = 0; acc = 0
        for j in range(s):
            acc += G[j]
            rhs = (rhs + 3**j * pow(pow(2, acc, mod), -1, mod)) % mod
        if lhs != rhs: bad += 1
        pw = p**s * (1-p)**(u-s); pg = 1.0
        for g in G: pg *= p * (1-p)**(g-1)
        if pw > pg * (1 + 1e-12): badp += 1
chk('2^{-u}A(w) = sum 3^j 2^{-(G1..G_{j+1})} mod 3^s on all %d words (u <= %d)' % (nw, UW), bad == 0, 'mismatches %d' % bad)
chk('Pr(word) <= product of geometric weights', badp == 0, 'violations %d' % badp)

# ---------------------------------------------------------------- V6
print('\n== V6 block energy (14)-(15) on random blocks and subsets')
def energy(words):
    # words: list of (A, weight); returns sum over A1+A2=A3+A4 of products = sum_v r(v)^2
    r = {}
    for a1, w1 in words:
        for a2, w2 in words:
            r[a1 + a2] = r.get(a1 + a2, 0.0) + w1 * w2
    return sum(v*v for v in r.values())
worst14 = None; worst15 = None; n15 = 0
for it in range(NBLK):
    u = rng.randint(2, UW)
    s = rng.randint(1, min(u, NT))
    allw = []
    for word in range(1 << u):
        bits = [(word >> a) & 1 for a in range(u)]
        if sum(bits) != s: continue
        A = 0; sc = 0
        for a in range(u):
            sc += bits[a]
            if bits[a]: A += (1 << a) * 3**(s - sc)
        allw.append((A, p**s * (1-p)**(u-s)))
    k = rng.randint(1, len(allw))
    sub = rng.sample(allw, k) if it % 2 else allw
    E = energy(sub)
    r14 = E / (D2[u] / 2**u) if u <= NB else None
    r15 = E / (D3[s] / 3**s)
    if r14 is not None and (worst14 is None or r14 > worst14[0]): worst14 = (r14, u, s, k)
    if worst15 is None or r15 > worst15[0]: worst15 = (r15, u, s, k)
    n15 += 1
chk('(14): energy <= 2^{-u} D_2(u) on %d blocks' % NBLK, worst14[0] <= 1 + 1e-12, 'max ratio %.6f (u=%d s=%d subset %d)' % worst14)
chk('(15): energy <= 3^{-s} D_3(s) on %d blocks' % n15, worst15[0] <= 1 + 1e-12, 'max ratio %.6f (u=%d s=%d subset %d)' % worst15)
# extreme case: the full fixed-count block (every word of length u with s odd bits), all (u, s)
w14 = None; w15 = None; ncase = 0
for u in range(1, UW + 1):
    for s in range(1, min(u, NT) + 1):
        allw = []
        for word in range(1 << u):
            bits = [(word >> a) & 1 for a in range(u)]
            if sum(bits) != s: continue
            A = 0; sc = 0
            for a in range(u):
                sc += bits[a]
                if bits[a]: A += (1 << a) * 3**(s - sc)
            allw.append((A, p**s * (1-p)**(u-s)))
        E = energy(allw); ncase += 1
        if u <= NB:
            r = E / (D2[u] / 2**u)
            if w14 is None or r > w14[0]: w14 = (r, u, s)
        r = E / (D3[s] / 3**s)
        if w15 is None or r > w15[0]: w15 = (r, u, s)
chk('(14) on every full fixed-count block (%d cases)' % ncase, w14[0] <= 1 + 1e-12, 'max ratio %.6f at u=%d s=%d' % w14)
chk('(15) on every full fixed-count block (%d cases)' % ncase, w15[0] <= 1 + 1e-12, 'max ratio %.6f at u=%d s=%d' % w15)

print('\nSUMMARY %d/%d PASS  (%s, %.1fs)' % (sum(RES), len(RES), 'DRY' if DRY else 'FULL', time.time() - t0))
