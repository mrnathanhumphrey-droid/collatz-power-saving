# vr153 -- brute-force check of R104 Lemma 3 (30)-(31), the mixed binary-ternary block energy (re-audit B3). Our own code only.
# For every block length d and every stratum (k, s_k, s_d), k = an argmin of a_v = s_v - p v on [0, d] (first and last argmin both tried):
# Y1 W = t + L r equals d + L(a_d - a_k) and W >= d
# Y2 every monomial 2^v 3^{s_d - s_{v+1}} <= 2^{W-1}; A <= d 2^{W-1}
# Y3 exact energy sum_{A1+A2=A3+A4} prod Pr  <=  2^{-t} D_2(t) * 3^{-r} D_3(r)   (the pre-certificate form of (31))
# D_3 built by the R104 single-cycle recursion (5) solved exactly on the unit cycle; cross-checked with vr152's construction for n <= 8
import sys, time, math
import numpy as np
DRY = '--dry' in sys.argv
t0 = time.time()
DMAX = 9 if DRY else 12
p = 1 / math.log2(3); L = math.log2(3)
RES = []
def chk(name, ok, info=''):
    RES.append(bool(ok)); print(('PASS ' if ok else 'FAIL ') + name + (('  ' + info) if info else ''), flush=True)
print('vr153 R104 Lemma 3 check  mode=%s  d <= %d' % ('DRY' if DRY else 'FULL', DMAX))
def fourier_D(nu): return float(np.sum(np.abs(np.fft.fft(nu))**4))

# binary laws
nu2 = {0: np.array([1.0])}
for n in range(1, DMAX + 1):
    prev = nu2[n-1]; M = 1 << (n-1); new = np.zeros(1 << n); a = np.arange(M)
    new[2*a] = (1 - p) * prev[a]; new[2*a + 1] = p * prev[(3*a + 2) % M]
    nu2[n] = new
D2 = [fourier_D(nu2[n]) for n in range(DMAX + 1)]

# ternary laws via recursion (5) on the single cycle of units under multiplication by 2
nu3 = {0: np.array([1.0])}
for n in range(1, DMAX + 1):
    mod = 3**n; P = 2 * 3**(n-1); prev = nu3[n-1]
    cyc = [1] * P
    for k in range(1, P): cyc[k] = (cyc[k-1] * 2) % mod
    def b(x): return prev[(x - 1) // 3] if x % 3 == 1 else 0.0
    bv = [b(cyc[(k + 1) % P]) for k in range(P)]          # b(y_{k+1})
    # nu(y_0) = sum_{m=1..P} (1-p)^{m-1} p b(y_m) / (1 - (1-p)^P)
    s = 0.0; f = 1.0
    for m in range(1, P + 1):
        s += f * p * bv[m-1]; f *= (1 - p)
    v0 = s / (1 - (1 - p)**P)
    new = np.zeros(mod); new[cyc[0]] = v0
    nxt = v0
    for k in range(P - 1, 0, -1):                          # nu(y_k) = p b(y_{k+1}) + (1-p) nu(y_{k+1})
        nxt = p * bv[k] + (1 - p) * nxt
        new[cyc[k]] = nxt
    nu3[n] = new
D3 = [fourier_D(nu3[n]) for n in range(DMAX + 1)]
chk('ternary laws: mass 1 and compatible', max(abs(nu3[n].sum() - 1) for n in range(DMAX + 1)) < 1e-12 and
    max(float(np.max(np.abs(nu3[n].reshape(3, -1).sum(axis=0) - nu3[n-1]))) for n in range(1, DMAX + 1)) < 1e-13)
VR152_D3 = [1.000000, 1.335027, 1.521754, 1.665981, 1.775153, 1.858273, 1.921683, 1.970366, 2.007827]
chk('D_3(n), n <= 8, agrees with vr152 (independent construction) to 1e-6', all(abs(D3[n] - VR152_D3[n]) < 1e-6 for n in range(min(9, DMAX + 1))),
    ' '.join('%.6f' % D3[n] for n in range(DMAX + 1)))
print('  D_2: ' + ' '.join('%.6f' % x for x in D2))

def energy(words):
    r = {}
    for a1, w1 in words:
        for a2, w2 in words:
            r[a1 + a2] = r.get(a1 + a2, 0.0) + w1 * w2
    return sum(v * v for v in r.values())

for mode in ('first', 'last'):
    print('\n== argmin rule: %s' % mode)
    wbad = 0; degbad = 0; ebad = 0; nstr = 0; worst = (0.0, None)
    for d in range(1, DMAX + 1):
        groups = {}
        for word in range(1 << d):
            bits = [(word >> v) & 1 for v in range(d)]
            s = [0] * (d + 1)
            for v in range(d): s[v+1] = s[v] + bits[v]
            a = [s[v] - p * v for v in range(d + 1)]
            mn = min(a)
            ks = [v for v in range(d + 1) if a[v] <= mn + 1e-12]
            k = ks[0] if mode == 'first' else ks[-1]
            t = k; r = s[d] - s[k]; W = t + L * r
            if abs(W - (d + L * (a[d] - a[k]))) > 1e-9 or W < d - 1e-9: wbad += 1
            A = 0; mx = 0.0
            for v in range(d):
                if bits[v]:
                    mono = (1 << v) * 3**(s[d] - s[v+1]); A += mono
                    mx = max(mx, math.log2(mono))
            if mx > W - 1 + 1e-9 or (A and math.log2(A) > math.log2(d) + W - 1 + 1e-9): degbad += 1
            groups.setdefault((k, s[k], s[d]), []).append((A, p**s[d] * (1 - p)**(d - s[d])))
        for (k, sk, sd), ws in groups.items():
            t = k; r = sd - sk
            bound = (D2[t] / 2**t) * (D3[r] / 3**r)
            E = energy(ws); nstr += 1
            ratio = E / bound
            if ratio > 1 + 1e-12: ebad += 1
            if ratio > worst[0]: worst = (ratio, (d, k, sk, sd))
    chk('[%s] Y1: W = t + Lr = d + L(a_d - a_k) >= d on every word, d <= %d' % (mode, DMAX), wbad == 0, 'violations %d' % wbad)
    chk('[%s] Y2: monomials <= 2^(W-1), A <= d 2^(W-1)' % mode, degbad == 0, 'violations %d' % degbad)
    chk('[%s] Y3: energy <= 2^-t D2(t) 3^-r D3(r) on all %d strata' % (mode, nstr), ebad == 0,
        'violations %d; max ratio %.6f at (d,k,s_k,s_d) = %s' % (ebad, worst[0], worst[1]))

print('\nSUMMARY %d/%d PASS  (%s, %.1fs)' % (sum(RES), len(RES), 'DRY' if DRY else 'FULL', time.time() - t0))
