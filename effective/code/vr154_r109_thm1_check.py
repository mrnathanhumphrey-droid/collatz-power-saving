# vr154 -- fresh check of the R109 Theorem 1 proof structure (re-audit B6). Our own code only.
# U1 (15)/(16): f_n(i) = phi_n(2^i) by the scalar recursion (exact complex, from nu_{3,n-1}) equals the FFT of nu_{3,n}
# U2 half-period: f_n(i + 3^{n-1}) = conj f_n(i); 2 is a primitive root mod 3^n; J_3(n) = 2 sum_{i<3^{n-1}} |f_n(i)|^4
# U3 (18): J_3(n) <= J_3(k) D_3(n-k) for all 1 <= k <= n
# U4 the rounding ledger arithmetic: 7.2/Q decomposition, e_n <= 16n/Q, e_25 < 5e-7, (2*3^24)^(1/4)*5e-7 < .000434, (20)
# U5 the rate passage: b3 = 3^.00055, (b3-1) b3^24 > .00061324830, surplus over (20), base D_3(24) < 2.2 < 4
import sys, time, math
import numpy as np
import mpmath as mp
DRY = '--dry' in sys.argv
t0 = time.time()
NT = 8 if DRY else 11
mp.mp.dps = 40
p = 1 / math.log2(3)
RES = []
def chk(name, ok, info=''):
    RES.append(bool(ok)); print(('PASS ' if ok else 'FAIL ') + name + (('  ' + info) if info else ''), flush=True)
print('vr154 R109 Theorem 1 check  mode=%s  ternary n <= %d' % ('DRY' if DRY else 'FULL', NT))

# ternary laws via the unit-cycle recursion (as vr153)
nu3 = {0: np.array([1.0])}
for n in range(1, NT + 1):
    mod = 3**n; P = 2 * 3**(n-1); prev = nu3[n-1]
    cyc = [1] * P
    for k in range(1, P): cyc[k] = (cyc[k-1] * 2) % mod
    bv = [(prev[(cyc[(k+1) % P] - 1) // 3] if cyc[(k+1) % P] % 3 == 1 else 0.0) for k in range(P)]
    s = 0.0; f = 1.0
    for m in range(1, P + 1): s += f * p * bv[m-1]; f *= (1 - p)
    v0 = s / (1 - (1 - p)**P)
    new = np.zeros(mod); new[cyc[0]] = v0; nxt = v0
    for k in range(P - 1, 0, -1):
        nxt = p * bv[k] + (1 - p) * nxt; new[cyc[k]] = nxt
    nu3[n] = new
phi = {n: np.conj(np.fft.fft(nu3[n])) for n in range(NT + 1)}   # phi_n(b) = sum nu(x) e(+bx/3^n)
D3 = [float(np.sum(np.abs(phi[n])**4)) for n in range(NT + 1)]
J3 = [None] + [D3[n] - D3[n-1] for n in range(1, NT + 1)]

# ---------------------------------------------------------------- U1
print('\n== U1 scalar recursion (16) vs FFT')
worst = 0.0
for n in range(1, NT + 1):
    mod = 3**n; P = 2 * 3**(n-1)
    # f_n(i) = (1-p) f_n(i-1) + p e(2^{i-1}/3^n) f_{n-1}(i-1); solve the cyclic linear recursion exactly around the period
    g = np.array([phi[n-1][pow(2, i - 1, 3**(n-1)) if n > 1 else 0] for i in range(P)], dtype=complex)   # f_{n-1}(i-1)
    w = np.array([np.exp(2j * np.pi * pow(2, (i - 1) % P, mod) / mod) for i in range(P)])
    src = p * w * g                                   # f(i) = (1-p) f(i-1) + src[i]
    # f(0) = sum_{m=0}^{P-1} (1-p)^m src[-m] / (1 - (1-p)^P)
    acc = 0j; fac = 1.0
    for m in range(P): acc += fac * src[(-m) % P]; fac *= (1 - p)
    f = np.zeros(P, dtype=complex); f[0] = acc / (1 - (1 - p)**P)
    for i in range(1, P): f[i] = (1 - p) * f[i-1] + src[i]
    direct = np.array([phi[n][pow(2, i, mod)] for i in range(P)])
    worst = max(worst, float(np.max(np.abs(f - direct))))
    if n == NT: fNT = f
chk('f_n(i) by (16) = phi_n(2^i) by FFT, n <= %d' % NT, worst < 1e-12, 'max diff %.1e' % worst)

# ---------------------------------------------------------------- U2
print('\n== U2 half period and (17)')
ok = True; jd = 0.0
for n in range(1, NT + 1):
    mod = 3**n; P = 2 * 3**(n-1)
    order = next(e for e in range(1, P + 1) if pow(2, e, mod) == 1)
    if order != P or pow(2, P // 2, mod) != mod - 1: ok = False
    fi = np.array([phi[n][pow(2, i, mod)] for i in range(P)])
    if np.max(np.abs(fi[P//2:] - np.conj(fi[:P//2]))) > 1e-12: ok = False
    jd = max(jd, abs(2 * float(np.sum(np.abs(fi[:P//2])**4)) - J3[n]))
chk('ord(2 mod 3^n) = 2*3^(n-1), 2^(3^(n-1)) = -1, f(i+3^(n-1)) = conj f(i)', ok)
chk('J_3(n) = 2 sum_{i<3^(n-1)} |f_n(i)|^4', jd < 1e-12, 'max diff %.1e' % jd)
print('  J_3: ' + ' '.join('%.6f' % J3[n] for n in range(1, NT + 1)))

# ---------------------------------------------------------------- U3
print('\n== U3 primitive-increment inequality (18)')
worst = None; cnt = 0
for n in range(1, NT + 1):
    for k in range(1, n + 1):
        sl = J3[k] * D3[n-k] - J3[n]; cnt += 1
        rel = sl / (J3[k] * D3[n-k])
        if rel < -1e-12: worst = (rel, n, k) if worst is None or rel < worst[0] else worst
        if k < n and (worst is None or rel < worst[0]): worst = (rel, n, k)
chk('J_3(n) <= J_3(k) D_3(n-k) for all 1<=k<=n<=%d (%d cases; k=n is an identity)' % (NT, cnt), worst[0] > -1e-12,
    'least relative slack over k<n %.4f at n=%d k=%d' % worst)

# ---------------------------------------------------------------- U4
print('\n== U4 rounding ledger arithmetic')
Q = mp.mpf(2)**30; P_ = mp.mpf(677455664); pp = 1 / mp.log(3, 2)
chk('|P/Q - p| < 1/(2Q)', abs(P_/Q - pp) < 1/(2*Q), mp.nstr(abs(P_/Q - pp)*Q, 6) + ' /Q')
chk('Q - P = 396286160', Q - P_ == 396286160)
# coefficient error decomposition (my reading): phase 2*pi*p, C rounding sqrt2/2, D rounding p*sqrt2/2, product floor sqrt2, p rounding 1/2
dec = 2*mp.pi*pp + mp.sqrt(2)/2 + pp*mp.sqrt(2)/2 + mp.sqrt(2) + mp.mpf('.5')
chk('coefficient error pieces sum < 7.2 (units 1/Q)', dec < mp.mpf('7.2'), mp.nstr(dec, 6))
inc = (mp.mpf('7.2')*(1 + 16*25/Q) + mp.mpf('.5') + mp.sqrt(2)) / (P_/Q) / Q + mp.mpf('.37')**41
chk('per-level increment < 16/Q (so e_n <= 16n/Q)', inc < 16/Q, '%s /Q' % mp.nstr(inc*Q, 6))
chk('1-p < .37 (warm-up decay)', 1 - pp < mp.mpf('.37'), mp.nstr(1 - pp, 8))
e25 = 16*25/Q
chk('e_25 = 400/Q < 5e-7', e25 < mp.mpf('5e-7'), mp.nstr(e25, 6))
f4 = (2*mp.mpf(3)**24)**(mp.mpf(1)/4) * mp.mpf('5e-7')
chk('(2*3^24)^(1/4) * 5e-7 < .000434', f4 < mp.mpf('.000434'), mp.nstr(f4, 8))
chk('2*3^24 = 564859072962 primitive residues; 3^24 = 282429536481; 3^25 = 847288609443',
    2*3**24 == 564859072962 and 3**24 == 282429536481 and 3**25 == 847288609443)
SUM = mp.mpf(395691190594767717159430801992660)
Jint = 2*SUM / mp.mpf(2)**120
chk('2*SUM/2^120 = .00059536993179429697807700846608', abs(Jint - mp.mpf('.0005953699317942969780770084660884')) < mp.mpf('1e-30'), mp.nstr(Jint, 25))
J25 = (Jint**(mp.mpf(1)/4) + mp.mpf('.000434'))**4
chk('(20): J_3(25) < (J_int^(1/4) + .000434)^4 < .000602015', J25 < mp.mpf('.000602015'), mp.nstr(J25, 12))

# ---------------------------------------------------------------- U5
print('\n== U5 rate passage')
b3 = mp.mpf(3)**mp.mpf('.00055')
chk('b3 = 3^.00055 = 1.00060441934657135234', abs(b3 - mp.mpf('1.00060441934657135234')) < mp.mpf('1e-20'), mp.nstr(b3, 22))
need = (b3 - 1) * b3**24
chk('(b3-1) b3^24 > .00061324830', need > mp.mpf('.00061324830'), mp.nstr(need, 14))
chk('surplus over (20) > .0000112333', need - mp.mpf('.000602015') > mp.mpf('.0000112333'), mp.nstr(need - mp.mpf('.000602015'), 10))
chk('base: D_3(24) ~ 2.1312 < 2.2 < 4 (AUDIT_ASTRA_R109 §6); here D_3(%d) = %.6f < 2.2' % (NT, D3[NT]), D3[NT] < 2.2)
# induction identity: 4 b^(n-1) + 4 J b^(n-25) <= 4 b^n  <=>  J <= (b-1) b^24
chk('induction step reduces exactly to J_3(25) <= (b3-1) b3^24', abs((b3**24 + (b3 - 1)*b3**24) - b3**25) < mp.mpf('1e-35'))

print('\nSUMMARY %d/%d PASS  (%s, %.1fs)' % (sum(RES), len(RES), 'DRY' if DRY else 'FULL', time.time() - t0))
