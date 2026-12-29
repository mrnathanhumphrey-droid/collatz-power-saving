# vr146 launcher (originally run under a 1-core, 1 GB job cap covering gcc and the exe children).
#   --dry : compile; Part A (double and long double) for w <= 20 vs direct enumeration + FFT;
#           Part B (exact NTT) for small w vs exact Python convolution; J_int vs float FFT.
#   --full: Part A at w = 27 (double, long double); Part B at w = 27 with R104's P, Q = 2^43 vs R104 integers.
import sys, os, subprocess, math, time
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
SRC = os.path.join(HERE, 'vr146_j2cert.c'); EXE = os.path.join(HERE, 'vr146_j2cert.exe'); EXEL = os.path.join(HERE, 'vr146_j2cert_ld.exe')
p = math.log(2) / math.log(3)
RES = []
def chk(name, ok, info=''):
    RES.append(bool(ok)); print(('PASS ' if ok else 'FAIL ') + name + ('  ' + info if info else ''), flush=True)
def compile_():
    for exe, extra in ((EXE, []), (EXEL, ['-DLD'])):
        r = subprocess.run(['gcc', '-O2', '-std=c11', '-Wall'] + extra + ['-o', exe, SRC, '-lm'], capture_output=True, text=True)
        print('gcc', os.path.basename(exe), 'rc', r.returncode, r.stderr.strip()[:1500], flush=True)
        if r.returncode: sys.exit(1)
def runA(exe, w):
    r = subprocess.run([exe, 'A', str(w)], capture_output=True, text=True)
    if r.returncode: print(r.stdout, r.stderr); sys.exit(1)
    J = {}; D = {}; cpu = ''
    for l in r.stdout.splitlines():
        s = l.split()
        if s and s[0] == 'A': J[int(s[2])] = float(s[4]); D[int(s[2])] = float(s[6])
        if s and s[0] == 'CPU': cpu = s[1]
    return J, D, cpu
def runB(w, W):
    wf = os.path.join(HERE, 'vr146_W_%d.txt' % w)
    open(wf, 'w').write('\n'.join(str(x) for x in W) + '\n')
    r = subprocess.run([EXE, 'B', str(w), wf], capture_output=True, text=True)
    if r.returncode: print(r.stdout, r.stderr); sys.exit(1)
    out = {}
    for l in r.stdout.splitlines():
        s = l.split()
        if not s or s[0] != 'B': continue
        if s[1] in ('sumA', 'sumA2', 'maxB'): out[s[1]] = int(s[2])
        elif s[1] == 'S_hi': out['S'] = int(s[2]) * 2 ** 128 + int(s[4])
        elif s[1] == 'U_hi': out['U'] = int(s[2]) * 2 ** 128 + int(s[4])
        elif s[1] == 'Bvec': out['Bvec'] = [int(x) for x in s[2:]]
        elif s[1] == 'check': out['check'] = l
    out['cpu'] = [l for l in r.stdout.splitlines() if l.startswith('CPU')]
    return out
def jcount(w):
    x = np.arange(2 ** w, dtype=np.int64); t = x.copy(); j = np.zeros(2 ** w, dtype=np.int64)
    for _ in range(w):
        odd = (t & 1) == 1; j += odd
        t = np.where(odd, (3 * t + 1) >> 1, t >> 1)
    return j
def direct_J(w):
    j = jcount(w); mu = p ** j * (1 - p) ** (w - j)
    f = np.fft.fft(mu); a4 = np.abs(f) ** 4
    return float(a4[1::2].sum()), float(a4.sum()), float(mu.sum())
def Wlist(w, P, Dd, Q):
    return [Q * P ** j * (Dd - P) ** (w - j) // Dd ** w for j in range(w + 1)]

t0 = time.time()
compile_()
if '--dry' in sys.argv:
    JA, DA, _ = runA(EXE, 20); JL, DL, _ = runA(EXEL, 20)
    bad = []; worst = 0
    for w in range(2, 21):
        Jd, Dd_, ms = direct_J(w)
        rel = abs(JA[w] - Jd) / Jd; worst = max(worst, rel)
        if rel > 1e-11 or abs(DA[w] - Dd_) > 1e-11: bad.append((w, JA[w], Jd))
    chk('A1 Part A (double) J2(w), D2(w) = direct enumeration+FFT, w=2..20', not bad, 'max rel %.2e %s' % (worst, bad[:2]))
    dl = max(abs(JA[w] - JL[w]) / JL[w] for w in range(2, 21))
    chk('A2 double vs long double agree, w<=20', dl < 1e-13, 'max rel %.2e' % dl)
    P_ = 630929753571; DD = 10 ** 12
    okB = True; info = []
    for w in (4, 6, 8, 9):
        Q = 2 ** 31; W = Wlist(w, P_, DD, Q)
        out = runB(w, W); n = 2 ** w
        j = jcount(w); A = [W[int(k)] for k in j]
        Bx = [sum(A[y] * A[(x - y) % n] for y in range(n)) for x in range(n)]
        S = sum(b * b for b in Bx); U = sum((Bx[x] + Bx[x + n // 2]) ** 2 for x in range(n // 2))
        ok = (out['sumA'] == sum(A) and out['sumA2'] == sum(a * a for a in A) and out['maxB'] == max(Bx)
              and out['Bvec'] == Bx and out['S'] == S and out['U'] == U)
        okB = okB and ok; info.append('w%d:%s' % (w, 'ok' if ok else 'BAD'))
    chk('B1 Part B exact = Python exact convolution (sumA, sumA2, maxB, all B_x, S, U)', okB, ' '.join(info))
    okJ = True; info = []
    for w in (12, 16, 20):
        Q = 2 ** 31; W = Wlist(w, P_, DD, Q); out = runB(w, W); n = 2 ** w
        Jint = (n * out['S'] - (n // 2) * out['U']) / Q ** 4
        j = jcount(w); A = np.array([W[k] for k in range(w + 1)], dtype=np.float64)[j]
        f = np.fft.fft(A / Q); Jf = float((np.abs(f) ** 4)[1::2].sum())
        ok = abs(Jint - Jf) / Jf < 1e-9; okJ = okJ and ok; info.append('w%d %.10g/%.10g' % (w, Jint, Jf))
    chk('B2 Part B (nS-(n/2)U)/Q^4 = float FFT primitive 4th moment', okJ, ' '.join(info))
    print(out['check'])
    print('\nSUMMARY %d/%d PASS (DRY, %.1fs)' % (sum(RES), len(RES), time.time() - t0))
else:
    w = 27
    JA, DA, cA = runA(EXE, w); print('Part A double CPU', cA, flush=True)
    JL, DL, cL = runA(EXEL, w); print('Part A long double CPU', cL, flush=True)
    print('J2(n): ' + ', '.join('%d:%.10g' % (n, JA[n]) for n in range(20, 28)))
    need = (2 ** 0.00000233 - 1) * 2 ** (26 * 0.00000233)
    chk('A3 true J2(27) (double) < (2^rho2-1)2^(26 rho2) = %.12g' % need, JA[27] < need, 'J2(27) = %.15g, margin %.3e' % (JA[27], need - JA[27]))
    chk('A4 double vs long double J2(27)', abs(JA[27] - JL[27]) / JL[27] < 1e-12, '%.15g vs %.15g' % (JA[27], JL[27]))
    chk('A5 D2(27) < 3 (base of R104 Lemma 1)', DA[27] < 3, 'D2(27) = %.12g' % DA[27])
    P_ = 630929753571; DD = 10 ** 12; Q = 2 ** 43
    W = Wlist(w, P_, DD, Q)
    Wast = [18, 30, 52, 90, 154, 263, 450, 769, 1315, 2249, 3845, 6573, 11238, 19211, 32842, 56145, 95981, 164080, 280497, 479513,
            819734, 1401345, 2395615, 4095332, 7001016, 11968317, 20459973, 34976555]
    chk('B3 W_j list = R104 (28 values)', W == Wast, '' if W == Wast else str(W))
    out = runB(w, W); n = 2 ** w
    print(out['check']); print('Part B', out['cpu'], flush=True)
    ast = dict(sumA=8796016170788, sumA2=3455041749524295070, maxB=749474005754963292,
               S=45155587600790177823488721248334876055625102, U=90311031347250695128010083163096770839358500)
    for k_, v in ast.items():
        chk('B4 %s = R104' % k_, out[k_] == v, 'got %d' % out[k_])
    nSU = n * out['S'] - (n // 2) * out['U']
    chk('B5 nS-(n/2)U = R104', nSU == 9653900644998933549937955879834249927386464256, str(nSU))
    from fractions import Fraction
    Jint = Fraction(nSU, Q ** 4)
    print('J_int = %.24f (R104 .000001612662809918089699)' % float(Jint))
    chk('B6 |J_true^(1/4) - J_int^(1/4)| <= .0000101 (R104 fourth-root error bound)', abs(JA[27] ** .25 - float(Jint) ** .25) <= .0000101,
        'diff %.3e' % abs(JA[27] ** .25 - float(Jint) ** .25))
    print('\nSUMMARY %d/%d PASS (FULL, %.1f min)' % (sum(RES), len(RES), (time.time() - t0) / 60))
