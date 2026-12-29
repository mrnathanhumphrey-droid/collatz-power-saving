# vr145 launcher (originally run under a 1-core, 1 GB job cap covering the gcc and vr145.exe children).
#   --dry          compile, then LAST<=13 configs vs exact J3 (residue space + FFT), plus timing at LAST 14..17
#   --last N       one production run at LAST=N, BEGIN=14, D=8192 with checkpoint file vr145_ckpt_L<N>.txt
import sys, os, subprocess, math, time
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
SRC = os.path.join(HERE, 'vr145_j3cert.c'); EXE = os.path.join(HERE, 'vr145_j3cert.exe')
p = math.log(2) / math.log(3)

def compile_():
    r = subprocess.run(['gcc', '-O2', '-std=c11', '-Wall', '-o', EXE, SRC, '-lm'], capture_output=True, text=True)
    print('gcc rc', r.returncode, r.stderr.strip()[:2000], flush=True)
    if r.returncode != 0: sys.exit(1)

def run(last, begin, d, ck=None):
    args = [EXE, str(last), str(begin), str(d)] + ([ck] if ck else [])
    r = subprocess.run(args, capture_output=True, text=True)
    out = r.stdout
    if r.returncode != 0: print(out, r.stderr); sys.exit(1)
    vals = dict(l.split(' ', 1) for l in out.splitlines() if l and l.split(' ', 1)[0] in ('SUM', 'NORMALIZED', 'UPDATES', 'TABLES'))
    return out, vals

def exact_J3(nmax):
    J = {}; prev = None
    for n in range(1, nmax + 1):
        Mn = 3 ** n; inv2 = pow(2, -1, Mn); nu = np.zeros(Mn)
        if n == 1: nu[1] = 1.0
        else:
            xs = (1 + 3 * np.arange(3 ** (n - 1), dtype=np.int64)) % Mn; np.add.at(nu, xs, prev)
        perm = (np.arange(Mn, dtype=np.int64) * inv2) % Mn
        mu = np.zeros(Mn); cur = nu; wt = p
        for _ in range(80):
            nxt = np.zeros(Mn); nxt[perm] = cur; cur = nxt; mu += wt * cur; wt *= (1 - p)
        prev = mu; a4 = np.abs(np.fft.fft(mu)) ** 4; idx = np.arange(Mn)
        J[n] = float(a4[idx % 3 != 0].sum())
    return J

RES = []
def chk(name, ok, info=''):
    RES.append(ok); print(('PASS ' if ok else 'FAIL ') + name + ('  ' + info if info else ''), flush=True)

t0 = time.time()
compile_()
if '--dry' in sys.argv:
    J = exact_J3(14)
    Q = 2 ** 30
    configs = [(14, 14, 8192), (13, 5, 64), (12, 6, 128), (11, 3, 7), (10, 10, 8192), (9, 1, 3), (13, 13, 100)]
    for last, begin, d in configs:
        out, v = run(last, begin, d)
        if 'OK' not in v.get('TABLES', ''): chk('tables', False, out[:500]); continue
        Jf = 2 * int(v['SUM']) / 2 ** 120; bound = (2 * 3 ** (last - 1)) ** .25 * 16 * last / Q
        ok = abs(J[last] ** .25 - Jf ** .25) <= bound
        chk('LAST %d BEGIN %d D %d: fixed J %.10g vs exact %.10g' % (last, begin, d, Jf, J[last]), ok,
            'fourth-root diff %.2e (bound %.2e)' % (abs(J[last] ** .25 - Jf ** .25), bound))
    # same LAST, different chunk/branch layout: integers differ only by rounding paths; values must agree to the bound
    sums = {}
    for begin, d in ((13, 8192), (8, 100), (4, 9)):
        out, v = run(13, begin, d); sums[(begin, d)] = int(v['SUM'])
    ref = list(sums.values())[0]
    chk('LAST 13 layout independence (3 layouts) within rounding', all(abs(s - ref) / ref < 1e-6 for s in sums.values()),
        ', '.join('%s:%d' % (k, s) for k, s in sums.items()))
    for last in (15, 16, 17):
        out, v = run(last, 14, 8192)
        print('TIMING LAST %d: %s | J %.10g' % (last, v['UPDATES'].strip(), 2 * int(v['SUM']) / 2 ** 120), flush=True)
    print('\nSUMMARY %d/%d PASS (DRY, %.1fs)' % (sum(RES), len(RES), time.time() - t0))
else:
    last = int(sys.argv[sys.argv.index('--last') + 1])
    ck = os.path.join(HERE, 'vr145_ckpt_L%d.txt' % last)
    r = subprocess.run([EXE, str(last), '14', '8192', ck], text=True)
    print('exit', r.returncode, '%.1f min' % ((time.time() - t0) / 60))
