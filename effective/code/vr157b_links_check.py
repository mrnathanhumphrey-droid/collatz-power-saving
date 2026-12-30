# vr157b -- coverage pass for tier B: every T-dependent deciding inequality of R110 §§4-8, §11, §13-15 (and R109 §§12-15)
# in its exact form from the round text, evaluated at T0 = 114,400,000 (where R110 prints the value) and at tier-B
# T0' = 87,957,781, with each condition's least threshold found by bisection (each is increasing in T).
import sys, time
import mpmath as mp
DRY = '--dry' in sys.argv
mp.mp.dps = 40
t0 = time.time()
RES = []
def chk(name, ok, info=''):
    RES.append(bool(ok)); print(('PASS ' if ok else 'FAIL ') + name + (('  ' + info) if info else ''), flush=True)
print('vr157b tier-B coverage of R110 links  mode=%s' % ('DRY' if DRY else 'FULL'))
F = mp.mpf; L = mp.log(3, 2); p = 1/L
def m_of(T): return 14*(T // 364)
def mIV_of(T): return 14*((32632*T // 1000000) // 14)
def d0_of(T): return (131*T) // 10000          # d0 = .0131T (1,498,640 at T0)
def l_of(T): return (13*T) // 100              # l = floor(.13T)
C = {}
C['(c) IV height slack 1.0401T-(T+.0065T+m_IV)'] = (lambda T: F('1.0401')*T - (T + F('.0065')*T + mIV_of(T)), '110740')
C['(c) direction .218T-m-.0065T-d0-m_IV-3'] = (lambda T: F('.218')*T - m_of(T) - F('.0065')*T - d0_of(T) - mIV_of(T) - 3, '14563867')
C['(c) conservative .218T-3m-.0065T-3'] = (lambda T: F('.218')*T - 3*m_of(T) - F('.0065')*T - 3, '10995627')
C['(d) .084T-2m-2'] = (lambda T: F('.084')*T - 2*m_of(T) - 2, '809618')
C['(e) .00025697T-2000'] = (lambda T: F('.00025697')*T - 2000, '27397.368')
C['(f) same direction .00025697T-2034-L'] = (lambda T: F('.00025697')*T - 2034 - L, '27361.78')
C['(f) independent l-3m-.0065T-2'] = (lambda T: l_of(T) - 3*m_of(T) - F('.0065')*T - 2, '928428')
C['(g) .218T-l-m-.021LT-3'] = (lambda T: F('.218')*T - l_of(T) - m_of(T) - F('.021')*L*T - 3, '1859493.08')
C['(g) .218T-3m-.021LT-3'] = (lambda T: F('.218')*T - 3*m_of(T) - F('.021')*L*T - 3, '7931513.08')
C['§5.2 C (1.0711-1.0401)T-1585(1.0711)/(.255-2/T)'] = (lambda T: F('.031')*T - 1585*F('1.0711')/(F('.255') - F(2)/T), '3539742')
C['§5.2 B (.6332-.63241)T-1000(.6332)/(.051368-1/T)'] = (lambda T: F('.00079')*T - 1000*F('.6332')/(F('.051368') - F(1)/T), '78049')
C['§8 (37a) (.03847-1/26)X-38.47 at X=T-m'] = (lambda T: (F('.03847') - F(1)/26)*(T - m_of(T)) - F('38.47'), None)
C['§8 .0843(X-1000)-.083866X at X=T-m'] = (lambda T: F('.0843')*(T - m_of(T) - 1000) - F('.083866')*(T - m_of(T)), None)
C['§8.5 X/26-16-d0 at X=T-m'] = (lambda T: F(T - m_of(T))/26 - 16 - d0_of(T), '2732113')
C['§8.5 (41) .005T-L-4'] = (lambda T: F('.005')*T - L - 4, '571994.41')
C['§8.6 (.083866*25/26-.079)T-1'] = (lambda T: (F('.083866')*25/26 - F('.079'))*T - 1, '187659')
C['§8.6 .0074171634687X-14-L at X=T-m'] = (lambda T: F('.0074171634687')*(T - m_of(T)) - 14 - L, '815872')
C['(26) a_u slack .0065T-(1-p)(.0131T+32+L)'] = (lambda T: F('.0065')*T - (1-p)*(F('.0131')*T + 32 + L), '190484')
C['§11 .04 allowance (.04-.0065-.021L)T-2'] = (lambda T: (F('.04') - F('.0065') - F('.021')*L)*T - 2, '24684')
C['§15 (71) .072T-(.042L+.0131(1-p))T-(1-p)(32+L)-3'] = (lambda T: F('.072')*T - (F('.042')*L + F('.0131')*(1-p))*T - (1-p)*(32 + L) - 3, '68253')
C['IV W_B > m_IV: floor(.084T)-m_IV-1-m_IV'] = (lambda T: (84*T // 1000) - 2*mIV_of(T) - 1, None)
T0 = 114400000; TB = 87957781
allok = True
for k, (f, printed) in C.items():
    v0 = f(T0); vB = f(TB)
    # least threshold by bisection on [1e6, TB] (conditions are increasing in T; floors make them step, so recheck below)
    lo, hi = 10**5, TB
    if f(lo) > 0: thr = lo
    else:
        while hi - lo > 1:
            mid = (lo + hi) // 2
            if f(mid) > 0: hi = mid
            else: lo = mid
        thr = hi
    ok = vB > 0 and thr < TB
    allok = allok and ok
    pr = '' if printed is None else ' (R110 prints %s)' % printed
    chk(k, ok, 'T0: %s%s | T0\': %s | threshold ~ %s' % (mp.nstr(v0, 12), pr, mp.nstr(vB, 12), thr))
    if printed is not None:
        RES.append(abs(v0 - F(printed)) < max(F(1), F(printed)*F('1e-6')) or v0 > F(printed))
chk('all R110 linear links hold at T0\' = 87,957,781 with thresholds below it', allok)
print('\nSUMMARY %d/%d PASS  (%s, %.1fs)' % (sum(RES), len(RES), 'DRY' if DRY else 'FULL', time.time() - t0))
