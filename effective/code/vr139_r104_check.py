# vr139: light numeric witnesses for Astra R104 (refs_L2/astra_r104_2026_12_27), checklist = AUDIT_ASTRA_R104_2026_12_27.md.
# Usage: vr139_r104_check.py [--dry]   (--dry = Z1-Z3 only)
# Does NOT re-run the 2^27 / 3^18 convolution certificates (item B132-c). Checks: binary W_j and sum A, sum A^2 via the
# word<->residue bijection (independent of Astra's array), table arithmetic of (6), rounding ledger (7), (8)/(9) rate
# inequalities, Theorem 2 ledger (23)-(25), thresholds (66), four-block ledger, exceptional-point margins.
# stdlib only; Decimal prec 60; nothing from Astra executed.
import sys, math, time
from decimal import Decimal as Dm, getcontext
getcontext().prec = 60
DRY = "--dry" in sys.argv
NPASS = 0; NFAIL = 0
def check(name, ok, detail=""):
    global NPASS, NFAIL
    if ok: NPASS += 1
    else: NFAIL += 1
    print(("PASS " if ok else "FAIL ") + name + ((" | " + str(detail)) if detail != "" else ""), flush=True)
def info(name, detail): print("INFO " + name + " | " + str(detail), flush=True)
T0 = time.time()
LN2 = Dm(2).ln(); LN3 = Dm(3).ln(); L = LN3 / LN2
def lg(x): return Dm(x).ln() / LN2
def H2(x): return -x * lg(x) - (1 - x) * lg(1 - x)
def s(x, k=16): return str(x)[:k]
p = 1 / L; h = H2(p); z = lg(p / (1 - p))

print("---- Z1 certificate arithmetic (binary bijection sums, table identities)", flush=True)
P_, D_ = 630929753571, 10 ** 12
check("Z1.0 |p - p'| < 5e-13", abs(p - Dm(P_) / D_) < Dm("5e-13"), s(abs(p - Dm(P_) / D_), 12))
W = [(1 << 43) * P_ ** j * (D_ - P_) ** (27 - j) // D_ ** 27 for j in range(28)]
WT = [18, 30, 52, 90, 154, 263, 450, 769, 1315, 2249, 3845, 6573, 11238, 19211, 32842, 56145, 95981, 164080, 280497, 479513, 819734, 1401345, 2395615, 4095332, 7001016, 11968317, 20459973, 34976555]
check("Z1.1 binary W_j = floor(2^43 p'^j (1-p')^(27-j)) = Astra list", W == WT)
sA = sum(math.comb(27, j) * W[j] for j in range(28)); sA2 = sum(math.comb(27, j) * W[j] ** 2 for j in range(28))
check("Z1.2 sum A = 8796016170788 and sum A^2 = 3455041749524295070 (via bijection: #residues with j odd steps = C(27,j))",
      sA == 8796016170788 and sA2 == 3455041749524295070, (sA, sA2))
nb = 1 << 27; Sb = 45155587600790177823488721248334876055625102; Ub = 90311031347250695128010083163096770839358500
check("Z1.3 binary nS - (n/2)U = table", nb * Sb - (nb // 2) * Ub == 9653900644998933549937955879834249927386464256)
Jb = Dm(nb * Sb - (nb // 2) * Ub) / Dm(2) ** 172; Db = Dm(nb * Sb) / Dm(2) ** 172
check("Z1.4 binary J^int = .0000016126628099180897..., D uncorrected < 1.012424", s(Jb, 20).startswith("0.000001612662809918") and Db < Dm("1.012424"), (s(Jb, 20), s(Db, 10)))
check("Z1.5 binary max B <= sum A^2 < NTT modulus 18446744069414584321", 749474005754963292 <= sA2 < 18446744069414584321)
nt = 3 ** 18; St = 8003671673474954976924359112061724551362; Ut = 23979342174361801578073659511536650332864
check("Z1.6 ternary nS - (n/3)U = table", nt * St - (nt // 3) * Ut == 4090236503257909646929307880215719411910439186)
Jt = Dm(nt * St - (nt // 3) * Ut) / Dm(2) ** 160; Dt = Dm(nt * St) / Dm(2) ** 160
check("Z1.7 ternary J^int = .002798653384150692590..., D uncorrected < 2.121645", s(Jt, 21).startswith("0.00279865338415069") and Dt < Dm("2.121645"), (s(Jt, 21), s(Dt, 10)))
check("Z1.8 ternary max B <= sum A^2 < NTT modulus 4611686011430195521", 227653248504504031 <= 2468105416219955350 < 4611686011430195521)
check("Z1.9 NTT root identities: omega^n = 1, omega^(n/q) = table, gcds",
      pow(1213594585890690845, nb, 18446744069414584321) == 1 and pow(1213594585890690845, nb // 2, 18446744069414584321) == 18446744069414584320
      and pow(2772562681482769849, nt, 4611686011430195521) == 1 and pow(2772562681482769849, nt // 3, 4611686011430195521) == 388480319560270357
      and math.gcd(pow(2772562681482769849, nt // 3, 4611686011430195521) - 1, 4611686011430195521) == 1 and math.gcd(nt, 4611686011430195521) == 1 and math.gcd(nb, 18446744069414584321) == 1)

print("---- Z2 rounding ledger (7) and rate inequalities (8)/(9)", flush=True)
e1b = 1 - Dm(sA) / Dm(2) ** 43 + 54 * Dm("5e-13"); einfb = Dm(2) ** -43 + 27 * Dm("5e-13") * Dm("0.631") ** 26
e1t = 1 - Dm(1099204721620) / Dm(2) ** 40 + Dm(36) / Dm("0.63") * Dm("5e-13"); einft = Dm(18) / Dm("0.63") * (Dm(2) ** -40 + Dm(2) ** -125) + Dm(36) / Dm("0.63") * Dm("5e-13")
check("Z2.1 ||E||_1 < .000008738 (bin), < .000279130 (ter); ||E||_inf < 1.138e-13 (bin), < 5.456e-11 (ter)",
      e1b < Dm("0.000008738") and e1t < Dm("0.000279130") and einfb < Dm("1.138e-13") and einft < Dm("5.456e-11"), (s(e1b, 12), s(e1t, 12), s(einfb, 10), s(einft, 10)))
def r4(x): return x.sqrt().sqrt()
fb = r4(nb * e1b ** 3 * einfb); ft = r4(nt * e1t ** 3 * einft)
check("Z2.2 fourth-root errors < .0000101 (bin), < .000824 (ter)", fb < Dm("0.0000101") and ft < Dm("0.000824"), (s(fb, 12), s(ft, 12)))
Jbc = (r4(Jb) + fb) ** 4; Jtc = (r4(Jt) + ft) ** 4
check("Z2.3 corrected J2(27) < .000001614492, J3(18) < .002838975", Jbc < Dm("0.000001614492") and Jtc < Dm("0.002838975"), (s(Jbc, 14), s(Jtc, 14), "ter margin " + s(Dm("0.002838975") - Jtc, 10)))
Dbc = (r4(Db) + fb) ** 4; Dtc = (r4(Dt) + ft) ** 4
check("Z2.4 corrected D2(27), D3(18) < 3", Dbc < 3 and Dtc < 3, (s(Dbc, 10), s(Dtc, 10)))
rb = (Dm(2) ** Dm("0.00000233") - 1) * Dm(2) ** (26 * Dm("0.00000233")); rt = (Dm(3) ** Dm("0.002465") - 1) * Dm(3) ** (17 * Dm("0.002465"))
check("Z2.5 (2^rho2 - 1) 2^(26 rho2) > .000001615102 > J2 bound; (3^rho3 - 1) 3^(17 rho3) > .002839509 > J3 bound",
      rb > Dm("0.000001615102") > Dm("0.000001614492") and rt > Dm("0.002839509") > Dm("0.002838975"), (s(rb, 14), s(rt, 14)))
check("Z2.6 margins > 6.10e-10 (bin), > 5.34e-7 (ter)", rb - Dm("0.000001614492") > Dm("6.10e-10") and rt - Dm("0.002838975") > Dm("5.34e-7"), (s(rb - Dm("0.000001614492"), 10), s(rt - Dm("0.002838975"), 10)))
check("Z2.7 (13) Lemma 1 rate also holds with the computed corrected J (not just the rounded bound)", rb >= Jbc and rt >= Jtc)

print("---- Z3 Theorem 2 ledger (23)-(25)", flush=True)
r2, r3 = Dm("0.00000233"), Dm("0.002465")
g_ = L / 4 - z / 2
check("Z3.1 gamma = .00944864926613258132..., L/4 - z < 0, (z - L/4) p < 1", s(g_, 22).startswith("0.0094486492661325813") and L / 4 - z < 0 and (z - L / 4) * p < 1, s(g_, 22))
cst = g_ * p + lg(1 - p + p * Dm(2) ** (-2 * g_)) / 2
check("Z3.2 c* = .0000144260937130562...", s(cst, 22).startswith("0.0000144260937130562"), s(cst, 22))
t1 = (1 - h) / 52; t2 = r3 / 104; t3 = r2 * (1 - p / 26) / 4; t4 = cst / 26
dn = t1 - t2 - t3 - t4
check("Z3.3 (25) pieces .00096239370791671856, .00002370192307692307, .00000056836474686710, .00000055484975819447",
      s(t1, 22).startswith("0.00096239370791671856") and s(t2, 22).startswith("0.00002370192307692307") and s(t3, 22).startswith("5.6836474686710") and s(t4, 22).startswith("5.5484975819447"),
      (s(t1, 22), s(t2, 22), s(t3, 16), s(t4, 16)))
check("Z3.4 delta_new = .0009375685703347339..., h - delta < .949017958618", s(dn, 22).startswith("0.0009375685703347339") and h - dn < Dm("0.949017958618"), (s(dn, 22), s(h - dn, 20)))
check("Z3.5 high-branch saving z(.633 - p) = .0016015094134504... > delta_new", s(z * (Dm("0.633") - p), 20).startswith("0.0016015094134504") and z * (Dm("0.633") - p) > dn)
check("Z3.6 band: .633*26/25 < .66 and p(T-1)/T > .60", Dm("0.633") * 26 / 25 < Dm("0.66") and p * (1 - Dm(1) / 110000000) > Dm("0.60"))
check("Z3.7 .039 - 1/26 > .0005384615", Dm("0.039") - Dm(1) / 26 > Dm("0.0005384615"))
check("Z3.8 saving fraction of delta* and shortfall .00020855881 at alpha = .94901795881",
      Dm("0.94901795881") - Dm("0.9488094") == Dm("0.00020855881"), s(dn / Dm("0.00114614"), 8))
lim = h - (1 - h) / 52
check("Z3.9 norm-only limit h - (1-h)/52 = .94899313348041391625..., gap to target .00018373348...", s(lim, 22).startswith("0.948993133480413916") and s(lim - Dm("0.9488094"), 14).startswith("0.000183733480"), s(lim, 22))
if not DRY:
    print("---- Z4 thresholds (66)", flush=True)
    for a, T in (("0.94901921", 110000000), ("0.94901811", 10 ** 9), ("0.949017975", 10 ** 10), ("0.94901795881", 10 ** 12)):
        lhs = (Dm(a) - Dm("0.949017958618")) * T; rhs = 30 + 4 * lg(T + 2)
        check("Z4 alpha=%s at T0=%d: margin %s" % (a, T, s(lhs - rhs, 6)), lhs >= rhs)
    print("---- Z5 four-block ledger", flush=True)
    sav1 = 2 / LN2 * Dm("0.006") ** 2 / Dm("0.08"); sav2 = 2 / LN2 * Dm("0.021") ** 2; need = h - Dm("0.9488094")
    check("Z5.1 retained-range savings .00129842.., .0012724570.. > needed .00114612718833..", sav1 > Dm("0.00129842") and sav2 > Dm("0.0012724570") and min(sav1, sav2) > need, (s(sav1, 12), s(sav2, 12), s(need, 16)))
    c35 = 1 + L * ((1 - p) * Dm("0.0375") + Dm("0.021") + (Dm("0.633") - p))
    check("Z5.2 (35) coefficient 1 + L((1-p).0375 + .021 + .633 - p) < 1.059", c35 < Dm("1.059"), s(c35, 10))
    d4 = Dm("0.0375") * (1 - h) - (Dm("1.059") * r3 + Dm("0.0375") * r2) / 4 - Dm("0.000067")
    check("Z5.3 delta_four = .0011570371366876..., exponent < .948798491, reserve > .0000109099",
          s(d4, 19).startswith("0.0011570371366876") and h - d4 < Dm("0.948798491") and Dm("0.9488094") - (h - d4) > Dm("0.0000109099"), (s(d4, 19), s(h - d4, 14), "reserve " + s(Dm("0.9488094") - (h - d4), 14)))
    check("Z5.4 Theorem 4 finite margin at T = 1.1e8: 50 + 10 lg(T+2) < 317.130 and reserve 1199.99 - that > 882.86",
          50 + 10 * lg(110000002) < Dm("317.130") and (Dm("0.9488094") - Dm("0.948798491")) * 110000000 - (50 + 10 * lg(110000002)) > Dm("882.86"))
    check("Z5.5 .0375 < 1/26 (K <= (1+1/26)M)", Dm("0.0375") < Dm(1) / 26)
    print("---- Z6 exceptional-point margins", flush=True)
    up = max(Dm("1.0375") + Dm("0.021") * L, Dm("0.0375") + Dm("0.633") * L)
    check("Z6.1 height upper max(1.0375 + .021L, .0375 + .633L) < 1.071; 8000 g = 1.072 T; margin .000134 - 1.071/8000 = 1.25e-7",
          up < Dm("1.071") and Dm("0.000134") - Dm("1.071") / 8000 == Dm("0.000000125"), s(up, 10))
    check("Z6.2 localization ratios 1.071/.9625 < 1.113 and (1.0375 + .006L)/.9625 < 1.088 with 1.0375 + .006L < 1.04701",
          Dm("1.071") / Dm("0.9625") < Dm("1.113") and Dm("1.0375") + Dm("0.006") * L < Dm("1.04701") and Dm("1.04701") / Dm("0.9625") < Dm("1.088"))
    check("Z6.3 Theorem 5: .039*.9625 - .0375 = .0000375 > 0; band .633/.9625 < .66", Dm("0.039") * Dm("0.9625") - Dm("0.0375") == Dm("0.0000375") and Dm("0.633") / Dm("0.9625") < Dm("0.66"))
    e49 = Dm("0.039") * (1 - Dm("0.0375") - Dm("0.0002")) - Dm("0.0375")
    cA = 1 - Dm("0.039") - Dm("0.66") * L
    e50 = (Dm("0.039") + Dm("0.66") * L) * Dm("0.9248") + Dm("0.000134") - Dm("0.633") * L
    check("Z6.4 Theorem 6: (49) coeff >= .0000297, A-coefficient < 0, (50) coeff > .00033032", e49 >= Dm("0.0000297") and cA < 0 and e50 > Dm("0.00033032"), (s(e49, 10), s(cA, 8), s(e50, 10)))
    check("Z6.5 Theorem 6 b lower: p(1 - .0375) > .60", p * (1 - Dm("0.0375")) > Dm("0.60"), s(p * (1 - Dm("0.0375")), 8))
    sl1 = Dm("0.0375") - (Dm("0.001") + Dm("0.021") + (Dm("0.9625") - Dm("0.951")))
    sl2 = Dm("0.0375") - Dm("0.000134") - Dm("0.021")
    sl3 = Dm("1.0375") - Dm("0.9625") - Dm("0.000134") - 1 - Dm("0.021") + Dm("0.951")
    check("Z6.6 spoiler-region slack coefficients .004 (58), .016366 and .004866 (59)", sl1 == Dm("0.004") and sl2 == Dm("0.016366") and sl3 == Dm("0.004866"), (sl1, sl2, sl3))
    check("Z6.7 cluster charge .0039/4 = .000975 > raw margin .0375(1-h) - (h - .9488094) = .0007305405421...",
          Dm("0.0039") / 4 > Dm("0.0375") * (1 - h) - (h - Dm("0.9488094")) and s(Dm("0.0375") * (1 - h) - (h - Dm("0.9488094")), 15).startswith("0.0007305405421"))
    rat = (Dm("0.951") / L) / Dm("0.979")
    check("Z6.8 region compatible with Theorem 8: C/B = .6129 in [.60,.66], threshold .039*.979 < height .049", Dm("0.60") < rat < Dm("0.66") and Dm("0.039") * Dm("0.979") < Dm("0.049"), s(rat, 8))
print("TOTAL PASS %d FAIL %d  (%.1fs)" % (NPASS, NFAIL, time.time() - T0), flush=True)
