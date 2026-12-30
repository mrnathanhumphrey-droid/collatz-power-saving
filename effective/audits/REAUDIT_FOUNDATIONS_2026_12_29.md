# Independent second pass on the remaining foundations of the N₀ chain (2026-12-29)

**Why this file exists.** After the R106–R108 re-audit (REAUDIT_R106_R108_2026_12_29.md, banked at bank140), the remaining banked inputs of the conditional N₀ were listed, with their check status. N₀ here is lg N₀ = 114,400,000, C = 1, least margin 23.816 bits.

The inputs whose *proofs* had been checked only once were:
- B1, the remainder: (10) and the η reduction;
- B2, block energy;
- B3, the mixed estimate;
- B5, the fourth-moment recurrence;
- B6, R109 Theorem 1;
- B7, R109 §§4–8;
- B9, R109 §§15–16.

Items already checked twice: B4 (vr146), B8 (the R109 audit plus our audit of R110), and B10 (re-audit §5 and vr151).

**Method.** Each item got a fresh hand reading from its source paste, plus fresh code of our own (no Astra code run), at 1 core under a 1 GB cap.

## Inventory

| # | Input | Source | Before this pass | This pass |
|---|---|---|---|---|
| B1 | Counting framework: σ(n) > (1+η)lg N ⇒ survivor of length K; (10) s_j ≥ p(j−1); one integer per residue mod 2^K; Bernoulli law; Fejér; factorization | R104 §6 | R104 audit; re-audit §5 (Fejér, factorization, one-per-residue) | **HOLD** (§6 below; vr156 S3) |
| B2 | Block energy (14)–(15) | R104 §6.3 | R104 audit | **HOLD** (§1; vr152) |
| B3 | Mixed estimate (16) = R104 Lemma 3 (30)–(31) | R104 §9.2 | R104 audit §3b | **HOLD** (§2; vr153) |
| B4 | J₂(27), giving ρ₂ = .00000233 | R104 §5 | hand + vr146 bit for bit | twice already |
| B5 | Fourth-moment recurrence (R104 Lemma 1) and the two laws | R104 §§4–5 | R104 audit | **HOLD** (§1; vr152) |
| B6 | R109 Theorem 1, D₃(n) ≤ 4·3^{.00055n} | R109 §3 | R109 audit §3; vr145 integers | **HOLD** (§3; vr154) |
| B7 | R109 §§4–8 (Lemmas 2–4, cluster coordinates, binary charge κ) | R109 | R109 audit §3; R110 Theorem 4 (§6 only) | **HOLD** (§4; vr155) |
| B8 | R109 §§10–14, 17 (reach, adjacency, Lemmas 5–6, Theorems 7–8, covering) | R109 | R109 audit §2; R110 audit (a)–(j); vr144, vr147 | twice already |
| B9 | R109 §§15–16, 19–20 (moment accounting, strata, ledger) | R109 | R109 audit §3; vr144; R110 Q4 | **HOLD** (§5; vr156 S1–S2) |
| B10 | Entropy discards (4) | R107 Lemma 3; R109 §2.1 | R107 audit; re-audit §5; vr151 | twice already |

**Out of the chain:** Evertse–Ferretti, R103's .039 theorem, R108 Theorems 10–11, and R105's ternary certificate (re-audit §5).

## §1 B2 + B5: the fourth-moment framework (R104 §§4–6.3) — HOLD

**Lemma 1, D_q(n) ≤ D_q(n−1) + J_q(w)·D_q(n−w).**
- D = q^n·Pr(X₁ + X₂ − X₃ − X₄ ≡ 0).
- By compatibility, the frequencies divisible by q sum to D(n−1).
- Both events at levels n and n−1 need S_A ≡ 0 mod q^{n−w} (w ≥ 1).
- The difference is the sum over primitive t of Π ν̂_w(±B_j t), which is ≤ J(w) by Hölder, since the units B_j permute the primitive frequencies.
- Averaging gives q^{n−w}·Pr(S_A ≡ 0) = D(n−w).
- (3) ⇔ (2), with the base case from monotonicity.

**The laws.**
- Binary (4): 2a ↦ a and 2a + 1 ↦ 3a + 2, both bijections. From T^{n−w}(x) = (3^s x + A)/2^{n−w}: x = −3^{−s}A + 2^{n−w}3^{−s}y.
- Ternary: splitting X_n gives A + 3^{n−w}·2^{−ΣG}·Z.
- Rounding (7): Σ|Ê|⁴ ≤ n‖E‖₁³‖E‖∞, then Minkowski. For the binary certificate this is now bypassed (vr146: true J₂(27) at exact p). The ternary rounding is superseded by B6.

**(14).** With the count s fixed, −3^{−s} is a common unit, and words correspond one-to-one to residues.

**(15), the waiting-time identity, re-derived.**
- The k-th odd bit from the right carries 3^{k−1}.
- So 2^{−u}A = Σ_j 3^j·2^{−(G₁+…+G_{j+1})}.
- Pr(word) = (the geometric weight) × (1−p)^{leading zeros}.
- The map word ↦ G is injective.
- Both bounds hold for any subset of words, because the weights are nonnegative.

**vr152** (`effective/code/vr152_r104_moment_framework_check.py`, sha256 3cbe2ac5d535d1da158fad683ed66f3081def957ca31fd5d60f6ad0d6df85b27).
- Dry run 17/17, log `vr152_dry_2026_12_29.log`, sha256 05f5ef712f53e7b1e8ef7adb11c93ac1d47039f1782a70b77bb539f9e4f756cb.
- Full run 17/17 (binary n ≤ 16, ternary n ≤ 8, u ≤ 12, 200 blocks), 1.0 s, 0.03 GB. Log `vr152_full_2026_12_29.log`, sha256 f23126e16d8f16ffb30598b0b7d4d85041d312976daaacfef2c7b5857697a8b2.
- The first dry run passed 15/15. I then made two of my own test-design fixes (report the slack for w < n separately; add the full fixed-count blocks) and reran.

| Check | Result |
|---|---|
| (4) against direct shortcut-map enumeration | agrees |
| Ternary law, built independently | mass 1, compatible, units only |
| D = q^n·Pr(S ≡ 0) by direct convolution | holds |
| J as the sum over primitive frequencies | holds |
| D₂(16), D₃(8) | 1.012394, 2.007827 (consistent with D₂(27) = 1.01246 and D₃(24) ≈ 2.13) |
| Lemma 1, every w ≤ n (136 + 36 cases) | holds; least slack over w < n is 24% of the charge |
| Waiting-time identity, all 8,178 words | exact |
| (14)–(15) on 200 random blocks and subsets, and all 68 full fixed-count blocks | hold; max ratio .356 |

## §2 B3: R104 Lemma 3 (30)–(31), the mixed estimate (16) — HOLD

- **(30).** d + L(a_j − a_k) = (j − i) + L(s_j − s_k) − (j − k) = t + Lr, using Lp = 1. It is ≥ d because k is the argmin.
- **The degree.** The monomial log is j − i − 1 + L(a_j − a_{ν+1}) ≤ W − 1, so the degree is ≤ d·2^W.
- **The split.** The left part is 3^r·A_left and the right part is 2^t·A_right.
  - The congruences hold mod 2^t (3^r is a unit) and mod 3^r (2^t is a unit).
  - The tilted weights factor.
  - The quadruples satisfying both relations form a subset of the product of the two collision sets.
  - So the energy is ≤ 2^{−t}D₂(t)·3^{−r}D₃(r), giving 9·2^{−W+ρ₂t+ρ₃Lr}. With R109's D₃, the constant is 12 (re-audit §5: the product is 11,519; with the .70-bit floor in m that needs 2¹⁵, not 2¹⁴ — erratum 2026-12-29; the chain's 2²⁰ is unaffected).
- **Edge cases:** t = 0 and r = 0.
- **Use.** The sieve uses the restricted degree, and an energy bound with the restriction dropped.
- **Earlier audit.** Compared with the R104 audit §3b: agrees.

**vr153** (`effective/code/vr153_r104_mixed_energy_check.py`, sha256 6849182f58f4f79456268d11744de998442dba47cff789716c665836960dc16b).
- Dry run 8/8 (d ≤ 9), log sha256 28c2471199389223ad2c191af052a57be1b767cd08416a88e85fd831564a49fa.
- Full run 8/8 (d ≤ 12), 0.8 s, 0.08 GB, log `vr153_full_2026_12_29.log`, sha256 d40ccf0a58d6bdec2fb8cf3c54022dc2bdce71e0d6646e30a485099b0199a5c3.
- D₃ was built a third, independent way (R104's recursion (5), solved exactly on the unit cycle). It agrees with vr152 for n ≤ 8, and gives D₃(12) = 2.088542.
- On every word and all 484 strata: W = t + Lr = d + L(a_d − a_k) ≥ d; every monomial ≤ 2^{W−1}; and the exact stratum energy ≤ 2^{−t}D₂(t)·3^{−r}D₃(r) (max ratio .356). 0 violations.
- The "last argmin" variant duplicates the first, because p is irrational, so a has no ties.

## §3 B6: R109 Theorem 1 (§§3.1–3.7) — HOLD

- **(14).** φ_n(3b) = φ_{n−1}(b).
- **(15).** Condition on the first trial of G₁:
  - a failure gives Z_n = 2^{−1}Z_n′, which yields φ_n(b);
  - a success gives Z_n = 2^{−1}(1 + 3Z″), which yields e(b/3^n)·φ_{n−1}(b).
- **(16)** is (15) at b = 2^{i−1}.
- **§3.2.** v₃(4^{3^j} − 1) = j + 1, so ord(2 mod 3^n) = 2·3^{n−1}, 2^{3^{n−1}} ≡ −1, and f(i + 3^{n−1}) = conj f(i). The units are exactly the powers of 2, which gives (17).
- **(18).** Z_n = U + 3^{n−k}vZ′_k. Write b = r + 3^k j. Summing over j forces S_U ≡ 0 mod 3^{n−k}. The sum over r is ≤ J₃(k) by Hölder. The weighted prefix tuples give D₃(n−k).
- **§3.4–3.5.** These are the parameters: 3²⁴ half-period, 2·3²⁴ primitive residues, modulus 3²⁵. The chunks partition the half-period. The branch signs (+, −, +) are the half-period relation.
- **§3.6, the rounding.**
  - My decomposition of the coefficient error: phase 2πp, C rounding √2/2, D rounding p√2/2, product floor √2, p rounding ½. Total 7.03 < 7.2 (units of 1/Q).
  - Increment per level: 14.45/Q < 16/Q, so e₂₅ = 3.73e-7 < 5e-7.
  - (2·3²⁴)^{1/4}·5e-7 = .00043347 < .000434.
  - (20): J₃(25) < .000602014.
- **§3.7.** b₃ = 3^{.00055}, and (b₃ − 1)·b₃²⁴ = .000613248307 > .00061324830, with surplus .0000112333. The induction step reduces exactly to J₃(25) ≤ (b₃ − 1)·b₃²⁴. The base D₃(n) < 4 for n < 25 comes from D₃(24) ≈ 2.1312 (AUDIT_ASTRA_R109 §6).
- **Numbers already checked.** vr145 reproduced the integers (19), at levels 24 and 25, bit for bit, and measured the fixed-point gap at ≤ 2.02n/Q against exact J₃ up to level 14.

**vr154** (`effective/code/vr154_r109_thm1_check.py`, sha256 76eef7ae652e2f5306ce22c5bc84787be77c3338834078ed0a1fbe040544be6a).
- Dry run 19/19, log sha256 2c805cc23ab8342db3db7ba3ef829547b6a238dd1c472baae6ef20daf4d699b8. The first dry run also passed 19/19; I then fixed my own slack-reporting line.
- Full run 19/19 (n ≤ 11), 1.2 s, 0.06 GB, log `vr154_full_2026_12_29.log`, sha256 2ed8757fed714a1fa76a3c503d3be845ca490c83bb8c181ffccade4124206961.

| Check | Result |
|---|---|
| (16) solved exactly around the period, against the FFT | agrees to 3.6e-16 |
| Order of 2, half-period, conjugation, and (17) | hold |
| (18), all 66 cases (k = n is an identity) | holds; least slack over k < n is 42% |
| All §3.6 and §3.7 arithmetic | holds |

## §4 B7: R109 §§4–8 — HOLD

- **Lemma 2.**
  - Injectivity via v₂, repeated.
  - At a one at k_j: s_{k_j} = j − 1 ≥ p(k_j − 1), so 2^{k_j}3^{b−j} ≤ 2·3^{b−1}, giving the range ≤ 2u·3^b and fibres ≤ 2u + 1.
  - Gaps from the right give 2^{−u}A = Σ 3^{j−1}2^{−(G₁+…+G_j)}. The geometric probability p^b(1−p)^{u−k₁−b} ≥ the word weight. The map is injective, so the residue masses are dominated pointwise.
  - (21) by the complete-grid congruence. (22) by Cauchy–Schwarz on each fibre.
  - The example: 170 and 89 ≡ 8 mod 81 ✓.
- **Lemma 3.** Equal ternary digits give 3^{(b−t)₊} | k₁ − k₂. The low a binary digits are constant and u₀/2^a is odd, so equal binary digits give 2^d | k₁ − k₂. These are coprime, and the interval is shorter than their product.
- **§6.**
  - (25): (3^{s_j}v, u) = t(Y, e) with t an integer, by primitivity. v integral ⇔ 3^{(s_j−C)₊} | t, and the congruence ⇔ 2^{(K−i−B)₊} | t.
  - (26): e is prime to 6.
  - (27): the two gates. K − i − W_I + min(Ls_j, c) − λ − A* = m − A* − P* − (λ − T − n_I), using a_j = Ls_j − j.
  - (28): J ≤ 2^{m−A*−P*} when D ≥ 1.
- **Lemma 4.** f(y) ≤ (the Δ-average) + (the variation on the arc). An arc of length Δ holds at most J_I consecutive progression indices (R110 Theorem 4), of total weight ≤ Z_I. Then (31) with constant 12 = 3·4.
- **§8.**
  - (32): C(d,s)·w ≤ 1.
  - (33): the D₂ bound, and comparison with the uniform permutation (the grid sum of the uniform law is 1).
  - (34): nested complete grids. P_V depends on j mod 2^a, P_S on j mod 2^{a+d}, and P_{R₀} on j mod 2^m, each over a translated complete grid.
  - (35): (34)^{1/4} plus the cluster factor 2^{X_S/4}, minus the baseline ρ₂m/4, minus z·a_K/L.
  - (36): δ_S + δ_V = (a_K − a_{K−a−d})/L ≤ (a_K + 1)/L. Then the bound z/L − zδ_V/2, and min(X, Y) − Y/2 ≤ X/2.
  - κ = (1−h)/2 − ρ₂/8 = .02502194515583468 and κ_d = .02502165390583468.

**vr155** (`effective/code/vr155_r109_s4to8_check.py`, sha256 a4b989d33181d13096f926c91988676a909020569251aab23c4cb8d6ddfefc78).
- **My own bug, on the record.** The first dry run took 28.5 min: T4 searched for the minimal multiplier by counting up to about 10¹⁰. It finished 15/15 before it was stopped.
- T4 now checks minimality by divisibility: t admissible, t/2 and t/3 not, plus a direct scan when t ≤ 20,000. Dry rerun 15/15 in 0.3 s, log sha256 7dfaf6120260832dff8d5487f0afd894ce9aa10b6893da3a25227fb7693529fd.
- Full run 15/15 (u ≤ 16, 3,000 random cases), 5.4 s, 0.04 GB, log `vr155_full_2026_12_29.log`, sha256 f9c0869aa94ccd57d4d0553bdc66383b9b99f5e37df45129dc2d586db78e1f7a.

| Check | Result |
|---|---|
| Lemma 2 (distinct A, range, fibres ≤ 2u + 1) | holds |
| Astra's retained-word table, u = 4…16 | equal: 8/1, 13/2, 19/2, 64/2, 196/2, 674/2, 1994/2, 7105/2 |
| Pointwise domination by ν₃ (b ≤ 10) | holds |
| (21), (22) | max ratios .356, .333 |
| The example | holds |
| Lemma 3 on 3,000 progressions | injective; the capacity is exact (one more term collides every time) |
| (25)–(26) | exact on 3,000 cases |
| (27) against enumeration | exact on 3,000 cases |
| (34) on 120 small terminal blocks | holds; max ratio .063 |
| (35) ≤ (36) on 30,000 cases | holds |
| κ, κ_d | as above |

## §5 B9: R109 §§15–16 — HOLD

- **(70).**
  - Σt + LΣr′ = T − u + Σw (from W = t + Lr′ = d + w per block). Adding Lb = u + a_u gives T + a_u + Σw.
  - L(Σr′ + b) ≤ Ls_T.
  - Σw ≤ a_l + a_{x*} + a_T + 3, since the minima are ≥ −1.
  - Then ρ₂Σt + ρ₃L(b + Σr′) = ρ₂(T + a_u + Σw) + (ρ₃ − ρ₂)L(b + Σr′) ≤ ρ₃Ls_T + ρ₂(m + a_u + Σw − a_T).
- **(71).** .042L + .0131(1−p) = .07140324525850246, which is < .072 including the constants. a_u ≤ (1−p)(.0131T + 32 + L) is R110's (26) (vr147 Y4).
- **(72)–(73).** Every §15 table entry recomputes:

  | Quantity | Value |
  |---|---|
  | (1−h)r | .00192478741583 |
  | Ternary charge | .000137822593573647 |
  | Binary charge | 6.4344e-8 |
  | α₀ | .948168626709917 |
  | κ·Q_A | .000634595024452 |
  | α_new | .948803221734369 |
  | Reserve | .000006178 |

- **§16.**
  - The constant product is 2·3·π²·(12·26)^{3/4}·4^{1/4}·3^{1/2}·2^{z/L}·4 = 2^{15.88}, far under 2⁸⁰.
  - The (T+2)¹⁶ powers are listed in §16's table.
  - The margin of 2⁸⁰(T₀+2)¹⁶·2^{.948803222T₀} is **198.451 bits** (= R110 audit / vr144 W3).
  - The binding margin of the whole theorem remains layout IV's 23.816 bits.

## §6 B1, the remainder: the η reduction and (10) — HOLD

- **The η reduction.** m = 14⌊T/364⌋ ≤ T/26, so K = T + m ≤ (1 + 1/26)T ≤ (1+η)·lg N, and σ(n) > (1+η)·lg N implies survival for K steps.
- **(10).** Each odd step multiplies by (3/2)(1 + 1/(3x)) with x ≥ n ≥ N. So T^j(n)/n ≤ (3^{s_j}/2^j)(1 + 1/(3N))^j, and j·lg(1 + 1/(3N)) < 1, giving s_j > p(j − 1).
- **One integer per residue.** N < 2^{T+1} ≤ 2^K.

**vr156** (`effective/code/vr156_r109_accounting_base_check.py`, sha256 acd80e29daca7647e526aa2c20c8af8632c741efd6699a79eaf91602d64be24c).
- Dry run 19/19, log sha256 cc6845812e6cc52483c4bf0d05611a39c3a73924c088b713a6b4a4c14246e8de.
- Full run 19/19, 1.4 s, 0.03 GB, log `vr156_full_2026_12_29.log`, sha256 ede2134781be1ad303e22bb512d02e83fa3e53e303ddc3cd8362bb1230071410.

| Check | Result |
|---|---|
| S1: (70) on 50,000 random words | identities and inequalities exact |
| S2: (71) | slack 65,628 bits at 1.1·10⁸ |
| S2: the §15 table | every entry |
| S2: §16 constants, and 198.451 bits | hold |
| S3: K ≤ (1 + 1/26)T at the thresholds | holds |
| S3: direct trajectories, every n ∈ [2^T, 2^{T+1}) for T = 14, 16, 18, 20 | 33,557 survivors of length K all satisfy s_j ≥ p(j−1); all have distinct parity words |

## Summary

| Item | Fresh hand | Fresh code | Verdict |
|---|---|---|---|
| B1 (η reduction, (10)) | §6 | vr156 S3 | HOLD |
| B2 + B5 | §1 | vr152 (17/17) | HOLD |
| B3 | §2 | vr153 (8/8) | HOLD |
| B6 | §3 | vr154 (19/19), with vr145 | HOLD |
| B7 | §4 | vr155 (15/15) | HOLD |
| B9 | §5 | vr156 S1–S2 | HOLD |

**Comparison with earlier audits** (done after writing). I compared B3 with the R104 audit §3b, which agrees. I did **not** re-read the R104 audit §1 or the R109 audit §3 for this file. Each item here stands on its own fresh reading and code.

**Verdict.** Every banked input of the conditional N₀ has now been checked twice, independently, at the level of its proof:
- the R106–R108 determinant statements (REAUDIT_R106_R108);
- B1–B10 (this file, together with the earlier double checks of B4, B8 and B10).

The N₀ itself is unchanged: lg N₀ = 114,400,000, C = 1, least margin 23.816 bits.
