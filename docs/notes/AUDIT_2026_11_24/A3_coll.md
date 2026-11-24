# A3 audit: decomposition of COLL (2026-11-24)

**Scope.** ZU_DECAY §COLL, §COLL-S, §COLL-B; A2_DENSITY T1–T5 and §A2-loc; the budget in CFA_HEAD §8. Pen and paper only. No compute was run.
**Verdicts.** VERIFIED / CORRECTABLE (fix given) / GAP (missing step named) / WRONG (failing inequality given).

---

## 0. Constants, re-derived from p* = log₃2

- **p\* is one number in every file.** λ\* is chosen so the tilted walk has zero drift. That gives 3^λ/(1+3^λ) = p\* and p\*·log₂3 = 1, so the tilt probability and 1/log₂3 are the same number. Check: 3^λ = p\*/q\* = 1.70951, λ = 0.48808, (3/2)^λ = 1.21883, (1/2)^λ = 0.71298, ρ = 0.965906, r = 0.050045. Also (3/2)^λ/(2ρ) = p\* exactly. **No confusion in any file.** VERIFIED.
- **Notation clashes. CORRECTABLE (renaming only):**
  - ρ means both φ(λ\*) and the suffix residue ρ_s;
  - β means β_s(p), β\*, β\*\*, and the bd_arcs slope 0.273;
  - λ means both λ\* and λ_p;
  - ε means both the Theorem S exponent (inside A) and the o_p window in COLL-B.5.
- **Values:**
  - p\*² = 0.398072 and q\*² = 0.136213.
  - p\*²+q\*² = 0.534285 = 2^{−0.90432}. The files say 0.90435; the difference of 3e−5 is negligible. Floor 1−0.90432 = **0.09568**. VERIFIED.
  - (3p\*²+q\*²)/2 = 0.665215 = 2^{−0.58811}, so **0.5881** and **0.4119** are VERIFIED.
  - Ratio 0.665215/0.534285 = **1.24506 = 2^{0.31621}**. This is also 0.41189 − 0.09568, so the **0.3162** of T4 is VERIFIED.
  - The "unbalanced by exactly 1.2450 per step" claim is VERIFIED as a number. It equals E_{Q'}[3^{odd}/2], with Q' the p' = 0.7451 coin. I did not audit the identification with Tao's Lemma C, because the Tao note is outside this scope.
  - 2r = 0.10009.
- **Exponents derived from these:**
  - (0.09568+0.10009)/2 = **0.0979**
  - (0.41189+0.10009)/2 = **0.2560**
  - τ/m = 0.31621/1.31621 = **0.24024**
  - excess = 0.90432·0.24024 = **0.21726**
  - rate = (0.31294+0.10009)/2 = **0.2065**
  - all VERIFIED.
- **Lyapunov exponent (A2 §6.1).** q\*ln2 + p\*ln(2/3) = 0 exactly, since 1 − p\*log₂3 = 0. VERIFIED.

## 1. CFA §8 inputs used by the chain

- **8.1 ℓ² reduction.** dev = Σ(ν−2^{−m})(h−μ). Cauchy–Schwarz gives √(ε_coll·Var), and ε_coll = 2^mΣν²−1 = Σ_{ξ≠0}|χ|². VERIFIED.
- **Var factor in the budget.** Every file says it "assumes Var(h_m) = Θ(1)". **CORRECTABLE, in the favourable direction.** Only an upper bound on Var is used, and that bound is proved: h_m ≤ x_1^λ ≤ (3/2)^λ, so Var ≤ 1.486. The budget ε_coll ≤ need²/1.486 is therefore rigorous. The red-team worries about Var (COLL.6 #1, COLL-B.6 #3, A2 §8 #3) only point toward a larger allowed range.
- **need.** need ≥ ρ^m/(2Q_l), because μ_m ≤ ρ^m and Q_l ≤ ½. Hence need² ≍ 2^{−0.1001m}/Q_l². VERIFIED.
- **8.2 ceiling.** m ≤ 0.90432 l/1.10009 = **0.8220 l**. VERIFIED.

## 2. ZU_DECAY §COLL

- **COLL.1 block identity: VERIFIED.** Each step re-derived: n = r_p+2^{L'}q with q∈[2^m,2^{m+1}); x = y_p+dq; q = 2^m+(w mod 2^m); x = ρ_s+2^m d(1−(w≫m)); T^m(x) = c(s)+3^{o_s}d(1−(w≫m)).
  - Hand check at l = 2, m = 1, p = "1" (r_p = 1, y_p = 2, d = 3, 3^{−1} ≡ 3 mod 4):
    - n = 5: w ≡ 2, β = 1, Y = 0, and T²(5) = 4 ≡ 0 ✓.
    - n = 7: w ≡ 1, β = 0, Y = 2+9 ≡ 1, and T²(7) = 17 ≡ 1 ✓.
- **Link to z_p: VERIFIED.** d^{−1}y_p = (r_p+z_p)/2^{L'} = 1+(z_p≫L'); r_p ≠ 0 because a ballot prefix starts odd.
- **Conditional independence of p and s given o_p: VERIFIED.** The ballot constraint splits into the prefix condition H(p) and suffix survival above −v_p, and v_p is a function of o_p.
- **COLL.2: VERIFIED.** m(1+0.10009+0.90432) ≤ 0.90432 l gives m ≤ **0.4512 l**, and Q_l^{−2} cancels.
- **COLL.3: VERIFIED as an upper bound, with a CORRECTABLE note.** f is a bijection because 3^{o'} is a unit. Cauchy–Schwarz gives Σ_b P(β=b)P(β'=f(b)) ≤ max Coll.
  - The bound does not exclude p = p', so β-COLL also contains the same-prefix diagonal, now conditional on o_p: Σ P(p|o_p)² ≤ ΣP(p)²/P(o_p)², with P(o_p)^{−2} = O(l).
  - Fix: make β-COLL's error term O(l·Q_l^{−2}2^{−0.1m}), or subtract the diagonal. This costs O(log l) in m and changes no exponent.
- **COLL.4 lever 4: CORRECTABLE.** "Bulk #{o} = O(√l log l), tails negligible" is false at linear m. A tail of mass π costs 2^mπ², or 2^mπ in the forms used elsewhere, so negligibility needs |o_p − p\*L'| up to about √(m·l), which is Θ(l) at linear m. The conclusion still stands, because #{o} ≤ l gives at most log₂ l bits.

## 3. §COLL-S

- **S.1.1 borrow identity, top(A−B) = top A − top B − 1[low A < low B]: VERIFIED** by direct case split. Substituting it into COLL.1 gives Y_{p,s} = c(s)+3^o(1−top(δρ_s)+σ_p+1[low(δρ_s)<λ_p]). VERIFIED.
- **S.1.4 intra-block criterion: VERIFIED.** It is the same condition as A2's T1.
- **S.3 rate 0.148: the "arithmetic slip" claim is VERIFIED.**
  - (A)·β² ≤ 2^{−0.1001m} with (A) = 2^{0.0957m} forces β ≤ 2^{−0.0979m}.
  - S.3's own trivial-(A) figure, 0.55 = 1.1001/2, uses the same convention, so 0.148 is internally inconsistent.
  - The likely source is (0.0957+0.2)/2 = 0.148, i.e. 2r doubled.
- **S.3 "trivial (A) needs 2^{−0.55m}, beyond the Parseval cap, so impossible": WRONG as stated.**
  - The plain-character cap is sup ≥ 2^{−0.452(l−m)}, and it applies only when the window is long enough to bite.
  - 0.55m > 0.452(l−m) only when m > 0.4511 l. So within the COLL.2 range the requirement is at or inside the cap, not beyond it.
  - For a top-m-bit statistic the cap needs m > 0.475 l before it says anything at all.
  - Fix: replace "impossible" with "at the cap boundary for m ≈ 0.45 l, and far stronger than the data elsewhere".
- **S.4 range "C_s ∈ [0, 3^k m/2]": CORRECTABLE.** The relevant condition is survival above −v_p, not the suffix ballot, so the range is C_s < (k/3)·3^k·2^{v_p}. A2's T2 already uses the correct form, so this is superseded.
- **S.4 "(A) ⇐ max fibre ≤ poly" via Cauchy–Schwarz on fibres: VERIFIED.**

## 4. §COLL-B

- **B.1 Fourier expansion: VERIFIED.**
  - c_h(λ) = 2^{−m}Σ_{j<λ}e(−hj/2^m) is the Fourier coefficient of 1_{[0,λ)}.
  - Closed form (1−e(−hλ/2^m))/(2^m(1−e(−h/2^m))), and c₀ = λ/2^m.
  - Hand check at m = 1: 1[ℓ<λ] = λ/2 + (λ/2)(−1)^ℓ, which is correct for all four (ℓ,λ).
  - The decomposition χ_k = Ψ(a,0)S₀ + (e(γ)−1)Σ_h B_h S_h is VERIFIED, using conditional independence and a = ξ3^o ≠ 0.
- **B.2 coefficient bounds: VERIFIED.**
  - |B_h| ≤ β\*/(2|h|_c) follows from B_h = (Ψ(a,0)−Ψ(a,−h))/(2^m(1−e(−h/2^m))) and 2^m|1−e(−h/2^m)| = 2^{m+1}|sin(πh/2^m)| ≥ 4|h|_c.
  - d_b = 1/(2^m(e(−b/2^m)−1)) is exact, since Σλr^λ = N/(r−1) when r^N = 1.
  - |B₀| ≤ β\*(0.65+0.35m).
  - Σ_{h≠0} 1/|h|_c = 2H_{2^{m−1}−1}+2^{1−m} ≈ 1.386m − 0.23 ≤ 1.39m+0.61. Checked at m = 1, 2: 1 ≤ 2.0 and 2.5 ≤ 3.39.
- **B.3 pointwise bound and Cauchy–Schwarz: VERIFIED.**
  - Using |e(γ)−1| ≤ 2 gives the weights 2.3+0.7m and 1/|h|_c, so Σx_h = 2.91+2.09m.
  - Σ_ξ|S_h|² ≤ 2^m·Coll_w(g), uniformly in h.
  - Combining over o_p by Jensen loses nothing, because Σ_ξ|·|² is convex.
- **B.3 "half-line form provably does not suffice": WRONG as an absolute claim; the computation itself is VERIFIED.**
  - The computation: Parseval gives Σ_h|B_h|² ≤ β², and (g,ℓ) is injective, so ε ≤ β²·2^{1.0957m}, which needs β ≤ 2^{−0.598m}.
  - But that route needs **no (A) input at all**: the collision floor it uses is exact. So it is a valid alternative, just with a steeper rate.
  - "Beyond the Parseval cap" holds only for m > 0.4306 l (from 0.598m > 0.452(l−m)).
  - Fix: "the half-line form requires rate 0.598 with no (A) input; (B\*\*) requires 0.0979 (with (A) at its floor) or 0.2065 (A2-loc, mod ST)."
- **B.4 product to genuine characters: VERIFIED.**
  - f̂ is supported on ζ ≡ a (mod 2^m) and has a Dirichlet kernel in the low half.
  - The leading coefficient of Σ|f̂| is (2/π)·ln2·m = 0.441m, consistent with 0.45m. I did not re-derive the constant 1.64.
  - ζ ≢ 0 (mod 2^m) is exactly "conductor > 2^m".
  - The definition of δy_p as bits [l−m, l+m) of z_p matches σ_p and λ_p.
  - Total loss O(m⁴): VERIFIED.
- **B.5 budget: VERIFIED.** β\*\* ≤ 2^{−0.0979m}Q_l^{−1}/poly(l); Z^{−2} ≤ O(m), since Z ≥ Q_m ≍ m^{−1/2}; data heuristic m ≤ 0.438/1.082 = 0.405 l. VERIFIED.
- **B.5 o_p tail: GAP, as the file itself says.** The tail bound 2^m·P(tail)² is right: split χ = χ_bulk + χ_tail and use |χ_tail| ≤ P(tail). Making it fit needs a bulk window of width about √(m/l)·l, which is linear in l at linear m.
  - So (B\*\*) must hold uniformly over a **large-deviation window** of o_p, not over the √l bulk.
  - The phrase "bulk o_p" in B.5, T5 and COLL.3 should be read that way. This is an unstated strengthening of the hypothesis.

## 5. A2_DENSITY

- **§1 (m+1) Cauchy–Schwarz over k: VERIFIED.** The weights are COLL-B's unnormalised w(s) = P(s, o_s=k | o_p), so the measure is the same. w is constant on S_k, because Q(s) depends only on k.
- **T1: VERIFIED.**
  - 2^m g ≡ C_s + 3^o(2^m+low_s) (mod 2^{2m}), using 2^m c(s) = 3^kρ_s+C_s and 3^oδ ≡ 3^k.
  - Hand check at m = 2, o_p = 1, k = 1, s ∈ {01, 10}: ρ = 2, 1; C = 2, 1; c = 2, 1; δ = 11, α = 9 (mod 16).
    - Both sides agree: 8 ≡ 56 and 0 ≡ 64 (mod 16).
    - g = 2 and g = 0, no collision. Consistently, αD = 9 is centred to −7, which is not in X_o.
- **T2: VERIFIED (mod ST).**
  - Range: C_s < (k/3)·3^k·2^{v_p} = 3^o·k/(3·2^{L'}) < 3^o/2, using k < 1.5·2^{L'}.
  - The exact vector is excluded, the y = 0 case is handled, and log₂H ≤ 2.585 l + 1.
  - Theorem S itself is outside this scope; it is taken as given.
  - The count 1 + 2AC/2^m on [0, C]: VERIFIED.
- **T3: VERIFIED.** The position-by-position sum was re-derived. Closed form p\*²/4·(5p\*²+3q\*²) at m = 2, checked against the four suffixes (C = 0, 2, 1, 5). Constant: 0.19904·5.0808/0.665215 = 1.520 ≤ 1.53.
- **T4 averaged form: VERIFIED.** C is injective, because C_s ≡ −3^kρ_s (mod 2^m). Survival is dropped only after T2 has been applied, and 2·1.53 = 3.06. Excess 2^{0.3162m}·A: VERIFIED.
- **T4 pointwise form: CORRECTABLE.** The count on [−C, C] is 1 + 4AC/2^m, so max fibre ≤ 1 + **(4/3)**·A·k·2^{v_l}, not (2/3). The factor of 2 is harmless.
- **T5: VERIFIED, with a CORRECTABLE range.**
  - Total loss m⁶ = m⁴·(m+1)·Z^{−2}, and the rate 0.2560 checks.
  - **The restriction "for m ≤ 0.451 l" is not used.** The COLL-B chain bounds the whole of ε_coll directly and never calls COLL.2 or COLL.3.
  - The real limits on m are:
    - the Parseval cap, m ≤ 0.6385 l at rate 0.256 and m ≤ 0.6865 l at rate 0.2065;
    - the o_p tail (GAP above);
    - the range condition k < 1.5·2^{l−m} (trivial).
  - Data heuristic 0.438/1.240 = 0.353 l: VERIFIED.
- **§6.1: VERIFIED** as a statement about the method.
- **§A2-loc.1 tail congruence C_s = 3^{k_t}C_h + 2^{m−τ}C_t: VERIFIED.** Hand check: s = 11, τ = 1 gives 3·1 + 2·1 = 5.
- **§A2-loc.2 sublattice separation: VERIFIED (mod ST).** It runs on the lattice Λ(3^{o−k_t}, 2m); |x''| < 3^{o−k_t} excludes the exact vector; the H bound still holds.
- **§A2-loc.3 Minkowski step: VERIFIED in its exponents.**
  - The ℓ² triangle inequality over tails, then √(a+b) ≤ √a+√b, then (Σx+Σy)² ≤ 2(Σx)²+2(Σy)². Dropping the k_h constraint and survival is an upper bound.
  - Diagonal term: (ΣQ(t))²·Σ_hQ(h)² gives 2^{0.0957m+0.9043τ}. Size term: 2^{−τ}·Σ₁(m−τ) gives 2^{0.4119(m−τ)}. Both VERIFIED.
  - **CORRECTABLE constants:**
    - E_Q z^ℝ_τ = (p\*/3)·Σ_{a<τ}1.1588^a ≤ **1.32·1.1588^τ**, not (1/3)·1.1588^τ. The exponent 2^{−0.787τ} is right.
    - That term carries a factor A. "Dominated by the diagonal term" therefore needs A ≤ 2^{0.787τ}. This holds asymptotically, since A = 2^{o(l)}, but it is ineffective.
    - I get a size-term constant of about 3.06A (relative to the diagonal), not 4.6A. No effect on exponents.
  - Optimum τ = 0.2402m, excess **2^{0.2172m}**, rate **0.2065**: VERIFIED.
- **§A2-loc.4 (cross-class inequality): GAP, correctly named.** τ = 0.767m and the 2^{0.69m} figure: VERIFIED.
- **§A2-loc.5 telescoping C_s = 3^k − 2^m + Σ_{even b} 3^{h(b)}2^b: VERIFIED.** Checked at m = 1 (C = 0, 1) and m = 2 (s = 11 gives 5, s = 01 gives 2).

## 6. Chain consistency (output of each step against the input of the next)

- **COLL.1, S.1, B.1 and A2 T1 agree.** They use the same Y formula, the same δ = 3^{−o_p} (mod 2^{2m}), the same g_k, and the same σ_p and λ_p.
- **COLL-B.3 → A2 §1 → T4 → T5.** The measure is P(·|o_p) with the unnormalised k-weights throughout. Conditioning on o_p and on k is identical in every step. The normalisation Z(v_p) is handled the same way: survival is dropped after T2.
- **The final requirement:** β\*\* ≤ 2^{−0.2065m}·A^{−1/2}·Q_l^{−1}/poly(l), uniformly over a **large-deviation window** of o_p (see §4).
  - Inside the cap for m ≤ **0.6865 l**. The rigorous cap with conductor > 2^m bites only for m > 0.475 l; heuristically it bites from about 0.311 l.
  - At the target 0.0979 the cap gives m ≤ 0.8220 l. That matches CFA 8.2's ceiling exactly, an independent consistency check.
  - The half-line route needs no (A) but needs rate 0.598, and is inside the cap for m ≤ 0.4306 l.

## 7. Summary of non-VERIFIED items

| item | verdict | fix |
|---|---|---|
| S.3 "trivial (A) ⇒ 0.55, beyond the cap, impossible" | WRONG | at or inside the cap for m ≤ 0.451 l; merely far stronger than the data |
| B.3 "half-line form provably does not suffice / beyond cap" | WRONG (absolute claim) | it is a valid no-(A) route at rate 0.598, inside the cap for m ≤ 0.43 l |
| "bulk o_p = O(√l log l)" (COLL.4, COLL.3, B.5, T5) | CORRECTABLE / GAP | the o_p window must be about √(ml), linear in l; (B\*\*) is needed uniformly there |
| T5 range "m ≤ 0.451 l" | CORRECTABLE | not used; the true limits are cap 0.6865 l plus the o_p tail |
| T4 pointwise 2/3 | CORRECTABLE | 4/3 |
| A2-loc.3 E z^ℝ constant 1/3; 4.6A | CORRECTABLE | 1.32; about 3.06A; exponents unchanged; needs A ≤ 2^{0.787τ} |
| COLL.3 diagonal inside β-COLL | CORRECTABLE | extra O(l) factor, i.e. O(log l) in m |
| Var = Θ(1) caveats | CORRECTABLE (favourable) | Var ≤ (3/2)^{2λ} = 1.486 is proved; the budget is rigorous |
| S.4 C_s range | CORRECTABLE (superseded) | C_s < (k/3)·3^k·2^{v_p} |
| o_p tail constant; Theorem S; (B\*\*); A2-loc.4 | GAP / HYPOTHESIS | as the files name them |
| 0.90435 | rounding | 0.90432 |
