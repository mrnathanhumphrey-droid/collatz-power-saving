# Literature check: large deviations, stopping time O(log n), extreme trajectories (2026-11-24)

Reading only. No compute was run. Mental arithmetic only; every number derived here is marked **[derived]**.

Conventions. T(n) = n/2 or (3n+1)/2 (shortcut map). σ(n) = stopping time (first t with T^t(n) < n). κ(n) = Terras's coefficient stopping time (first t with x_t = 3^{o_t}/2^t < 1); our "survivor through k" means κ(n) > k. σ∞(n) = total stopping time (steps to reach 1). Standard Collatz map C: glide(n) = σ(n) + (number of odd steps) ≈ σ(n)·(1 + log_3 2) = 1.631·σ(n) along a near-critical trajectory. l = window exponent, n ∈ [2^l, 2^{l+1}); a number with ℓ binary digits has l = ℓ − 1.

Tags: **[V]** = verified from source text read in this session (local text extract or fetched page). **[V-sum]** = from a fetched page via a model summary; the theorem number and statement were reported, but I did not see the raw text. **[M]** = from memory or secondary, unverified here.

---

## A. Headline findings

1. **The records data does not fit "k* ≈ 13.5·l" as a linear law.** All ten of the largest known stopping-time records (Table 5 of arXiv:2107.11160) sit 16 to 175 steps *above* 13.5·l + 50. See §D. The record growth rate is about 19 steps per bit for l = 40 to 61. That matches the model's asymptotic 1/η ≈ 20.0 steps per bit, where η = 1 − H(log_3 2) ≈ 0.0500. It does not match 13.5. In the model, the ratio k*/l is not constant. It rises toward 20 as l → ∞, because of a −(3/2)·log2(k)/η correction. A rough empirical fit to the records is k_max(l) ≈ 20·(l − 10.5). **[derived]** This crosses 13.5·l near l ≈ 32. So 13.5·l is right only near the l where it was measured.
2. **σ(n) = O(log n) for all n is open.** It is stated in the literature as a "strong form" of the 3x+1 conjecture, for total stopping time: σ∞(n) ≤ c·log n (Lagarias annotated bibliography, math/0309224, entry on Elliott 1983, citing Lagarias–Weiss 1992). **[V]** For every n ≥ 2 it implies Collatz, because finite stopping times plus induction reach 1. It is strictly stronger: Collatz gives no rate.
3. **Large deviations are proved only for the stochastic models,** not for the map itself. They give lim sup σ∞(n)/ln n = 41.677647 (Lagarias–Weiss 1992). In Kontorovich–Lagarias this is Theorem 4.1 / Conjecture 4.1. The rate function is the Legendre transform of M(θ) = ½(2^θ + (2/3)^θ) (eqs. 4.37–4.39), and Theorem 4.2 is a first-moment (Chernoff) count bound. **[V-sum]** For the real map, the only exact large-deviation statement is Terras's: it covers sets periodic mod 2^k, so it says nothing about a window of 2^l integers when k > l.
4. **Rigorous precision for the real map is polylog,** not polynomial. Tao's fine-scale mixing gives errors ≪_A m^{-A} at 3-adic scale m ≲ c·log N, which is (log N)^{-A}. Exponential decay exp(−cm) is only *predicted* (Tao Remark 1.15). **[V-sum]** Our target needs event probabilities about N^{-1} over a horizon of about 13–20·l steps, far past Tao's time horizon of c·log N with c small.
5. **No paper found frames "every n" as an exponential-weight average over a dyadic window being < 1.** The closest framings are listed in §F. The target statement appears new as framed. It is a pointwise-in-window version of the Lagarias–Weiss first-moment bound, which those authors prove only for the random model.

---

## B. Definitions, constants and unit conversions

- **Terras (1976), Acta Arith. 30, 241–252.** **[V]** (Lagarias annotated bibliography math/0309224 v13, entry 164)
  - The integers with stopping time k form a union of congruence classes mod 2^k, minus finitely many elements.
  - The set with finite stopping time has natural density 1.
  - Terras introduces κ(n) and the **Coefficient Stopping Time Conjecture** κ(n) = σ(n), and proves it for all κ(n) ≤ 2593.
  - Terras (1979), Acta Arith. 35, 101–102, fills gaps after Möller's criticism. **[V]**
- **Everett (1977), Adv. Math. 25, 42–45.** Proves the same density-1 result independently. **[V]** (bibliography entry 57)
- **Lagarias (1985), Amer. Math. Monthly 92, 3–23.**
  - Theorem A (Terras): density of {σ(n) ≤ k} → 1, at an exponential rate. Theorem C (Terras): the coefficient stopping time classes are congruence classes, the admissible/non-admissible split. Theorem D: an entropy bound. **[V]** Theorem labels and wording come from the CECM HTML node4; the formulas there are images.
  - Content of Theorem D: the density of {n : σ(n) ≥ k} is ≤ 2^{−ηk}, with η = 1 − H(θ), θ = log_3 2 = 1/log2 3 ≈ 0.6309, and H the binary entropy. **[M]** for the exact formula.
  - Independent support: Kontorovich–Lagarias's proof sketch of Thm 2.2 counts O(2^{0.94995k}) exceptional patterns out of 2^k, which gives η ≈ 0.05005. **[V-sum]**
  - **[derived]** H(0.63093) ≈ 0.94995, so η ≈ 0.0500 bits per step. The Chernoff optimum of E[x^λ] = ((3/2)^λ + (1/2)^λ)/2 sits at λ* = ln(ln2/ln1.5)/ln3 ≈ 0.488, with value ≈ 0.9660 = 2^{−0.0500}. This is the same exponent.
  - This exponent sets our per-step decay of survivors: **20.0 T-steps per bit**.
- **Lagarias–Weiss (1992), Ann. Appl. Probab. 2, 229–261.**
  - Two stochastic models, analysed with large deviations. Average σ∞ ≈ α0·ln n with α0 = (½ ln(4/3))^{-1} ≈ 6.952. **[V]**
  - With probability 1, only finitely many m take (c0+ε)·ln m steps, and infinitely many take (c0−ε)·ln m, where c0 = 41.677…. The paper says this prediction is consistent with empirical 3x+1 data. **[V]** (bibliography entry 112)
  - Log base is natural; the map is T. **[V]** (bibliography §2 defines γ(m) = σ∞(m)/log m; Applegate–Lagarias record γ = 1142/ln(1.0089e15) = 33.06 confirms natural log, **[derived]**)
- **Unit conversions [derived].**
  - Total stopping time: 41.677647·ln n = **28.89·log2 n** T-steps.
  - Typical total: 6.952·ln n = 4.82·log2 n.
  - Model maximum of the *stopping time* σ (not total): ≈ log2 n / η ≈ **20.0·log2 n ≈ 28.86·ln n**, minus about (3/2)·log2(k)/η. This comes from the first-moment count N·c·k^{-3/2}·2^{−ηk} ≈ 1, using the standard k^{-3/2} prefactor for a negatively drifted walk staying positive. I found no paper that states this σ-constant explicitly. Kontorovich–Lagarias §4 gives the σ∞ constant only.
  - Glide (C-steps) ≈ 1.631·σ.

---

## C. Known results by name

| Item | Statement | Source | Tag |
|---|---|---|---|
| Terras / Everett | {σ < ∞} has density 1; {σ = k} is periodic mod 2^k | Acta Arith 30 (1976); Adv Math 25 (1977) | V (bib) |
| Allouche 1979 | Density 1 of {some iterate < n^β} for β > 0.869 | Sém. Théorie Nombres Bordeaux 1978–79, Exp. 9 | M (constant); V (paper exists) |
| Korec 1994 | {n : some T^k(n) < n^β} has density 1 for every β > log 3/log 4 ≈ 0.7925 | Math. Slovaca 44 (1994) 85–89 | V (bib entry 103) |
| Tao 2019/2022 | Col_min(N) < f(N) for almost all N (log density), any f → ∞ | arXiv:1909.03562, Forum Math Pi 10 (2022) e12, **Thm 1.3** | V-sum |
| Tao, fine-scale mixing | Oscillation of Syrac(Z/3^n) at scale 3^{-m} is ≪_A m^{-A} | 1909.03562 **Prop 1.14**, eq (1.23) | V-sum |
| Tao, characteristic function | ≪_A n^{-A}, uniform in ξ coprime to 3 | **Prop 1.17**, eq (1.25) | V-sum |
| Tao, first passage | P(T_x(N_y) = ∞) ≪ x^{-c}; d_TV of first passage locations ≪ log^{-c} x (says any O((log log x)^{-1-c}) would suffice) | **Prop 1.11**, (1.19)–(1.20) | V-sum |
| Tao, limits | Uniform bound C0 for almost all N is "likely almost as hard" as full Collatz; valuation control only up to c·log N with c small | **Remark 1.4**, Heuristic 1.8 | V-sum |
| Tao, conjectured strength | exp(−cm) decay predicted but not proved | **Remark 1.15** | V-sum |
| Kontorovich–Sinai 2002 | Structure theorem for (d,g,h)-maps; path distribution → Wiener measure with drift log g − (d/(d−1))·log d. A CLT-scale statement; no large deviations | Bull. Braz. Math. Soc. 33(2) 213–224; arXiv math/0601622 | V-sum (abstract) |
| Kontorovich–Lagarias 2009/10 | Survey of stochastic models. RRW model: γ_RRW = 41.677647 (**Thm 4.1**, **Conj 4.1**), tail count bound (**Thm 4.2**), ρ = 2 max excursion (**Conj 4.2**, **Thm 4.3** for the model); branching model gives the same γ (**Thm 6.4**). States "nothing has been rigorously proved about the average size of the total stopping time" (§2.3) | arXiv:0910.1944; *The Ultimate Challenge* (AMS 2010) 131–188 | V-sum |
| Borovkov–Pfeifer 2000 | Simple stochastic model; approximate asymptotic distributions of stopping times (absorption in {1,2}); explicit density formula and rate of approximation | Theory Probab. Appl. 45 (2000/01) 300–310, DOI 10.1137/S0040585X97978245 | V-sum (abstract only; the PDF was unreadable) |
| Applegate–Lagarias 1995a,b,c | Density bounds via Krasikov inequalities; 3x+1 tree statistics | Math. Comp. 64 (1995) 411–426, 427–438; J. Number Theory | V (bib, titles) |
| Krasikov–Lagarias 2003 | #{n ≤ X reaching 1} ≥ X^{0.84} | Acta Arith. 109 (2003); overview item (W5) | V |
| Applegate–Lagarias 2003 | Infinitely many n with σ∞(n) > 6.14316·ln n (= 29/(29 ln2 − 14 ln3)); **Thm 1.1**: ones-ratio ≥ 14/29. Tree search to depth 60. Says the method should reach any γ < 41.677647 with deeper trees. Leaves ratio 1/2 (γ ≈ 6.952) open | Math. Comp. 72 (2003) 1035–1049; arXiv math/0103054 | V-sum |
| Records (σ∞) | Max known γ ≈ 36.7169 at n = 7,219,136,416,377,236,271,195 (Roosendaal) | Lagarias overview arXiv:2111.02635, item (W4) | V |
| Verification | All n < 20·2^58 ≈ 5.76e18 reach 1 (Oliveira e Silva). Barina later extended this, to 2^68 in 2020 (J. Supercomputing) and higher since | Lagarias overview (W1); Barina papers | V (W1); M (Barina) |
| Falling time (Eliahou–Fromentin–Simonetto) | jp(n) = T^{ℓ(n)}(n), ft(n) = number of jumps until below n. **Conj 2.4**: ft bounded (B ≥ 16). Conj 3.7 for Syracuse (C ≥ 10; 12 is "safer"). **Conj 5.1**: ft ≤ 4 for n ≥ 2^500 | arXiv:2107.11160 (v4) | V-sum |

Note on Eliahou et al. This is the closest published framing to our "tail spans about 13–14 blocks of l steps". Their recorded ft values are 12–15 jumps. Bounded ft is essentially "σ(n) = O(log n)". (One direction: each jump costs ℓ(current) steps, and the excursion is polynomial while above n.) Their Conj 5.1 (ft ≤ 4 for huge n) appears to **conflict with the large-deviation count**, which predicts window maxima near 20 blocks as l → ∞ **[derived]**. I did not read their §5.1 heuristic in full; treat this as a flag, not a refutation.

---

## D. Record trajectories against our k* (Q2): possible contradiction

Source: arXiv:2107.11160 Table 5. Columns: n, ⌊log2 n⌋+1, glide, σ(n), ft(n). **[V-sum]** I checked the table row by row; the fetched values are internally consistent, since glide ≈ 1.631·σ in every row. The list of glide records is complete up to at least 2^60 (34 records). **[V-sum]** (search snippet of the same paper)

κ = σ for all of these. Terras proved the coefficient stopping time conjecture for κ ≤ 2593. **[V]** So these are genuine survivors in our sense, through σ − 1 steps.

Columns 13.5·l + 50 and Excess are **[derived]**. Excess = σ − (13.5·l + 50).

| rec | n | l | σ (T-steps) | σ/l | 13.5·l + 50 | Excess |
|---|---|---|---|---|---|---|
| g25 | 2,081,751,768,559 | 40 | 606 | 15.2 | 590 | +16 |
| g26 | 13,179,928,405,231 | 43 | 688 | 16.0 | 630 | +58 |
| g27 | 31,835,572,457,967 | 44 | 712 | 16.2 | 644 | +68 |
| g28 | 70,665,924,117,439 | 46 | 722 | 15.7 | 671 | +51 |
| g29 | 739,448,869,367,967 | 49 | 728 | 14.9 | 711 | +17 |
| g30 | 1,008,932,249,296,231 | 49 | 886 | 18.1 | 711 | **+175** |
| g31 | 118,303,688,851,791,519 | 56 | 902 | 16.1 | 806 | +96 |
| g32 | 180,352,746,940,718,527 | 57 | 966 | 16.9 | 820 | +147 |
| g33 | 1,236,472,189,813,512,351 | 60 | 990 | 16.5 | 860 | +130 |
| g34 | 2,602,714,556,700,227,743 | 61 | 1005 | 16.5 | 874 | +132 |

Cross-check: g30 is also Oliveira e Silva's σ∞ record, σ∞ = 1142, γ = 33.06 (Applegate–Lagarias 2003). **[V-sum]**

Reading:
- **Taken literally, "bound < 1 at 13.5·l + 50" is contradicted by every one of the top 10 records,** and g30 exceeds it by 175 steps.
- **The likely cause is the linear extrapolation, not the iid model.** From g25 to g34, σ rises 399 steps over 21 bits, about **19 steps per bit**. The model predicts 1/η ≈ 20. A slope-20 line through the records, k_max ≈ 20·(l − 10.5), fits all rows within about ±40 except g30 (+116).
- In the model, the window maximum lies k* + G, where P(G > d) ≈ 1 − exp(−2^{−ηd}). That gives about 16% at d = 50 and about 3% at d = 100. **[derived]** g30 at about +116 above the trend is a 1-in-50 to 1-in-60 event. That is plausible across about 25 windows.
- **Action implied by the data:** recompute k*(l) per l from the exact head plus iid tail. Compare with the table at l = 40, 43, 44, 46, 49, 56, 57, 60, 61. The model is falsified only if the window maxima sit systematically more than about 100 steps above the *recomputed* k*(l).
- **Second structural point:** a fixed margin d = 50 cannot work for all l, even under the model itself. About 16% of windows have a survivor at k* + 50, and then the Chernoff sum is ≥ 1 there. A provable "every window" statement needs d(l) growing at least like (1+ε)·log2(l)/η. An N^θ slack (θ fixed) gives d = 20θ·l. Both are fine for σ ≤ C·log n with C ≈ 20(1+θ) per bit, which is about 28.9(1+θ) per ln.

Consistency with Applegate–Lagarias. Their 6.14·ln n is a rigorous *lower* bound on lim sup σ∞/ln n. The model value is 41.68·ln n = 28.9·log2 n for total stopping time. For stopping time σ, the model gives about 20·log2 n. These all agree with each other and with the records. Nothing known forces C below the model value, and the records do not contradict a final depth of order 20·l. **C must be at least about 20 per bit (about 28.9 per ln)** if the models are right, and that bound is not proved.

---

## E. Precision of current methods against what we need (Q3)

| Method | Event scale controlled | Horizon | Tag |
|---|---|---|---|
| Terras / Lagarias Thm D | Exact densities, down to 2^{−ηk}, for sets periodic mod 2^k | Averages over full periods 2^k; in a window of 2^l integers, exact only for k ≤ l (the "head") | V / M |
| Tao 1909.03562 | Errors (log N)^{−A} (Props 1.14, 1.17); first-passage TV log^{−c} x (Prop 1.11); exceptional sets O(1/log^c N0) (Thm 3.1) | Valuations controlled only up to c·log N with c small (Heuristic 1.8, §1) | V-sum |
| Tao Remark 1.15 (conjectural) | exp(−c·m) = N^{−c'} with c' small | Same horizon | V-sum |
| Kontorovich–Sinai | CLT / Wiener scale, O(1)-probability events | Terras range | V-sum |
| Lagarias–Weiss, KL Thm 4.1–4.2, Borovkov–Pfeifer | Full large deviations, down to probability x^{−1} | Unlimited, **but for the random models only** | V / V-sum |

**Gap to our target.** We need (i) event probabilities about N^{−1}·2^{−O(1)} (or N^{−1−θ} with slack), versus the proved (log N)^{−A}, and (ii) control over tails of about 13–20·l steps beyond the head, versus a proved horizon of c·log N with c ≪ 1. Both gaps are exponential.

Equivalent form of the gap **[derived]**. For n = 2^l + r in the window, the tail parity bits are the parity vector of T^l(n) = 3^{o_l(r)} + β(r), an integer of size about 2^{0.79·l}–2^{1.58·l}. So the target says: parity vectors of length ≫ log of the starting point are near-iid in the Chernoff-weighted sense, uniformly over a structured set of 2^l starting points. Every published method is limited to parity vectors of length ≤ (1 + o(1))·log2 of the starting point (Terras) or c·log of it (Tao).

---

## F. Prior framings related to "exponential-weight window average < 1" (Q4)

- **Lagarias–Weiss / Kontorovich–Lagarias Thm 4.2.** Expected count of n ≤ x with S∞(n)/log n ≥ α is ≤ (1 − α·g(1/α))^{−1}·x^{1 − α·g(1/α)}. This is exactly a first-moment Chernoff count, *in the random model*. **[V-sum]** Our statement is its deterministic window analogue.
- **Lagarias 1985 Thm D.** A Chernoff/entropy bound on stopping-time densities, over full periods. **[V]** label, **[M]** formula.
- **Eliahou–Fromentin–Simonetto 2107.11160.** Bounded "falling time" in jumps of ℓ steps. This is the block framing, but conjectural and computational, with no weights.
- **Chang, arXiv:2603.11066 (2026), "Exploring Collatz Dynamics with Human-LLM Collaboration".** Not peer-reviewed, and LLM-assisted. Hypothesis 8.3, the "Weak Mixing Hypothesis", is a lim sup total-variation bound on orbit residues mod 2^K, < 0.557, claimed to reduce Collatz. It is a pointwise-orbit discrepancy, not a window exponential average. Treat it as a lead only. Its Thm C.64 assumes σ ≤ C_d·log2 n on a density-1 set, confirming that even this is not known unconditionally in its form.
- Searches for Chernoff, moment-method, or dyadic-window "all n" arguments found nothing else. Coverage is limited: a few web searches, plus local greps of the author's private Collatz notes archive (*.md, *.txt).

**Verdict on novelty.** The statement "the window average of min_{t∈(l,k]} x_t^λ is ≤ N^θ × the iid-model value" was not found anywhere. It would imply σ(n) = O(log n) for all large n, a known open strong form of Collatz (Lagarias–Weiss; bibliography entry on Elliott). That is strictly stronger than Collatz. The new part is the framing, as a *deterministic window version of the model's first-moment bound*. What it needs is a large-deviation and equidistribution result for parity vectors beyond the Terras horizon, which no current method reaches.

---

## G. Local corpus notes (leads, not authority)

- private archive text extract `H12_Lagarias_stoch.txt`: Lagarias annotated bibliography 1963–1999 (math/0309224 v13). Source for entries 57, 103, 109, 112, 164, 165, and the "strong form σ∞ ≤ c4·log n" remark. **[V]**
- private archive text extract `H10_Lagarias_overview.txt`: Lagarias overview (arXiv:2111.02635). Source for the 41.677647 prediction, the extremal shape (7.645 + 13.905 = 21.55·ln n for ρ-extremal paths), and world records (W1)–(W5). **[V]**
- Local PDFs that could not be text-extracted without running tools (poppler is not installed): KL 2009, Kontorovich–Sinai 2002, Tao 2019 (two copies), Lagarias 1985. They are listed in a private bibliography file.
- `notes\_worksheets\caravenna_doney_attempt.md`: local large deviations (Caravenna–Doney EJP 24, 2019). Relevant to the k^{-3/2} prefactor in the survival probability.
- No local note found that records stopping-time records or the Applegate–Lagarias / Lagarias–Weiss constants.

## H. Sources

- Lagarias, annotated bibliography: https://arxiv.org/abs/math/0309224 (local extract H12)
- Lagarias, overview: https://arxiv.org/abs/2111.02635 (local extract H10)
- Lagarias 1985 HTML (theorem labels): https://www.cecm.sfu.ca/organics/papers/lagarias/paper/html/node4.html
- Kontorovich–Lagarias: https://arxiv.org/abs/0910.1944 (ar5iv HTML)
- Applegate–Lagarias 2003: https://arxiv.org/abs/math/0103054 ; https://www.ams.org/journals/mcom/2003-72-242/S0025-5718-02-01425-4
- Lagarias–Weiss 1992: https://www.doi.org/10.1214/AOAP/1177005779
- Tao: https://arxiv.org/abs/1909.03562 (ar5iv HTML)
- Kontorovich–Sinai: https://arxiv.org/abs/math/0601622
- Borovkov–Pfeifer: https://epubs.siam.org/doi/10.1137/S0040585X97978245 ; https://www.mathnet.ru/eng/tvp472
- Eliahou–Fromentin–Simonetto: https://arxiv.org/abs/2107.11160 (ar5iv HTML)
- Chang 2026: https://arxiv.org/abs/2603.11066
- Oliveira e Silva verification page: https://sweet.ua.pt/tos/3x+1.html ; Roosendaal glide table (www.ericr.nl/wondrous/glidrecs.html) failed to load: TLS certificate mismatch
