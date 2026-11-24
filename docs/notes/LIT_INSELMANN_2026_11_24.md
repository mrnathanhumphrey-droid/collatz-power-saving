# Inselmann check: does Thm 2.18 already give "σ(n) > a·log₂N on ≤ N^{1−0.05a} of [N,2N)"?

Date 2026-11-24. Reading and web only; no compute was run.

Tags:
- **[V]** = read in the source text today. I read the arXiv HTML of 2402.03276v3 and 2401.17241v1, converted to text, and copied the statements below verbatim (LaTeX from the alt-text).
- **[M]** = memory or secondary source.
- **[D]** = my derivation from [V] statements. The paper does not state it.

## 0. Verdict (short)

1. **Right paper.** The reviewer's description fits **arXiv 2402.03276** (v3, 13 Aug 2024), M. Inselmann, "An approximation of the Collatz map and a lower bound for the average total stopping time". [V]
   - It does **not** fit 2401.17241, the real-analogue paper. That paper's Thm 2.18 concerns the real map C_ℝ and gives only "real density 1", with no power saving. [V]
   - arXiv lists only three Inselmann Collatz papers: 2401.12781 (on F₂[x]), 2401.17241 (the real map) and 2402.03276. There is no 2025–2026 paper. [V] (arXiv API author query)
2. **Same map, every window.** Thm 2.18 is about the integer shortcut map T (n/2 or (3n+1)/2). Its "∗-dense" means a complement count ≤ C·N^{1−D}, which is equivalent to ≤ C′·2^{n(1−D)} in every dyadic window (Lemma 2.8). [V]
3. **D is never given.**
   - Every statement says only "∗-dense", meaning "for some 0 < D ≤ 1".
   - D is tracked inside Lemmas 2.9, 2.13 and 2.14, but each proof step picks parameters that are only "small enough".
   - The constants C rely on "m sufficiently large", with no thresholds given.
   - So D is effective in principle but never computed. [V]
   - Taking the most favourable parameters the proof allows (§3), I get:
     - D ≲ 7.5·10⁻⁴ at depth log₂N;
     - D ~ 10⁻⁸ to 10⁻¹¹ at depth 1.4·log₂N. [D]
4. **It does not subsume our target, and is far weaker for first descent.**
   - For a ≥ 1, the trivial inclusion {σ > a·log₂N} ⊂ {σ > log₂N} together with Terras/Lagarias already gives N^{0.95}. That beats anything Inselmann's chain yields.
   - His D does **not** grow with a. Each extension step past log₂m makes it much smaller (roughly quadratic or cubic).
   - Our target exponent 1 − 0.05a improves linearly in a. That beyond-log₂N gain is exactly what Inselmann's method does not give. [D]
5. **Where 4.82 comes from:** 4.82 = 1/(1 − log₂√3) = 2/(2 − log₂3) ≈ 4.8188. In natural-log units this is the abstract's 2/log(4/3) ≈ 6.952. It is the depth at which (√3/2)^k·m reaches 1. [V]

## 1. Papers found

| arXiv | Title | Map | Relevant theorem |
|---|---|---|---|
| **2402.03276** v1 5 Feb 2024, v3 13 Aug 2024 | An approximation of the Collatz map and a lower bound for the average total stopping time | **integer T** | **Thm 2.18** (the ∗-dense version of Thm 1.1) [V] |
| 2401.17241 v1 30 Jan 2024 | Almost all orbits of an analogue of the Collatz map on the reals attain bounded values | real C_ℝ | Thm 1.6 / 3.4 (real ∗-dense); Thm 2.18 = bounded liminf, real density 1 [V] |
| 2401.12781 | On the average stopping time of the Collatz map in F₂[x] | polynomial | not relevant [V title] |

- The v3 comments field says the revision "adds an outline of the main proof, includes an approximation result for the Syracuse map, and adds references". [V, via the abstract page]
- I found no journal reference. [V]

### Real-analogue paper, for completeness [V]

- **Def 1.5:** "We say that A has real (C,D)-density, if C>0, 0<D<1, and λ((0,R)∩A)/R ≥ 1 − C/R^D for all R∈(0,∞). We say that A is real ∗-dense if it has real (C,D)-density for some C>0 and 0<D<1."
- **Thm 1.6:** "Suppose that ε>0. Then the set {x∈(0,∞) | ∀0≤k≤ (1/(1−log₂3/2)) log₂x : (3^{1/2}/2)^k x^{1−ε} ≤ C_ℝ^k(x) ≤ (3^{1/2}/2)^k x^{1+ε}} is real ∗-dense."
- **Thm 2.18 (real paper):** "There exists K>0 such that the set {x∈(3/4,∞) | min_{n≤log₂(x)(1/(1−log₂(3)/2)+ε)} C_ℝ^n(x) ≤ K} has real density 1 for every ε>0."

This is a Lebesgue-measure statement about a real map, with no power saving. The reviewer's "Thm 2.18" is the one in 2402.03276. The two papers share the same structure and the same 4.82, which is probably the source of the mix-up.

## 2. Exact statements in 2402.03276v3 [V]

**Map.** "T(m)=m/2 if m is even and by T(m)=(3m+1)/2 if m is odd." This is our shortcut map. The parity sequence is p(m)_k = 1 iff T^k(m) is odd.

**Def 2.6.** "Suppose that C>0, 0<D≤1, and S⊆ℤ⁺. Then S has (C,D)-density if μ_{[1⋯N]}(S∩[1⋯N]) ≥ 1 − C/N^D for every N∈ℤ⁺. We say that S has D-density if there exists C>0 such that S has (C,D)-density, and we say that S is ∗-dense if S has D-density for some 0<D≤1."

**Lemma 2.8 (windows).** "Let S⊆ℤ⁺ and a>1. If there exists C>0 and 0<D<1 such that #S∩[aⁿ⋯aⁿ⁺¹)/(aⁿ⁺¹−aⁿ) ≥ 1 − C/a^{Dn} for all n∈ℕ, then S has D-density … Furthermore, the converse holds as well."

So a ∗-dense statement with exponent D is the same as a count ≤ C′·N^{1−D} in every dyadic window [N,2N). That part is like-for-like with our "every window" statement.

**Theorem 2.18.** "Suppose that ε>0. Then the set
{m∈ℤ⁺ | ∀0≤k≤ log₂m/(1−log₂√3) : (√3/2)^k m^{1−ε} ≤ T^k(m) ≤ (√3/2)^k m^{1+ε} ∧ r_k(m)3^{k/2}m^{−ε} < 1}
is ∗-dense."

Here r_k(m) = Σ_{i<k} p(m)_i / (3^{Σ_{j≤i}p(m)_j} 2^{k−i}) (Def 2.2), and T^k(m) = (m/2^k + r_k(m))·3^{Σ_{i<k}p(m)_i} (Lemma 2.1).

**Abstract and introduction.**
- The earlier range is "α=(log 2)^{−1}≈1.443" (Terras–Everett, natural log).
- The new range is "α=2(log 4/3)^{−1}≈6.952, which is the maximally possible value".

### Proof dependencies, with the D bookkeeping each one exposes [V]

- **Lemma 2.5 (Hoeffding, via Terras–Everett Prop 2.4).** "μ_{[a⋯b)}({m : |Σ_{k<N} p(m)_k − N/2| ≥ εN}) ≤ 4e^{−2ε²N}" for N ≤ ⌈log₂(b−a)⌉.
- **Lemma 2.9.** "For every ε>0 and 0<α≤1 the set {m | ∀⌊α log₂m⌋≤k≤⌊log₂m⌋ : −εk < Σ_{i<k}p(m)_i − k/2 < εk} is ∗-dense."
  - The proof gives the window bound 4e^{2ε²}/(1−e^{−2ε²})·e^{−2ε²αn}.
  - So **D = 2ε²α·log₂e**, explicit.
- **Lemma 2.10.** "{m | ∀0≤k≤log₂m : r_k(m)3^{k/2}m^{−ε} < 1} is ∗-dense."
  - The proof uses ε′<ε, α = ε′/log₂√3, and Lemma 2.9 with δ·log₂3 < ε′.
  - It then discards finitely many m ("if m is sufficiently large").
- **Lemma 2.12.** This is Thm 2.18 restricted to 0 ≤ k ≤ log₂m.
  - The proof chooses η with (log₂3+1)η < ε and α = ε/(2−log₂√3).
  - It applies Lemma 2.9 with deviation η and Lemma 2.10 with η.
- **Lemma 2.13.** "Suppose that 0<D≤1, K∈ℤ⁺, and S⊆ℤ⁺ has D-density. Then, for every 0<η<D/(2−D), the set {m | ∀0≤k≤⌊η log₃m⌋ ∀0≤i<K·3^k : 3^k m+i ∈ S} has (D(1+η)−2η)-density."
- **Lemma 2.14.** "Suppose that α∈(0,log₃2], 0<D≤1 and S has D-density. Then {m | ⌊3^{⌊α⌊log₂m⌋⌋} m / 2^{⌊log₂m⌋}⌋ ∈ S} has D α log₂3-density."
- **Lemma 2.15.** "Suppose that η>0. Then the set {m | ∃0≤L≤2η⌊log₂m⌋ ∃0≤i<2·3^L : T^{⌊log₂m⌋}(m) = ⌊3^{⌊(1/2−η)⌊log₂m⌋⌋} m/2^{⌊log₂m⌋}⌋ 3^L + i} is ∗-dense."
  - The proof uses Lemma 2.10 with δ "small enough", needing roughly δ < η·log₂3.
  - It also uses Lemma 2.9 with deviations η, η′ < η.
- **Lemma 2.16 (the key step).** "Suppose that P⊆ℤ⁺ is ∗-dense. Then the set {m | T^{⌊log₂m⌋}(m) ∈ P} is ∗-dense as well."
  - The proof takes η′ < D/(2−D) (Lemma 2.13 with K=2).
  - It takes 0 < η < η′/(2(η′+2)).
  - It then applies Lemma 2.14 (α = 1/2−η) and Lemma 2.15 (with this η).
- **Lemma 2.17.** Converts the trajectory bounds into parity-sum bounds ±ε·log₂m.
- **Proof of Thm 2.18.**
  - The base case is S^{log₂√3}_ε, which covers k ≤ log₂m (Lemmas 2.10 and 2.12).
  - The induction step goes from S^λ to S^{qλ} for any log₂√3 < q < 1. It uses Lemma 2.16 applied to S^λ_ζ, intersected with the base set, a set V, and U_δ (Lemma 2.9). Here ζ and δ are "small enough".
  - The range after n steps is (Σ_{i≤n}(log₂√3)^i)·log₂m, which tends to log₂m/(1−log₂√3).

**Section 3 consequences.**
- **Thm 3.4:** "For any 0≤α<1/(1−log₂√3) the set {m | τ(m)>α log₂(m)} is ∗-dense." Here τ is the total stopping time, so this is a lower bound on τ.
- **Corollary 3.2:** "{m | T^{⌊log₂m/(1−log₂√3)⌋}(m) ≤ m^ε} is ∗-dense."
- **Thm 1.8** is conditional on τ(m) ≤ C·log₂m and concerns the average of τ.

The paper has no statement about the stopping time σ (first time below m).

## 3. Answers to the specific questions

### (a) Integer shortcut trajectories? Every dyadic window?

Yes to both [V].
- The map is T on ℤ⁺.
- ∗-density is about counts in [1,N]. By Lemma 2.8 this is equivalent, with the same D and a new C, to a count in every [2ⁿ, 2ⁿ⁺¹).

### (b) What is D?

Not stated anywhere. Every theorem asserts only "∗-dense" [V]. D can be traced in principle, because Lemmas 2.9, 2.13 and 2.14 give explicit D transforms. But every step picks ε′, δ, η, η′, ζ and λ as "small enough", and C depends on unspecified "sufficiently large m" thresholds.

Best-case reconstruction [D], taking the largest parameters the proof's inequalities allow:

**Depth log₂m (base case, Lemma 2.12).** First descent by k = ⌊log₂m⌋ needs (√3/2)^k m^{1+ε} < m, that is ε < 1 − log₂√3 ≈ 0.2075.
- Lemma 2.12 then needs η < ε/(log₂3+1) ≈ 0.080, with α = ε/(2−log₂√3) ≈ 0.172.
- Lemma 2.9 gives D = 2η²α·log₂e ≈ 2(0.080)²(0.172)(1.443) ≈ 3.2·10⁻³.
- Lemma 2.10 with η needs δ < η/log₂3 ≈ 0.051 and α′ = η/log₂√3 ≈ 0.101. That gives D ≈ 2(0.051)²(0.101)(1.443) ≈ 7.5·10⁻⁴.
- The minimum is **D ≲ 7.5·10⁻⁴**, an exponent of about 1 − 0.00075.
- Terras/Lagarias at this depth give 0.95. The chain loses about a factor of 70 even at a = 1, mainly because the ε-slack is turned into a parity-deviation slack at a poor rate.

**Depth 1.4·log₂m (one induction step).** The base range is (1 − log₂√3)·4.82 = 1.0·log₂m. One step reaches at most (1 − q·log₂√3)·4.82·log₂m, which tends to (1 + log₂√3)·log₂m ≈ 1.79·log₂m as q tends to log₂√3. So 1.4 needs exactly one step, using Lemma 2.16 on P = S_ζ, which has D_P ≲ 7.5·10⁻⁴.
- Lemma 2.16 forces η′ < D_P/2 and η < η′/(2(η′+2)) ≈ η′/4 < D_P/8 ≈ 10⁻⁴.
- Lemma 2.15 then calls Lemma 2.9 with deviation of order η, so D ≈ 2η²·1.44 ≈ 3·10⁻⁸.
- Lemma 2.15 also calls Lemma 2.10 with δ of order η·log₂3. Lemma 2.10's D is cubic in its parameter, about 1.45δ³, so D ≈ 5·10⁻¹².
- The intersection takes the minimum, so **D ~ 10⁻¹¹ to 10⁻⁸**. The exponent is about 1 − 10⁻¹¹.

**Depth 1.8·log₂m.** This needs a second step, since 1.8 > 1 + log₂√3 ≈ 1.792. Alternatively, the "λ small" tail extension at the start of the 2.18 proof adds a little range at a cost in ε. Each further Lemma 2.16 step maps D to roughly D², so D becomes astronomically small, of order 10⁻²⁰ or less. [D]

Caveat [D]: these are reconstructions along the proof's stated route. A rewrite of the method that tracked D could do better. But the structure forces D to be non-increasing in the depth: each extension past log₂m loses through Lemma 2.13 (D → D(1+η)−2η), Lemma 2.14 (×(1/2−η)log₂3 ≈ ×0.79) and the η ≲ D/8 bottleneck.

### (c) What is controlled up to 4.82·log₂m, and what it gives for first descent

- **What is controlled.** A two-sided size bound (√3/2)^k m^{1∓ε} on T^k(m) for **all** k ≤ 4.82·log₂m, together with r_k(m)·3^{k/2} < m^ε. That is a trajectory envelope, not first descent. [V]
- **First descent [D].** On the Thm 2.18 set with parameter ε, T^k(m) ≤ (√3/2)^k m^{1+ε} < m as soon as k > 4.82·ε·log₂m. So σ(m) ≤ ⌈4.82·ε·log₂m⌉.
  - Hence for **every** a > 0, {σ(m) > a·log₂m} has a power-saving exceptional set, with ε just below 0.2075·a.
  - Depth 1.4 needs ε < 0.29; depth 1.8 needs ε < 0.37.
  - The implied counts are ≤ C·N^{1−D}, with D as in (b): about 10⁻⁸ or smaller at a = 1.4, and smaller still at a = 1.8.
  - The paper does not state this corollary. It needs only the upper half of Thm 2.18.

### (d) Where 4.82 comes from [V]

- (√3/2)^k·m ≥ 1 holds iff k ≤ log₂m/(1 − log₂√3), from the heuristic "half the steps are ×3/2". So 4.82 = 2/(2 − log₂3) ≈ 4.8188.
- It is the heuristic total stopping time, the Crandall–Shanks constant.
- In natural logs it is 2/log(4/3) ≈ 6.952, the constant in the abstract.
- The iteration reaches it as the geometric sum 1 + log₂√3 + (log₂√3)² + … = 1/(1 − log₂√3).

## 4. Direct comparison with our target

Our target (as given): #{n ∈ [N,2N) : σ(n) > a·log₂N} ≤ N^{1 − a(1−H₂(p))}, with p = 1/log₂3 and 1 − H₂(p) ≈ 0.050. That is N^{0.93} at a = 1.4 and N^{0.91} at a = 1.8.

| depth a | Terras/Lagarias at log₂N (trivial inclusion) | Inselmann-implied (best case [D]) | Our target |
|---|---|---|---|
| 1.0 | N^{0.95} [M: Lagarias 1985 Thm D, η = 1−H(θ) ≈ 0.05] | N^{1−7.5e−4} | N^{0.95} (same as baseline) |
| 1.4 | N^{0.95} | N^{1−~1e−8} | **N^{0.93}** |
| 1.8 | N^{0.95} | N^{1−≪1e−8} | **N^{0.91}** |

- **Like-for-like?**
  - Same map T [V].
  - Same counting regime: every dyadic window, by Lemma 2.8 [V].
  - Different quantity: Inselmann controls the trajectory envelope, and σ follows only as a corollary [D].
  - Different exponent type: ours is explicit; his is "some D" [V].
  - Note on H₂ versus Hoeffding [D]: Lemma 2.5's Hoeffding rate at deviation p − 1/2 ≈ 0.131 is 2(0.131)²·log₂e ≈ 0.0495 bits per step, nearly the exact 1 − H₂(p) ≈ 0.050. So the loss in Inselmann's chain is not Hoeffding. It is the ε-envelope bookkeeping plus Lemmas 2.13–2.16.
- **Stronger, weaker or the same?**
  - Our target is **strictly stronger** for every a ≥ 1, and by orders of magnitude in the saving: 0.07 versus about 10⁻⁸ at a = 1.4.
  - Beyond a = 1, Inselmann's chain is weaker even than the trivial Terras bound N^{0.95}.
  - The new content of our target is a saving that grows linearly in a past log₂N, where parity is no longer determined by n mod 2^k. Nothing in 2402.03276 provides that, because his D shrinks with depth.
- **What Inselmann does give that we could use [D]:** a qualitative, unconditional statement that the trajectory envelope holds out to 4.82·log₂N off an N^{1−D} set in every window.
  - The mechanism, Lemma 2.16 ("T^{⌊log₂m⌋} pulls ∗-dense sets back to ∗-dense sets", via Lemma 2.13's 3-adic blocks), is the only prior deterministic tool I found that crosses the log₂N barrier with a power saving.
  - Citing it as "prior art: power saving exists, D unspecified and degrading" is fair. Saying it "already gives our result" is not.
- **Conditional reading.** If "COLL ⇒" in our title means a conditional result, note that Inselmann's only conditional theorem is Thm 1.8 (τ = O(log m) ⇒ Crandall–Shanks average). It is unrelated to window counts of σ. [V]

## 5. Other prior deterministic power-saving counts for σ > c·log₂n with c > 1

- **Terras 1976/1979, Everett 1977.** The parity vector of length k is uniform on residues mod 2^k (Prop 2.4 here [V]). That gives head-determined bounds only, for k ≤ log₂N.
- **Lagarias 1985, Theorem D.** For all k, the density of {σ ≥ k} is ≤ 2^{−ηk}, with η = 1 − H(θ) and θ = 1/log₂3, so η ≈ 0.05.
  - [V] for the theorem's existence and wording ("Here H is the entropy function"), from the survey HTML at cecm.sfu.ca.
  - [M] for the exact formula, which is rendered as images.
  - This gives the N^{0.95} baseline at k = log₂N. It is a density statement in k; the window version at k ≤ log₂N follows from Terras's periodicity.
- **Allouche 1979; Korec 1994.** Density-1 statements T_min(m) ≤ m^θ, with θ > 3/2 − log₂3 (Allouche) and θ > log₂√3 (Korec). These are natural-density statements, not power savings, and concern minima, not σ at depth c·log₂N. [V: as quoted in Inselmann §1.3] [M: their proof methods]
- **Tao 2019/2022.** Almost all orbits attain almost bounded values. This is logarithmic density with no power saving in natural density. Prop 1.17's decay is superpolynomial in a different variable (see LIT_LATTICE3). [V: as quoted in Inselmann; M: the details]
- **Applegate–Lagarias 1995; Krasikov–Lagarias 2003.** Lower bounds x^{0.81} and x^{0.84} for #{n ≤ x reaching 1}. Different quantity. [M]
- **Kontorovich–Lagarias (stochastic models), Wirsching (book), Chamberland (survey).**
  - These are model-level, heuristic or survey works.
  - Inselmann cites the Kontorovich–Lagarias conjecture τ = O(log₂m) as [6, Conj 4.1]. [V]
  - I recall no deterministic power-saving count for σ > c·log₂N with c > 1 in any of them. [M]
- **Not found in this pass:** any deterministic power-saving count with an explicit exponent for σ(n) > c·log₂n, c > 1, other than the qualitative one implied by Inselmann 2402.03276 Thm 2.18.
  - This search was not exhaustive. I did not re-read the Lagarias annotated bibliographies (math/0309224, math/0608208) entry by entry for post-2024 items.
  - The next check would be Lagarias's bibliographies plus a forward-citation search on 2402.03276.

## Sources
- arXiv 2402.03276v3: https://arxiv.org/abs/2402.03276 (HTML: https://arxiv.org/html/2402.03276v3)
- arXiv 2401.17241v1: https://arxiv.org/abs/2401.17241 (HTML: https://arxiv.org/html/2401.17241v1)
- arXiv author query: http://export.arxiv.org/api/query?search_query=au:Inselmann
- Lagarias 1985 survey (HTML mirror): https://www.cecm.sfu.ca/organics/papers/lagarias/paper/html/node4.html
