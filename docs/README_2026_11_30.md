# Deterministic stopping-time counts past the Terras head

*Updated 2026-11-30. Status sections are in line with the current research ledger. A full write-up is in preparation.*

*Status: public working repository. Nothing here has been checked by an independent human expert; every "proved" below means proved on paper and checked internally (AI red teams, exact-integer computation), unless it says Lean.*

## The project in plain terms

Let T be the Collatz shortcut map (T(n) = n/2 for even n, (3n+1)/2 for odd n), and let σ(n) = min{ t ≥ 1 : T^t(n) < n } be the first-descent (stopping) time. Put r = 1 − H₂(log₃2) = D(log₃2 ‖ ½) ≈ 0.050045.

Terras and Lagarias give, in effect, #{ n ∈ [N, 2N) : σ(n) > log₂N } ≪ N^(1−r). Past depth log₂N, the only thing known is monotonicity: the same N^(1−r). The *independent-parity model* predicts that the count keeps falling at the same rate, to N^(1 − r(1+c)) at depth (1+c)·log₂N.

**Target theorem T_c.** There are an explicit c > 0 and an (ineffective) N₀ such that for every real N ≥ N₀

> #{ n ∈ ℤ ∩ [N, 2N) : σ(n) > (1+c)·log₂N } < C · N^(1 − r(1+c)),

with C = 3·2^r ≈ 3.106 (or any C > 3·2^r in the citation-free Lean form). That is a deterministic power saving past the Terras head, at exactly the independent-parity rate.

**Status of T_c (2026-11-29).** Two routes, at different stages.
- **The H_S route (this repository).** T_c in the form above is reduced to one open hypothesis, H_S. It is not proved along this route for any c > 0.
- **A second route: a port of Takagi's Z-number counting method** (Takagi 2026, "A power saving in the count of generalized Z-numbers", Zenodo). It gives, on paper and with an **ineffective** N₀, a power saving past the Terras exponent:

  > #{ n ∈ [N, 2N) : σ(n) > (1+η)·log₂N } ≤ C·N^(1 − r − δ*),  and  #{ n ≤ N : σ(n) = ∞ } ≤ C·N^α,

  with δ* = 1.14614·10^(−3) and α = 1 − r − δ* = 0.9488094 (against 1 − r = 0.9499555). The gain satisfies δ ≤ rη, so this is a T_c-type saving; the full independent-parity exponent 1 − r(1+c) of the target above is **not** claimed.
  - Inputs: a cited two-dimensional Ridout / p-adic Subspace-type theorem (the source of the ineffective N₀), and numerical certificates computed in interval arithmetic.
  - Checks so far: internal adversarial reviews (AI red teams) and a hand check of the record value; a finer-mesh rerun of the certificate reproduced it. No independent human check.
  - These notes are **not yet in this repository**.
- **Effective versions** (explicit N₀). A fully effective saving for the count of n with σ(n) = ∞ is proved on paper, but it is tiny: δ_E ≈ 10^(−470.4) with N_E ≈ exp(10^940), modulo a cited linear-forms-in-two-logarithms bound (Bugeaud–Laurent 1996). A useful explicit δ is gated by open Diophantine statements about {2,3}-numbers. Progress on the main one is summarised next (see also [STATUS.md](STATUS.md) §0 and [OPEN_PROBLEMS.md](OPEN_PROBLEMS.md), status note).

### The effective side, in one statement (updated 2026-11-30)

An explicit N₀ needs two inputs on this route: an effective form of the closeness statement ME-S1, which reduces to the **event-exclusion lemma** below, and the block-budget statement ME-S2 (open; see [STATUS.md](STATUS.md) §0). For each large k and each "band row" val ∈ [≈0.37, 0.60], put a = ⌈val·k/log₂3⌉, q = 3^a, R = 2^⌈k/235⌉, and let Z be an explicit box size (defined from two consecutive diagonal Padé approximants of (1−x)^N at x = 9, N = ⌊k/3⌋). The lemma says: there is no primitive (z, r) with 3 ∤ z, |z| < Z, |r| ≤ R and 2^k·z ≡ r (mod q) (and the mirror statement with the roles of 2 and 3 exchanged). It is needed for every k ≥ k₀.

- **Proved, uniformly in k** (internal checks only):
  - *Size half.* A reduced combination of the two Padé vectors always has the right size and precision (a Minkowski bound, constant ≈ 0.5066). Every hypothetical event must be parallel to one explicit vector per row: the band-edge convergent of a ratio θ of Padé values.
  - *Size tests.* An event forces the band-edge partial quotient A of θ to satisfy A + 2 > 9h²μ²/(1+ε), where h is an explicit lattice content of the row and μ a positive integer content deficit. This gives an exact, finite test per row.
  - *Conditional explicit k₀:* an effective form of the abc conjecture (exponent 21/20) would give an explicit k₀.
  - *Machine-checked:* the lemmas above that do not depend on Padé specifics (Lemma T, the Hermite/Minkowski size bound, the Theorem C identity, the size tests JB and U1, the exact single-candidate test, the two-vector exclusion, and the lattice-content facts) are proved in Lean 4: 50 theorems in `CollatzVerify/Effective/`, no `sorry`, standard axioms only, with an independent mutant and vacuity audit ([EFFECTIVE_AUDIT.md](EFFECTIVE_AUDIT.md): sound with notes; 38/38 mutants killed).
  - *A classical route for part of the band:* Bugeaud's 2002 p-adic two-logarithm bound, with base −8 = 1−9, excludes events on the strip val ≈ 0.370–0.382 (at grid parameter M ∈ [253, 300]).
- **Measured (exact integers).** No event on any tested row. On 1,062 rows (k up to 76,800), the size tests alone exclude all but 3; each of those 3 is excluded by one small prime power dividing μ. On 3,614 rows the band-edge partial quotients follow the size-biased Gauss–Kuzmin law and show no growth with k.
- **Open:** a proof uniform in k on the rows where A is large. A density version may suffice: the multiscale composition absorbs a small explicit rate of bad levels, so it is enough to bound how often events can occur, given a cap on the band-edge partial quotient on event rows and a bound on how fast the box size Z can drop between nearby levels (both under study; the second involves the polynomial content).
- **A sufficient pair for the uniform version:** a polynomial-in-k bound on that one partial quotient, and one missed prime in [N−n, N+n] (n = ⌈a/4⌉). Both hold on every row measured; neither is proved.

The notes for this section are not yet in this repository.

The rest of this README describes the H_S route.

## What is proved (Lean 4, Mathlib)

The `CollatzVerify.Stopping` library (9 files) proves the following with no axioms beyond `propext`, `Classical.choice` and `Quot.sound`:
- the survival criterion and its exactness under a Diophantine gap condition. Gap_{18,1538} and Gap_{20,2592} are certified by kernel computation (`decide +kernel`, not `native_decide`);
- Terras's parity-vector bijection on each dyadic window;
- the Chernoff/running-minimum count (REDUCTION Prop 1.5(i) and the Baker-free form (ii));
- the Cramér constants (λ*, ρ, r = −log₂ρ, 0 < r < ½);
- **the spine `cor_9_3b_bakerfree`: T_c ⇐ CF_A′[c]**, for every 0 < c ≤ 1 and every C > 3·2^r. It is citation-free, and the only hypothesis is passed as an explicit `Prop`.

The first five files have an independent mutant/vacuity audit (21 mutants, none weak-spec). The last four (Constants, BakerFree, Hypotheses, Spine) are built, but they have not had that audit yet. See [STATUS.md](STATUS.md).

## What is reduced (pen and paper)

> T_c ⇐ CF_A′[c] (**Lean**);  CF_A[c] ⇐ COLL ⇐ (A) × (B**)² ⇐ ⋯ ⇐ H_S + Prop M.

- CF_A at depth l+m ⇐ COLL, a collision bound, via Plancherel and Cauchy–Schwarz (CFA_HEAD §8.1).
- COLL ⇐ (A) × (B**)², with the borrow coupling decoupled at O(m⁴) loss (ZU_DECAY §COLL-B).
- (A) is PROVED modulo the p-adic Subspace Theorem (Theorem S plus A2_DENSITY T1–T4 and the 3-adic sieve). It costs the (B**) rate 0.1815.
- (B**) ⇐ a coverage bound for "black triangles" in a ×2×3 phase field along a ballot path. Its small-triangle part is **Prop M (PROVED)**; the large-triangle part is **H_S (OPEN)**.
- Two seams are cited rather than formalised:
  - the CF_A → CF_A′ bridge for L > 2592 uses Ellison (1971);
  - several links carry SKETCH-level constants.

  Both are listed in [STATUS.md](STATUS.md).

## The one open hypothesis

**H_S, the medium-triangle chain bound** (frozen in `docs/notes/DCB_KAPPA_2026_11_24.md` §Frozen statement). Along a ballot-conditioned random path, the number of pair-starts that fall in black triangles of size > S is at most ½(β·log₂|η| + κ_med·L′) + o(l), except with probability e^(−IL′), uniformly over the frequency η and the large-deviation window. Single triangles and pairs are controlled by the Subspace Theorem. Unboundedly many medium triangles on one ladder (the "staircase") are not. See [OPEN_PROBLEMS.md](OPEN_PROBLEMS.md) P1.

## The conditional constant

Every value below is conditional and SKETCH-level.

| hypothesis | c | exponent 1 − r(1+c) |
|---|---|---|
| none (H_S route alone) | none beyond Terras | 1 − r ≈ 0.9500 |
| DCB_κ (stronger, implies H_S) | ≈ 0.10 (0.104; 0.1055 re-optimised; β = 1) | ≈ 0.945 |
| H_1.39 + Prop M (weaker) | ≈ 0.03–0.04 | ≈ 0.948 |

The route cannot exceed c ≈ 0.28. c ≈ 0.4 would need two new ideas (OPEN_PROBLEMS P4).

## Novelty, relative to prior work

- **Terras (1976) / Lagarias (1985, Thm D).** These are density bounds over full periods mod 2^k. They give N^(1−r) at depth ≤ log₂N and nothing better beyond it.
- **Inselmann, arXiv 2402.03276, Thm 2.18.** It gives a power saving with an exponent D that is never stated. It concerns the total stopping time, not first descent, and D does not grow with depth. Our reconstruction of its parameters gives D ≲ 7.5·10^(−4) at depth log₂N (our estimate, not the paper's claim).
- **Lagarias (1985, Thm F)** bounds the count of n ≤ x with infinite stopping time by x^(1−r). This is the baseline the second route improves.
- **Nashida (2026, Zenodo; AI-assisted, not peer-reviewed)** claims a saving ε = 5.84·10^(−11) over the same baseline by a Baker-type (effective) method. So the question is **partially anticipated**. The Takagi-port saving δ* = 1.146·10^(−3) is larger by a factor of about 2·10^7, by a different method, and its N₀ is ineffective.
- **Our claim for the H_S route.** We found no published explicit exponent at the independent-parity rate 1 − r(1+c). The literature search was not exhaustive. The claim is moot until H_S is proved: it is "explicit exponent, ineffective threshold", conditional.

## Layout

| path | contents |
|---|---|
| [STATUS.md](STATUS.md) | canonical status ledger, for outside readers |
| [BLUEPRINT/blueprint.tex](BLUEPRINT/blueprint.tex) | leanblueprint-style node list (Lean layer + pen chain) |
| [BLUEPRINT/DEPENDENCY_GRAPH.md](BLUEPRINT/DEPENDENCY_GRAPH.md) | Mermaid graph, colour-coded by status |
| [OPEN_PROBLEMS.md](OPEN_PROBLEMS.md) | P1–P7, self-contained problems |
| [CONTRIBUTING.md](CONTRIBUTING.md) | how to claim and submit work; Lean rules |
| [CollatzVerify/](CollatzVerify) | the Lean 4 library (`CollatzVerify.Stopping`); build: `lake exe cache get && lake build` |
| [CollatzVerify/Effective/](CollatzVerify/Effective) | Lean: the level-2 lemmas (50 theorems); audit in [EFFECTIVE_AUDIT.md](EFFECTIVE_AUDIT.md) |
| [LEAN_PORT_PLAN.md](LEAN_PORT_PLAN.md) | how the Lean library was ported (executed 2026-11-30) |
| [docs/](docs/README.md) | the math notes and audits (scrubbed copies), with an index and scrub log |

**Companion note** (separate topic): *A shorter route to Tao's almost-bounded-orbits theorem via a polylogarithmic Fourier input*, N. Humphrey, 2026. It simplifies Tao's proof and is not part of this project's chain.

## Disclosure of AI use

Author: **Nathan Humphrey**.

This project was produced with substantial use of AI systems (mainly Anthropic's Claude models; a second AI assistant was used as a blind external reviewer on the effective side), working under the author's direction:
- AI agents developed the arguments, checked them numerically, red-teamed them, and audited them;
- the Lean formalisation was written by AI agents;
- the text was drafted by AI.

No independent human expert has checked the work yet. The author is responsible for any errors. Contributors are asked to disclose AI use in the same way ([CONTRIBUTING.md](CONTRIBUTING.md)).
