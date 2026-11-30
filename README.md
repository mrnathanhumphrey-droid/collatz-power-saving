# Deterministic stopping-time counts past the Terras head

*Updated 2026-11-30. Status sections are in line with the current research ledger. A full write-up is in preparation.*

*Status: public working repository. Nothing here has been checked by an independent human expert; every "proved" below means proved on paper and checked internally (AI red teams, exact-integer computation), unless it says Lean.*

## The project in plain terms

Let $T$ be the Collatz shortcut map ($T(n)=n/2$ for even $n$, $(3n+1)/2$ for odd $n$), and let $\sigma(n)=\min\{t\ge1:T^t(n)<n\}$ be the first-descent (stopping) time. Put $r=1-H_2(\log_32)=D(\log_32\,\|\,\tfrac12)\approx0.050045$.

Terras and Lagarias give, in effect, $\#\{n\in[N,2N):\sigma(n)>\log_2N\}\ll N^{1-r}$. Past depth $\log_2N$, the only thing known is monotonicity: the same $N^{1-r}$. The *independent-parity model* predicts that the count keeps falling at the same rate, to $N^{1-r(1+c)}$ at depth $(1+c)\log_2N$.

**Target theorem $T_c$.** There are an explicit $c>0$ and an (ineffective) $N_0$ such that for every real $N\ge N_0$
$$\#\{n\in\mathbb Z\cap[N,2N):\ \sigma(n)>(1+c)\log_2N\}\ <\ C\cdot N^{1-r(1+c)},$$
with $C=3\cdot2^r\approx3.106$ (or any $C>3\cdot2^r$ in the citation-free Lean form). That is a deterministic power saving past the Terras head, at exactly the independent-parity rate.

**Status of $T_c$ (2026-11-29).** Two routes, at different stages.
- **The $H_S$ route (this repository).** $T_c$ in the form above is reduced to one open hypothesis, $H_S$. It is not proved along this route for any $c>0$.
- **A second route: a port of Takagi's Z-number counting method** (Takagi 2026, "A power saving in the count of generalized Z-numbers", Zenodo). It gives, on paper and with an **ineffective** $N_0$, a power saving past the Terras exponent:
  $$\#\{n\in[N,2N):\sigma(n)>(1+\eta)\log_2N\}\le C\,N^{1-r-\delta^*},\qquad \#\{n\le N:\sigma(n)=\infty\}\le C\,N^{\alpha},$$
  with $\delta^*=1.14614\cdot10^{-3}$ and $\alpha=1-r-\delta^*=0.9488094$ (against $1-r=0.9499555$). The gain satisfies $\delta\le r\eta$, so this is a $T_c$-type saving; the full independent-parity exponent $1-r(1+c)$ of the target above is **not** claimed.
  - Inputs: a cited two-dimensional Ridout / $p$-adic Subspace-type theorem (the source of the ineffective $N_0$), and numerical certificates computed in interval arithmetic.
  - Checks so far: internal adversarial reviews (AI red teams) and a hand check of the record value; a finer-mesh rerun of the certificate reproduced it. No independent human check.
  - These notes are **not yet in this repository**.
- **Effective versions** (explicit $N_0$). A fully effective saving for the count of $n$ with $\sigma(n)=\infty$ is proved on paper, but it is tiny: $\delta_E\approx10^{-470.4}$ with $N_E\approx\exp(10^{940})$, modulo a cited linear-forms-in-two-logarithms bound (Bugeaud–Laurent 1996). A useful explicit $\delta$ is gated by open Diophantine statements about $\{2,3\}$-numbers. Progress on the main one is summarised next (see also [STATUS.md](STATUS.md) §0 and [OPEN_PROBLEMS.md](OPEN_PROBLEMS.md), status note).

### The effective side, in one statement (updated 2026-11-30)

The ineffective input can be replaced by an **event-exclusion lemma**. For each large $k$ and each "band row" $\mathrm{val}\in[\approx0.37,0.60]$, put $a=\lceil \mathrm{val}\cdot k/\log_23\rceil$, $q=3^a$, $R=2^{\lceil k/235\rceil}$, and let $Z$ be an explicit box size (defined from two consecutive diagonal Padé approximants of $(1-x)^N$ at $x=9$, $N=\lfloor k/3\rfloor$). The lemma says: there is no primitive $(z,r)$ with $3\nmid z$, $|z|<Z$, $|r|\le R$ and $2^kz\equiv r\pmod q$ (and the mirror statement with the roles of 2 and 3 exchanged). It is needed for every $k\ge k_0$.

- **Proved, uniformly in $k$** (internal checks only):
  - *Size half.* A reduced combination of the two Padé vectors always has the right size and precision (a Minkowski bound, constant $\approx0.5066$). Every hypothetical event must be parallel to one explicit vector per row: the band-edge convergent of a ratio $\theta$ of Padé values.
  - *Size tests.* An event forces the band-edge partial quotient $A$ of $\theta$ to satisfy $A+2>9h^2\mu^2/(1+\varepsilon)$, where $h$ is an explicit lattice content of the row and $\mu$ a positive integer content deficit. This gives an exact, finite test per row.
  - *Conditional explicit $k_0$:* an effective form of the $abc$ conjecture (exponent $21/20$) would give an explicit $k_0$.
  - *A classical route for part of the band:* Bugeaud's 2002 $p$-adic two-logarithm bound, with base $-8=1-9$, excludes events on the strip $\mathrm{val}\approx0.370$–$0.382$ (at grid parameter $M\in[253,300]$).
- **Measured (exact integers).** No event on any tested row. On 1,062 rows ($k$ up to 76,800), the size tests alone exclude all but 3; each of those 3 is excluded by one small prime power dividing $\mu$. On 3,614 rows the band-edge partial quotients follow the size-biased Gauss–Kuzmin law and show no growth with $k$.
- **Open:** a proof uniform in $k$ on the rows where $A$ is large. A sufficient pair: a polynomial-in-$k$ bound on that one partial quotient, and one missed prime in $[N-n,N+n]$ ($n=\lceil a/4\rceil$). Both hold on every row measured; neither is proved.

The notes for this section are not yet in this repository.

The rest of this README describes the $H_S$ route.

## What is proved (Lean 4, Mathlib)

The `CollatzVerify.Stopping` library (9 files) proves the following with no axioms beyond `propext`, `Classical.choice` and `Quot.sound`:
- the survival criterion and its exactness under a Diophantine gap condition. Gap$_{18,1538}$ and Gap$_{20,2592}$ are certified by kernel computation (`decide +kernel`, not `native_decide`);
- Terras's parity-vector bijection on each dyadic window;
- the Chernoff/running-minimum count (REDUCTION Prop 1.5(i) and the Baker-free form (ii));
- the Cramér constants ($\lambda^*$, $\rho$, $r=-\log_2\rho$, $0<r<\tfrac12$);
- **the spine `cor_9_3b_bakerfree`: $T_c \Leftarrow \mathrm{CF}_{A'}[c]$**, for every $0<c\le1$ and every $C>3\cdot2^r$. It is citation-free, and the only hypothesis is passed as an explicit `Prop`.

The first five files have an independent mutant/vacuity audit (21 mutants, none weak-spec). The last four (Constants, BakerFree, Hypotheses, Spine) are built, but they have not had that audit yet. See [STATUS.md](STATUS.md).

## What is reduced (pen and paper)

$$T_c\ \Leftarrow\ \mathrm{CF}_{A'}[c]\ \ (\textbf{Lean})\qquad \mathrm{CF}_{A}[c]\ \Leftarrow\ \mathrm{COLL}\ \Leftarrow\ (A)\times(B^{**})^2\ \Leftarrow\ \cdots\ \Leftarrow\ H_S + \text{Prop M}.$$
- CF$_A$ at depth $l+m$ ⇐ COLL, a collision bound, via Plancherel and Cauchy–Schwarz (CFA_HEAD §8.1).
- COLL ⇐ (A) × (B**)², with the borrow coupling decoupled at $O(m^4)$ loss (ZU_DECAY §COLL-B).
- (A) is PROVED modulo the $p$-adic Subspace Theorem (Theorem S plus A2_DENSITY T1–T4 and the 3-adic sieve). It costs the (B**) rate $0.1815$.
- (B**) ⇐ a coverage bound for "black triangles" in a ×2×3 phase field along a ballot path. Its small-triangle part is **Prop M (PROVED)**; the large-triangle part is **$H_S$ (OPEN)**.
- Two seams are cited rather than formalised:
  - the CF$_A$ → CF$_{A'}$ bridge for $L>2592$ uses Ellison (1971);
  - several links carry SKETCH-level constants.

  Both are listed in [STATUS.md](STATUS.md).

## The one open hypothesis

**$H_S$, the medium-triangle chain bound** (frozen in `docs/notes/DCB_KAPPA_2026_11_24.md` §Frozen statement). Along a ballot-conditioned random path, the number of pair-starts that fall in black triangles of size $>S$ is at most $\tfrac12(\beta\log_2|\eta|+\kappa_{\rm med}L')+o(l)$, except with probability $e^{-IL'}$, uniformly over the frequency η and the large-deviation window. Single triangles and pairs are controlled by the Subspace Theorem. Unboundedly many medium triangles on one ladder (the "staircase") are not. See [OPEN_PROBLEMS.md](OPEN_PROBLEMS.md) P1.

## The conditional constant

Every value below is conditional and SKETCH-level.

| hypothesis | $c$ | exponent $1-r(1+c)$ |
|---|---|---|
| none ($H_S$ route alone) | none beyond Terras | $1-r\approx0.9500$ |
| DCB$_\kappa$ (stronger, implies $H_S$) | $\approx0.10$ ($0.104$; $0.1055$ re-optimised; $\beta=1$) | $\approx0.945$ |
| $H_{1.39}$ + Prop M (weaker) | $\approx0.03$–$0.04$ | $\approx0.948$ |

The route cannot exceed $c\approx0.28$. $c\approx0.4$ would need two new ideas (OPEN_PROBLEMS P4).

## Novelty, relative to prior work

- **Terras (1976) / Lagarias (1985, Thm D).** These are density bounds over full periods mod $2^k$. They give $N^{1-r}$ at depth $\le\log_2N$ and nothing better beyond it.
- **Inselmann, arXiv 2402.03276, Thm 2.18.** It gives a power saving with an exponent $D$ that is never stated. It concerns the total stopping time, not first descent, and $D$ does not grow with depth. Our reconstruction of its parameters gives $D\lesssim7.5\cdot10^{-4}$ at depth $\log_2N$ (our estimate, not the paper's claim).
- **Lagarias (1985, Thm F)** bounds the count of $n\le x$ with infinite stopping time by $x^{1-r}$. This is the baseline the second route improves.
- **Nashida (2026, Zenodo; AI-assisted, not peer-reviewed)** claims a saving $\varepsilon=5.84\cdot10^{-11}$ over the same baseline by a Baker-type (effective) method. So the question is **partially anticipated**. The Takagi-port saving $\delta^*=1.146\cdot10^{-3}$ is larger by a factor of about $2\cdot10^7$, by a different method, and its $N_0$ is ineffective.
- **Our claim for the $H_S$ route.** We found no published explicit exponent at the independent-parity rate $1-r(1+c)$. The literature search was not exhaustive. The claim is moot until $H_S$ is proved: it is "explicit exponent, ineffective threshold", conditional.

## Layout

| path | contents |
|---|---|
| [STATUS.md](STATUS.md) | canonical status ledger, for outside readers |
| [BLUEPRINT/blueprint.tex](BLUEPRINT/blueprint.tex) | leanblueprint-style node list (Lean layer + pen chain) |
| [BLUEPRINT/DEPENDENCY_GRAPH.md](BLUEPRINT/DEPENDENCY_GRAPH.md) | Mermaid graph, colour-coded by status |
| [OPEN_PROBLEMS.md](OPEN_PROBLEMS.md) | P1–P7, self-contained problems |
| [CONTRIBUTING.md](CONTRIBUTING.md) | how to claim and submit work; Lean rules |
| [CollatzVerify/](CollatzVerify) | the Lean 4 library (`CollatzVerify.Stopping`); build: `lake exe cache get && lake build` |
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
