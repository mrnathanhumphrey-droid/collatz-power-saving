# Deterministic stopping-time counts past the Terras head

*Status: local scaffold, not published. Nothing here has been checked by an independent human expert.*

## The project in plain terms

Let $T$ be the Collatz shortcut map ($T(n)=n/2$ for even $n$, $(3n+1)/2$ for odd $n$), and let $\sigma(n)=\min\{t\ge1:T^t(n)<n\}$ be the first-descent (stopping) time. Put $r=1-H_2(\log_32)=D(\log_32\,\|\,\tfrac12)\approx0.050045$.

Terras and Lagarias give, in effect, $\#\{n\in[N,2N):\sigma(n)>\log_2N\}\ll N^{1-r}$. Past depth $\log_2N$, the only thing known is monotonicity: the same $N^{1-r}$. The *independent-parity model* predicts that the count keeps falling at the same rate, to $N^{1-r(1+c)}$ at depth $(1+c)\log_2N$.

**Target theorem $T_c$.** There are an explicit $c>0$ and an (ineffective) $N_0$ such that for every real $N\ge N_0$
$$\#\{n\in\mathbb Z\cap[N,2N):\ \sigma(n)>(1+c)\log_2N\}\ <\ C\cdot N^{1-r(1+c)},$$
with $C=3\cdot2^r\approx3.106$ (or any $C>3\cdot2^r$ in the citation-free Lean form). That is a deterministic power saving past the Terras head, at exactly the independent-parity rate.

**Today $T_c$ is proved for no $c>0$.** What exists is a reduction of $T_c$ to one open hypothesis.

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
| none (proved today) | none beyond Terras | $1-r\approx0.9500$ |
| DCB$_\kappa$ (stronger, implies $H_S$) | $\approx0.10$ ($0.104$; $0.1055$ re-optimised; $\beta=1$) | $\approx0.945$ |
| $H_{1.39}$ + Prop M (weaker) | $\approx0.03$–$0.04$ | $\approx0.948$ |

The route cannot exceed $c\approx0.28$. $c\approx0.4$ would need two new ideas (OPEN_PROBLEMS P4).

## Novelty, relative to prior work

- **Terras (1976) / Lagarias (1985, Thm D).** These are density bounds over full periods mod $2^k$. They give $N^{1-r}$ at depth $\le\log_2N$ and nothing better beyond it.
- **Inselmann, arXiv 2402.03276, Thm 2.18.** It gives a power saving with an exponent $D$ that is never stated. It concerns the total stopping time, not first descent, and $D$ does not grow with depth. Our reconstruction of its parameters gives $D\lesssim7.5\cdot10^{-4}$ at depth $\log_2N$ (our estimate, not the paper's claim).
- **Our claim.** We found no published explicit exponent below $1-r$ for $\sigma>a\log_2N$ with $a>1$. The literature search was not exhaustive. The claim is also moot until $H_S$ is proved: it is "explicit exponent, ineffective threshold", conditional.

## Layout

| path | contents |
|---|---|
| [STATUS.md](STATUS.md) | canonical status ledger, for outside readers |
| [BLUEPRINT/blueprint.tex](BLUEPRINT/blueprint.tex) | leanblueprint-style node list (Lean layer + pen chain) |
| [BLUEPRINT/DEPENDENCY_GRAPH.md](BLUEPRINT/DEPENDENCY_GRAPH.md) | Mermaid graph, colour-coded by status |
| [OPEN_PROBLEMS.md](OPEN_PROBLEMS.md) | P1–P7, self-contained problems |
| [CONTRIBUTING.md](CONTRIBUTING.md) | how to claim and submit work; Lean rules |
| [LEAN_PORT_PLAN.md](LEAN_PORT_PLAN.md) | plan for the standalone Lake project (not built yet) |
| [docs/](docs/README.md) | the math notes and audits (scrubbed copies), with an index and scrub log |

**Companion note** (separate topic): *A shorter route to Tao's almost-bounded-orbits theorem via a polylogarithmic Fourier input*, N. Humphrey, 2026. It simplifies Tao's proof and is not part of this project's chain.

## Disclosure of AI use

Author: **Nathan Humphrey**.

This project was produced with substantial use of AI systems (Anthropic's Claude models), working under the author's direction:
- AI agents developed the arguments, checked them numerically, red-teamed them, and audited them;
- the Lean formalisation was written by AI agents;
- the text was drafted by AI.

No independent human expert has checked the work yet. The author is responsible for any errors. Contributors are asked to disclose AI use in the same way ([CONTRIBUTING.md](CONTRIBUTING.md)).
