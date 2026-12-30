# An effective power saving for Collatz stopping times

**Nathan Humphrey**, with **Claude** (Anthropic) and **Astra**. *December 2026.*

Let T be the Collatz shortcut map, T(n) = n/2 for even n and (3n+1)/2 for odd n. Let σ(n) be the first time the orbit of n drops below n.

## The result

> **Theorem.** For every η ≥ 1/26 and every N with log₂N ≥ 114,400,000,
>
> #{ n ∈ [N, 2N) : σ(n) > (1+η)·log₂N } ≤ N^0.9488094.

- **What it improves.** The Terras–Lagarias density argument gives the exponent 1 − r = H₂(1/log₂3) = 0.9499555… for this count. The theorem saves δ* = 1.146·10⁻³ below that.
- **What is new is effectiveness.** The threshold is explicit (N₀ = 2^114,400,000) and so is the constant (C = 1). An earlier version of this saving, recorded in this repository, had an ineffective N₀ coming from a p-adic Subspace-type theorem.
- **Classical tools only:**
  - Fourier analysis of parity words over 2-adic and 3-adic residues;
  - integer-certified fourth moments of the two residue laws;
  - a degree-sensitive large sieve on four-block layouts of the word;
  - interpolation determinants (in the style of Laurent) at the primes 2 and 3.

  No Subspace Theorem and no counts of exceptional points are used.

## How the proof goes

```
σ(n) > (1+η)·log₂N
  ⇒  the parity word of n survives K = T + m steps          (one integer per residue mod 2^K)
  ⇒  count words by Fourier analysis over block layouts      (Fejér interval bound, block factorization)

Words with a "clean cut" in some layout
  ⇒  fourth moments  D₂(n) ≤ 3·2^(0.00000233 n),  D₃(n) ≤ 4·3^(0.00055 n)   (integer certificates)
  +  degree-sensitive large sieve with separation 2^(−W)
  ⇒  counted at exponent ≤ 0.948806677 (layout IV) or 0.948803222 (shifted layout III)

Words with no clean cut in any layout
  ⇒  small-height rational approximations: 3^s ≈ U/V 2-adically, 2^B ≈ −e/X 3-adically
  ⇒  excluded by interpolation determinants (explicit certified surplus)
     or forced into an alternative layout that accepts them

Ledger: every alternative fits under N^0.9488094; the binding margin is 23.8 bits at layout IV.
```

| Quantity | Value |
|---|---|
| Target exponent | 0.9488094 (δ* = 1.14614·10⁻³) |
| Threshold | log₂N₀ = 114,400,000 |
| Constant | C = 1 |
| Depth parameter | η ≥ 1/26 |
| Binary moment rate | ρ₂ = 0.00000233, from J₂(27) on a 2²⁷-point convolution |
| Ternary moment rate | ρ₃ = 0.00055, from J₃(25) at level 3²⁵ |
| Least margin | 23.8 bits (layout IV) |

## How it was checked

Every input the theorem depends on has been checked **twice, independently, at the level of its proof**. Each check is a hand derivation from the source text plus fresh code of our own.

- **The certificates are reproduced bit for bit by independently written code:**
  - the binary convolution integers for J₂(27);
  - the ternary fixed-point integers for J₃(24) and J₃(25), about 4.3·10¹¹ updates.
- **Two complete audit passes:**
  - one audit per round of the argument;
  - then a second, separate pass over every determinant statement and every foundation, done without consulting the first.
- **One CPU core, a 1 GB cap,** and a dry run before every full run. All the logs are kept.

Everything is in [`effective/`](effective/):
- [`effective/VERIFICATION.md`](effective/VERIFICATION.md): every script, what it checks, its sha256, its logs, and how to rerun it.
- [`effective/audits/`](effective/audits/): the round audits (R104–R110) and the two second-pass audits. Start with [`REAUDIT_R106_R108`](effective/audits/REAUDIT_R106_R108_2026_12_29.md) and [`REAUDIT_FOUNDATIONS`](effective/audits/REAUDIT_FOUNDATIONS_2026_12_29.md); each ends with a summary table.
- [`effective/code/`](effective/code/) and [`effective/logs/`](effective/logs/).

## Status

- **The proof is not yet written as one self-contained document.** It is spread across the round texts (not in this repository, available on request) and the audits here. An announcement note and a full proof in LaTeX are in preparation.
- **No independent human expert has checked it yet.** Questions, objections and errors are very welcome. Please open an issue.
- **Lean 4, batches 1 and 2, done** (see [STATUS.md](STATUS.md) §E). There is no `sorry`, and only the standard axioms are used.
  - [`CollatzVerify/Effective2/`](CollatzVerify/Effective2/) covers R109 Lemmas 2–3, the cluster-step formulas (25)–(26), lifting the exponent with the order of 2 mod 3ⁿ, the waiting-time identity, and the survivor inequality.
  - [`CollatzVerify/Effective3/`](CollatzVerify/Effective3/) covers rational bounds on log₂3, h and z, the fourth-moment recurrence in full generality, and both rate inequalities behind ρ₂ and ρ₃.
  - The certificate values themselves are checked by the reproduction code, and the ledger margins come next.

## Disclosure of AI use

AI systems did most of the work, and are credited by name:
- **Astra** proposed the arguments round by round.
- **Claude** (Anthropic) audited every step by hand, re-derived the proofs, wrote and ran all the verification code, and drafted this text.

Nathan Humphrey directed the work and made the decisions along the way. As stated above, no independent human expert has checked the result yet.

## Also in this repository

- [`CollatzVerify/`](CollatzVerify/): Lean 4 (Mathlib) libraries from the earlier, ineffective route. They include the survival criterion, Terras's parity-vector bijection, and 50 level-2 lemmas. See [`STATUS.md`](STATUS.md) and [`EFFECTIVE_AUDIT.md`](EFFECTIVE_AUDIT.md).
- [`docs/README_2026_11_30.md`](docs/README_2026_11_30.md): the previous front page (the H_S route, and the T_c target).

License: Apache-2.0.
