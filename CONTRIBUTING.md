# Contributing

Contributions of mathematics, Lean code, audits and literature pointers are all welcome. The project is run in the open-problem / blueprint style: the dependency graph says what is proved and what is not, and every claim carries a status tag.

## 1. Pick a problem and claim it

1. Read [STATUS.md](STATUS.md) and the relevant entry in [OPEN_PROBLEMS.md](OPEN_PROBLEMS.md).
2. Open an issue titled `[P<n>] <short description>` saying what you intend to do. Examples: a proof attempt, a counterexample search, a Lean formalisation, an audit of one node.
3. One claim per issue. If you stop, say so in the issue, so someone else can pick it up. Partial results and failed attempts are welcome; post them in the issue. A failed probe is a result about that probe, not a verdict on the problem.

## 2. Mathematics (pen and paper)

- Use the status tags exactly: **PROVED**, **PROVED (mod ST)**, **SKETCH** (name the missing rigour), **GAP** / **OPEN**, **HYPOTHESIS**. For literature, use [V] (read in the source), [V-sec] (read in a secondary source that quotes it), or [M] (memory or snippet; check before citing).
- Never raise a tag beyond what the argument supports. When you correct an existing note, strike the old text and add a dated annotation. Do not delete it.
- Every write-up ends with a short **red team**: the three weakest points of your own argument.
- A new PROVED-PAPER node needs one independent read-only audit before the blueprint tag changes. The audit reports in `docs/notes/AUDIT_2026_11_24/` show the expected form: VERIFIED / CORRECTABLE (fix given) / GAP / WRONG, link by link.

## 3. Lean conventions

**Toolchain.** Lean `leanprover/lean4:v4.30.0`. Mathlib is pinned by `lake-manifest.json` to commit `c5ea00351c28e24afc9f0f84379aa41082b1188f` (`inputRev v4.30.0`). Do not bump the pin inside a feature PR. A pin bump is its own PR.

**Namespace.** `CollatzVerify.Stopping` for the existing library. New pen-chain material goes in sub-namespaces such as `CollatzVerify.Chain`. Keep existing declaration names stable: the blueprint refers to them.

**Hypotheses are definitions, never axioms.**
- Every open input is a `def Name … : Prop` with a docstring. The docstring gives the source file and section, and the status (`OPEN (hypothesis)`).
- A theorem that uses a hypothesis takes it as an explicit argument, so the dependency is visible in its signature. Example: `cor_9_3b_bakerfree (hCF : CFA'_c c)`.
- No `axiom`. No `sorry` in merged code. No `native_decide` / `Lean.ofReduceBool`. Kernel computation (`decide +kernel`) is allowed for finite certificates.

**Statements are frozen before proofs.**
1. First PR: the statement only (`def`s plus `theorem … := by sorry`, on a branch that is not merged), plus a short note matching each definition to its source (the "meaning check" table of `STOPPING_AUDIT.md` is the model). Reviewers check off-by-ones, quantifier order, measures and ranges here.
2. Once the statement is approved, it is frozen. The proof PR may not change it. If the statement turns out wrong, open a new statement PR.

**Each proof PR includes:**
- `#print axioms` for every new main theorem, with the output pasted in the PR description. The expected output is `[propext, Classical.choice, Quot.sound]` or a subset.
- **Vacuity witnesses**: a concrete instance showing that each main theorem's hypotheses are jointly satisfiable (see `StoppingAudit/Sanity.lean`).
- **A mutant audit before merge**:
  - mutate each definition and each main hypothesis or conclusion (flip `<`/`≤`, shift ranges by one, drop a hypothesis, swap constants);
  - record whether the build kills each mutant;
  - every survivor must be explained as equivalent or stronger-and-true. A survivor that makes the statement *weaker* (a "weak-spec survivor") blocks the merge.

  Delete mutants after the audit. Record the table in the PR.
- The blueprint node update: `\lean{…}`, `\leanok`, and the status tag.

**Size your builds.** State the core count and peak RAM you used for any build or mutant sweep in the PR. For reference, the Stopping library audit used 25 sequential builds at `LEAN_NUM_THREADS=4`, with peak RAM 2.94 GB.

## 4. Disclosure of AI use

If you use AI systems (chat models, coding agents, automated provers) for any part of a contribution, say so in the PR or issue:
- which systems;
- which parts they produced (arguments, numerics, text, Lean code, audits);
- what you checked yourself.

The project's own disclosure in the [README](README.md) is the model. Undisclosed AI-generated mathematics will not be merged.

## 5. Scrubbing

Do not commit personal information, machine paths, credentials, cost or billing figures, or agent/session identifiers. The rules applied to the existing notes are listed in [docs/SCRUB_LOG.md](docs/SCRUB_LOG.md).
