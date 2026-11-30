# Lean port plan: a standalone public Lake project

**Status: executed 2026-11-30.** The nine `Stopping` files and `StoppingAudit/Sanity.lean` were copied byte-identically (SHA-256 checked against the source and against the audit record), with `lake-manifest.json` (name field only changed), `lean-toolchain` (v4.30.0) and a new `lakefile.toml`. The identical sources build with no axioms beyond `propext`, `Classical.choice`, `Quot.sound`. To build from a fresh clone: `lake exe cache get` then `lake build`.

> Local source paths were removed from this file before publication (2026-11-30).

## 1. Source and what to copy

Source project: the author's private Lean workspace (Lake package `collatz_verify`).
- The `Stopping/` and `StoppingAudit/` folders are **untracked** in its git repository. Their only record is the working tree, plus the SHA-256 values in `STOPPING_AUDIT.md`.

| copy (byte-identical) | lines | purpose |
|---|---|---|
| `CollatzVerify/Stopping/Defs.lean` | 41 | definitions |
| `CollatzVerify/Stopping/GapCheck.lean` | 64 | Gap certificate, $l\ge18$, $k\le1538$ |
| `CollatzVerify/Stopping/Survival.lean` | 201 | Lemmas 1.1, 1.2, 1.4 |
| `CollatzVerify/Stopping/Terras.lean` | 148 | Terras bijection |
| `CollatzVerify/Stopping/Chernoff.lean` | 66 | Prop 1.5(i) |
| `CollatzVerify/Stopping/Constants.lean` | 178 | Cramér constants |
| `CollatzVerify/Stopping/BakerFree.lean` | 275 | Gap$_{20,2592}$, Lemma 1.3, $A'$, Prop 1.5(ii) |
| `CollatzVerify/Stopping/Hypotheses.lean` | 25 | `CFA'`, `CFA'_c` (OPEN, as `Prop`) |
| `CollatzVerify/Stopping/Spine.lean` | 210 | `cor_9_3b_bakerfree` |
| `CollatzVerify/StoppingAudit/Sanity.lean` | — | vacuity witnesses and sanity checks |
| `STOPPING_AUDIT.md` | — | the audit record; move to `docs/lean/` |
| `lake-manifest.json` | — | the exact pin (edit only the `"name"` field) |
| `lean-toolchain` | — | `leanprover/lean4:v4.30.0` |

Optional, for OPEN_PROBLEMS P7:
- `CollatzVerify/Parseval.lean`. Move its declarations from namespace `ZMod` into `CollatzVerify` before publishing, to avoid clashing with future Mathlib names. That edit breaks byte-identity, so record it.

**Do not copy:**
- `Basic.lean`, `FhatMagnitude.lean`, `QDiff2.lean`, `Theorem3.lean`, `Symbolic_prefix.lean`, `Test.lean`, `DiffGalois/`: other projects;
- `.lake/`;
- the source repository's `README.md` and its workflows.

**Byte-identity check.** After copying, compare SHA-256 values against the five recorded in `STOPPING_AUDIT.md` §6. Record SHA-256 values for the other four files at copy time.

## 2. Layout and namespace

```
collatz_det_project/
  lakefile.toml
  lean-toolchain
  lake-manifest.json
  CollatzVerify.lean            -- root: imports Stopping.Spine and StoppingAudit.Sanity
  CollatzVerify/
    Stopping/*.lean             -- byte-identical copies
    StoppingAudit/Sanity.lean
  BLUEPRINT/ ...                -- see §5
```
- **Namespace and module paths stay `CollatzVerify.Stopping`.** The blueprint's `\lean{…}` names, the audit record and the file hashes all depend on this. A rename (for example to `CollatzDet`) can come later, as its own reviewed PR.
- The new root `CollatzVerify.lean` replaces the source's, which imports only `CollatzVerify.Basic`. In the source project the Stopping library is **not** reachable from the default target; it was built file by file. Here it becomes the default target.

## 3. `lakefile.toml`

```toml
name = "collatz_det"
version = "0.1.0"
keywords = ["math", "collatz"]
defaultTargets = ["CollatzVerify"]

[leanOptions]
pp.unicode.fun = true
relaxedAutoImplicit = false
weak.linter.mathlibStandardSet = true
maxSynthPendingDepth = 3

[[require]]
name = "mathlib"
scope = "leanprover-community"
rev = "v4.30.0"

[[lean_lib]]
name = "CollatzVerify"
```

**Pin.** `lake-manifest.json` fixes Mathlib at commit `c5ea00351c28e24afc9f0f84379aa41082b1188f` (`inputRev v4.30.0`). The transitive pins are copied as they are:

| package | rev |
|---|---|
| plausible | `a456461b…` |
| LeanSearchClient | `c5d5b8fe…` |
| importGraph | `515cf9d0…` |
| proofwidgets | `a84b3e24…` (`v0.0.99`) |
| aesop | `558915ae…` |
| Qq | `a6e6c34c…` |
| batteries | `32dc18cd…` |
| Cli | `6b907cf1…` |

Copy the manifest rather than letting Lake resolve it. That keeps the exact build the audit was run against.

**`.gitignore`:** `/.lake`, plus `/BLUEPRINT/web`, `/BLUEPRINT/print` once a blueprint build exists.

## 4. Steps

| # | step | needs | notes |
|---|---|---|---|
| 1 | Copy the files in §1, check hashes, write the root module, `lakefile.toml`, `.gitignore` | writing only | can be done now, on request |
| 2 | **[GO] Mathlib cache download** (`lake exe cache get`) | network; several GB of disk under `.lake/packages` | Size disk and network first. Alternative: point at an existing local Mathlib checkout of the same commit. |
| 3 | **[GO] First build** (`lake build`) | for scale: the audit's builds peaked at 2.94 GB RAM with `LEAN_NUM_THREADS=4` | Run one process at a time, with an OS memory cap. Check `#print axioms` output against the expected three axioms. |
| 4 | **[GO] Re-run the Sanity file and spot-check mutants** | same as 3 | Confirms the port reproduces the audit. |
| 5 | Mutant/vacuity audit of Constants, BakerFree, Hypotheses, Spine | about 15–25 sequential builds; size them first | **[GO]** for the sweep size. This closes the main gap in STATUS §2. |
| 6 | **[GO] Blueprint tooling** (`leanblueprint`, needs `pip`) | Python env | See §5. |
| 7 | **[GO] Create the public repository and push** | account access | Do this only after the pre-publication checklist (§6). |
| 8 | CI: `leanprover/lean-action@v1` (build) and, later, the blueprint/docgen action | GitHub Actions | Use the source project's `lean_action_ci.yml` as a template. Drop the Pages permissions until docs are wanted. |

Each [GO] step is a separate approval. Approving one step does not cover the next.

## 5. Blueprint

- `BLUEPRINT/blueprint.tex` is written as a single self-contained file. It provides fallback definitions of `\lean`, `\leanok`, `\uses`, so it typesets with plain LaTeX.
- For `leanblueprint`, split it into `blueprint/src/content.tex` (the body), `web.tex` / `print.tex` (the standard leanblueprint wrappers) and `macros/common.tex` (the `\status` macro and theorem environments). Then run `leanblueprint web` and `leanblueprint checkdecls` after step 3.
- `checkdecls` will flag any `\lean{…}` name that does not exist. The names in `blueprint.tex` were taken from the Lean sources by reading, not by a build.

## 6. Pre-publication checklist

- [ ] License chosen. `Parseval.lean` carries an Apache-2.0 header; the Stopping files carry no header. Add a `LICENSE` and file headers.
- [ ] Author line and AI-use disclosure in `README.md` (present).
- [ ] This file's local paths removed.
- [ ] `docs/SCRUB_LOG.md` re-run against the final tree: no personal paths, machine names, cost figures or agent/session IDs.
- [ ] Steps 3–5 green, with `#print axioms` output recorded.
- [ ] `checkdecls` clean.
