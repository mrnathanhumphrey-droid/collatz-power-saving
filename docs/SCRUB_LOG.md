# Scrub log

The notes in `docs/notes/` were copied (not moved) from the private working folder on 2026-11-24 and then scrubbed.
- **Scrubbed:** agent and session identifiers, internal scratch paths and machine paths, spend figures, and personal information.
- **Kept unchanged:** the mathematics, status tags, struck-through text and dated audit annotations.
- **In the table below,** quoted "before" strings have the author's first name replaced by `<first name>`, and machine paths replaced by `<private path>`, so this log does not re-leak them.
- **Method:** literal string replacement. The originals were hashed before and after; they are unchanged.

## Per-file edits

| file | before | after |
|---|---|---|
| REDUCTION_LD | "(11-24 late, approved by <first name>)" | "(11-24 late, approved by the author)" |
| REDUCTION_LD | " (scratchpad \`minus1/\`)" (2 places) | " (internal computation logs, not published)" |
| REDUCTION_LD | "### 6.4 <first name>'s corpus context" | "### 6.4 Corpus context" |
| REDUCTION_LD | "It is a run, so it needs <first name>'s go and sizing" | "It is a run, so it needs sizing and approval" |
| REDUCTION_LD | "and scratchpad \`minus1/{ya_core,…}.py\`" | "and internal scripts \`{ya_core,…}.py\`" |
| REDUCTION_LD | "it needs sizing and <first name>'s go." | "it needs sizing and approval." |
| CFA_HEAD | "\`scratchpad/cfhead/ba_head_checks.py\`" | "\`cfhead/ba_head_checks.py\` (internal script, not published)" |
| CFA_HEAD | " (full scratchpad path: \`<private path>\\<session id>\\scratchpad\\cfhead\\\`)" | removed |
| CFA_HEAD | "Measurements approved by <first name>" | "Measurements approved by the author" |
| CFA_HEAD | "It is a run, so it needs <first name>'s go." | "It is a run, so it needs approval." |
| ZU_DECAY | "(needs <first name>'s go; 1 core, <1 GB)" | "(needs approval; 1 core, <1 GB)" |
| ZU_DECAY | "from the on-disk text (scratchpad \`v7/tao_v7_mu.txt\`, pp. 37–56)" | "from a local text extract of arXiv 1909.03562v7 (pp. 37–56)" |
| ZU_DECAY | "written by the other agent" | "written in a parallel work stream" |
| A2_DENSITY | "after <first name>'s go on build 1" | "after the author's go on build 1" |
| SUBSPACE_LBEXP | "<first name>'s go on the build"; "later; <first name>'s go)" (2 places) | "the author's go …" |
| SUBSPACE_LBEXP | "another agent has that." | "a parallel work stream (WH_CONSTANTS) handles that." |
| SUBSPACE_LBEXP | "which the parallel agent may improve" | "which a parallel work stream may improve" |
| WH_CONSTANTS | "from the on-disk text (\`scratchpad/v7/tao_v7_mu.txt\`, pp. 35–50)" | "from a local text extract of arXiv 1909.03562v7 (pp. 35–50)" |
| LARGE_EPS | "(for <first name>'s ruling; not applied)" | "(for the author's ruling; not applied)" |
| DCB_KAPPA | "resolution pass, <first name>'s go;" | "resolution pass, the author's go;" |
| DCB_KAPPA | "The Lean agent found" | "The Lean formalisation pass found" |
| DCB_KAPPA | "The agent's choice is right" (3 places); "the agent's draft" (2); "the agent's \`cone\`" | "The Lean draft's choice is right"; "the Lean draft"; "the Lean draft's \`cone\`" |
| LIT_largedev | " A local copy is at <private path>\\chang_2603.txt." | removed |
| LIT_largedev | "plus local greps of <private path> (*.md, *.txt)" | "plus local greps of the author's private Collatz notes archive (*.md, *.txt)" |
| LIT_largedev | "\`<private path>\\H12_…txt\`", "…H10_…txt\`" | "private archive text extract \`H12_….txt\`", "… \`H10_….txt\`" |
| LIT_largedev | "listed in \`<private path>\\bibliography.md\`" | "listed in a private bibliography file" |
| LIT_LATTICE3 | "read from local text \`scratchpad\\v7\\tao_v7.txt\`" | "read from a local text extract" |
| LIT_LATTICE3 | "(VP) Tao v7 local text: <private path>\\<session id>\\scratchpad\\v7\\tao_v7.txt (lines 984–997)" | "(VP) Tao v7: local text extract of arXiv 1909.03562v7 (lines 984–997)" |
| AUDIT/CHANGELOG | "in \`<private path>\`" | "in \`docs/notes/\`" |
| AUDIT/A4_arith_wh | "This uses the agent's formula" | "This uses the source file's formula" |

## Deliberately kept

- **Compute sizes** such as "1 core, 13 s wall, peak 855 MB". They are provenance for data tables, not spend.
- **Internal script and output file names** (`ah_cf.txt`, `cfhead/bd_arcs.py`, …). These are bare names with no paths; docs/README.md says they are unpublished.
- **First-person red-team phrasing** ("I did not re-derive …"). It is part of the honest status record.
- **The phrase "the reviewer"** in LIT_INSELMANN. It refers to an unnamed reader of an earlier draft.
- **The literature entry for Chang, arXiv 2603.11066** (an LLM-assisted preprint). It is a public citation.

## Checks run after scrubbing

- A search of `docs/notes/` for the author's first name, `scratchpad`, `AppData`, session-id fragments, drive-letter paths (`C:\`, `D:\`, `R:\`), model and product names, collaborator names, and the word "agent". **No hits.**
- A search for currency and billing patterns: **no hits.** No spend figures appeared in these notes.

**Re-run these checks on the whole tree before publishing.** LEAN_PORT_PLAN.md deliberately contains local source paths until the port is done.

## 2026-12-29: the `effective/` bundle

The audits, code and logs in `effective/` were copied from the private working folder and scrubbed by a script with literal and regular-expression replacements. The script asserts that no first name, machine path, private folder name or local tool name remains in the audits.
- **Audits:** each reference to a round text's private path now reads "Astra round RNN text (not in this repository; available on request)". Lines and clauses recording workflow approvals ("<first name>'s go …", "at <first name>'s request", "<first name>'s ruling …") were removed or neutralised. Internal script paths now read `effective/code/`. The mathematics, verdicts and numbers are unchanged.
- **Code:** byte-identical, except the first comment line of `vr145_run.py` and `vr146_run.py`, which named a local tool. `vr139_r104_check.py` keeps an internal folder name in its first comment line, so that it stays byte-identical to its audited hash; that folder name is not personal information.
- **Logs:** byte-identical. `effective/.gitattributes` stores code and logs byte-for-byte (`-text`), so the hashes in `effective/VERIFICATION.md` match the repository.
- **Not published:** the round texts themselves, and the compiled `.exe` files.

## 2026-12-30: the N₀-reduction additions to `effective/`

The two audits of the threshold reductions (`REAUDIT_N0_TIERB`, `REAUDIT_RECOUNT74`), their scripts and their logs were added by a second script in the same way.
- **Audits:** references to the computation passes that the audits check now read "the n0red / n0ext / recount74 pass" or "the first pass". Private working-folder paths now point to `effective/code/`. A pointer to private write-up notes now reads "planned for the full proof". Two decision headers lost a first name. The script asserts that no first name, machine path, private folder name or local tool name remains.
- **Code and logs:** byte-identical to the audited copies. Their comments and output lines still use the word "subagent" for the first pass, and the logs keep the launcher's resource lines, as in the 2026-12-29 bundle. Script and log names carry a prefix for the pass that produced them; `effective/VERIFICATION.md` maps the bare log names used in the audit text.
- **Not published:** progress notes of the passes, the exponent-push exploration (not audited), and local Lean launchers.
