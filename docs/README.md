# Notes index

These are scrubbed copies of the working notes (originals are kept privately). The mathematics, the status tags and the dated in-place corrections are unchanged. The only changes are listed in [SCRUB_LOG.md](SCRUB_LOG.md). The canonical summary is [../STATUS.md](../STATUS.md). Where a note and STATUS.md disagree, the later dated annotation wins; please report the disagreement.

Read the notes in this order:

| note | what it contains | key nodes |
|---|---|---|
| [REDUCTION_LD](notes/REDUCTION_LD_2026_11_24.md) | notation and constants; survival criterion; Terras; Chernoff reduction; the model; CF_A; **Cor 9.3b (CF_A[c] ⇒ T_c)** | §0, §1, §2, §9, Cor 9.3b |
| [CFA_HEAD](notes/CFA_HEAD_2026_11_24.md) | CF_A on the head range (Thm 1); ballot Lemma 1.3; exact factorisation; **Plancherel step CF_A ⇐ COLL and Lemma V** (§8.1); data | §1, §2, §8 |
| [ZU_DECAY](notes/ZU_DECAY_2026_11_24.md) | Fourier decay of the 2-adic variable; shell reduction (Prop 2.4); white-hit route (§WH); **COLL decomposition and borrow coupling** (§COLL-B) | §2, §WH, §COLL-B |
| [A2_DENSITY](notes/A2_DENSITY_2026_11_24.md) | **(A)**: T1–T5, 3-adic sieve (A2-loc), cross-class gap A2-loc.4 | §1–§5, §A2-loc |
| [SUBSPACE_LBEXP](notes/SUBSPACE_LBEXP_2026_11_24.md) | **Theorem S**; single-triangle bound; **R2** and bounded R (§8); route (b) and the staircase (§9); route (d) (§10) | §3, §5, §8–§10 |
| [WH_CONSTANTS](notes/WH_CONSTANTS_2026_11_24.md) | triangle lemmas T1/T2; change of measure; free black density; constants ledger; what blocks c ≈ 0.4 | §2, §4–§7 |
| [LARGE_EPS](notes/LARGE_EPS_2026_11_25.md) | **Lemma B, Lemma E, Prop M**; staircase and carpet at large ε; arithmetic of the staircase; c under H_S | §0–§4 |
| [ROUTE_F](notes/ROUTE_F_2026_11_25.md) | (B**) off an exceptional frequency set; large-values lemma; height cut h* | §0, §2.2, §4 |
| [DCB_KAPPA](notes/DCB_KAPPA_2026_11_24.md) | DCB_κ stated in one place; **frozen statements of H_S and Prop M**; Ellison check | §2, §Frozen statement |
| [LIT_INSELMANN](notes/LIT_INSELMANN_2026_11_24.md) | what Inselmann (arXiv 2402.03276) proves, and why it does not give T_c | §0 |
| [LIT_largedev](notes/LIT_largedev_2026_11_24.md) | literature on large deviations, O(log n) stopping times, records | — |
| [LIT_LATTICE3](notes/LIT_LATTICE3_2026_11_24.md) | short vectors of Λ(3^o, 2^K): Subspace, Bugeaud–Laurent, Vandehey, Rhin | §0, §2 |
| [LIT_X2X3](notes/LIT_X2X3_2026_11_25.md) | ×2×3 literature for the θ-field (BLMV, Gayfulin–Moshchevitin, Vandehey) | §0 |
| [AUDIT_2026_11_24/](notes/AUDIT_2026_11_24/) | four independent read-only audits (A1 scope, A2 reduction, A3 COLL, A4 arithmetic/WH), the CHANGELOG of the fix pass, and the LEDGER | LEDGER |

**Referenced but not included.** These are cited inside the notes but not copied here:
- `ZU_DECAY_CHECK_2026_11_24.md` (the check behind "Prop 2.4 VERIFIED");
- `LEMMAS_2026_11_24.md`;
- the companion Tao note;
- an in-progress, unaudited chain attempt for H_S.

Script and output names such as `ah_cf.txt` or `cfhead/bd_arcs.py` refer to internal computation logs that are not published. Numbers quoted from them are data, not proofs.

**Lean.** The Lean sources are not in this tree yet (see [../LEAN_PORT_PLAN.md](../LEAN_PORT_PLAN.md)). Their audit record is `STOPPING_AUDIT.md` in the source project, and it will move to `docs/lean/` in the port.
