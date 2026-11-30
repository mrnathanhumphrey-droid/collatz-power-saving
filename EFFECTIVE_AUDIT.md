# Independent audit: `CollatzVerify.Effective` (2026-11-30)

Library: `CollatzVerify/Effective/{Defs,LemmaT,Lattice,Hermite,TheoremC,TheoremU,U2,AxiomCheck}.lean` (1042 lines, 50 theorems).
Method: as STOPPING_AUDIT.md (faithfulness read, vacuity witnesses, mutants KILLED / SURVIVED-EQUIVALENT / SURVIVED-WEAK-SPEC).
Audit files: `CollatzVerify/EffectiveAudit/` only. Targets never edited. Builds sequential, LEAN_NUM_THREADS=2, timeout each.

Target SHA-256 (before audit):
- AxiomCheck 1064dd54…  Defs e0e1705a…  Hermite 1097c06a…  Lattice ee50277d…
- LemmaT f0f3bda2…  TheoremC 58b1b4d3…  TheoremU 952bfee4…  U2 f6ebc394…

Machine at start: 32 logical cores, 36 GB free of 66 GB.

## Progress log
- started; files read.
- Witness.lean (EffectiveAudit/) BUILDS, 0 errors, 0 sorry, 11.0 s, peak 1.81 GB, 2 threads (affinity 0x3), no leftover lean/lake.
  Genuine instance "row W" found by exact search: q = 3^8, B = 2^5, R = 1, I = 2, Z = 729/2, V0 = (64,-2),
  V1 = (31,-206), event e = (z,r) = (205,-1), v = 2V1 - V0 = 2·e^⊥, θ = 31/64 = [0;2,15,2], A = 15.
  Every identity-hypothesis of theoremU1_size, pq_bound, quadratic_U1, U2_exact_test, U2_red is the row's own exact value.

## 1. Faithfulness read (Task 1), 50 theorems

Conventions checked first: event y = e^⊥ = (r, −z); Lean `InGamma q B y` = q ∣ r − Bz ⇔ r ≡ Bz (source "2^k z ≡ r mod 3^a") ✓.
`Fw Z R v = Z|v_P| + R|v_Q|` = C5 §5 test "ρ|u_1| + Z|u_0|" with u_0 = P-coordinate ✓. `InBox`: |y_P| = |r| ≤ R, |y_Q| = |z| ≤ Z ✓ (pairing matches Fw: |det(y,u)| ≤ R|u_Q| + Z|u_P|).
Lean `IsEvent` drops "primitive" and "p ∤ z" and uses |z| ≤ Z (source |z| < Z): every no-event theorem is therefore about a LARGER event set — stronger than the source, never weaker. U2_exact_test adds `Primitive` back (correct; see M32).

| # | theorem | source | verdict |
|---|---|---|---|
| 1 | det_dvd_of_inGamma | C5 §2.3 / JB(i) | match |
| 2 | lemmaT_core | Lemma T core | match |
| 3 | abs_det_le_Fw | C5 §2.3 "det(y_e,u) = −r u_1 − z u_0" | match |
| 4 | lemmaT | C5 §4 Lemma T HOLDS | match (F(u) < q strict, as source) |
| 5 | lemmaT_of_dvd | Lattice/C5 1(b) precision p^j | match |
| 6 | eq_smul_of_det_eq_zero | standard | match |
| 7 | lemmaT_parallel | CONSOLIDATED §3 "every event parallel to u" | match |
| 8 | no_event_of_side | CONSOLIDATED §3 side condition |u_P| > R | match; Lean has (|u_P| > R ∨ |u_Q| > Z): stronger |
| 9 | primitive_event_eq_pm | certificate ⇔ direction | match |
| 10 | inGamma_comb | Λ ⊆ Γ' | match |
| 11–13 | det_comb_left/right/comb | C(i)/JB(ii) algebra | match |
| 14 | inGamma_of_dvd | Γ'(q) ⊆ Γ'(q') | match |
| 15 | inGamma_div | "primitive division keeps F(u) < p^j", membership half; e = v_p(g) | match |
| 16 | Fw_smul | F(g u) = |g| F(u) | match |
| 17 | Fw_div_lt | size half of primitive division | match (needs only g' ≠ 0, not p ∤ g': stronger) |
| 18–24 | Qw_nonneg, lagrange_w, det_sq_le_w, Bw_sub_smul, det_sub_smul, int_abs_le_sq, coeff_bound | helpers for Hermite | helpers; no source claim |
| 25 | hermite_two | Hermite γ₂ = 2/√3 on diag(Z,R)Λ, covol ZRΔ | match; constant sharp (hexagonal probe in Witness) |
| 26 | Fw_sq_le | ℓ¹ ≤ √2 ℓ² | match |
| 27 | hermite_Fw | F² ≤ (4/√3)ZRΔ | match |
| 28 | gauss_row_bound | external review (b): F ≤ (2/(3·3^{1/4}))q ≈ 0.5066q when ZRΔ = q²/9 | match as an EXISTENCE statement (some primitive combination). NOTE: source says "the Gauss-reduced vector"; Lean does not identify which vector. JB only needs existence + F < q, so nothing downstream is weakened. |
| 29 | theoremC_identity | S2 §2.2(i): g_i|⟨u'_n,e⟩| = q_i Δ, g_i|⟨u'_{n+1},e⟩| = |p_i| Δ, v = q_i V1 − p_i V0 | match (c1 ↔ q_i, c0 ↔ p_i; sign absorbed by |·|) |
| 30 | abs_ipe_le_Fw | JB(iii) | match |
| 31 | content_mul_dvd_index | JB(iv) g*·F' ∣ I (S2 2.1(b),(c)) | match; hypotheses F' ∣ all four coords, F' ⊥ q = definition of side-coprime part. Stronger (any such F'). |
| 32 | theoremJB | JB: event ⇒ |c1|F'q ≤ F(V_n), |c0|F'q ≤ F(V_{n+1}) | match. Event enters through hv (v = g e^⊥) and hgI (|g|F' ≤ I), which #4/#7 and #31 supply. |
| 33 | theoremJB_rside | REDTEAM_JB Step 5: |v_P|F' ≤ IR | match |
| 34 | theoremU1_size | U_S1 §2 U1 (a)–(c) | match; the 7 hypotheses are exactly §1 identities + C(i) + box + r-side. All are satisfied by row W (Witness). |
| 35 | legendre_step | U1(d) Legendre | match; conclusion "c0/c1 = θ.convergent n" (as ℚ). Source also says c1 = ±q_i: follows from coprimality, not stated in Lean (cosmetic). Coprimality hyp unused by proof (log note). |
| 36 | theoremU1_convergent | U1(d) | match (hyp 1+ε < 9j²/2, as source) |
| 37 | pq_bound | U1(d) "s_i ∈ (A, A+2)", "A+2 > 9j²/(1+ε)" | match; CF identity |tθ−p| = 1/(αt+t') is a HYPOTHESIS (stated in log). A is a free real with α < A+1 (A = ⌊α⌋ in use); the doc's "A ≤ α" is not a hypothesis (not needed). Satisfied exactly by row W's CF (α = 31/2, t' = 1). |
| 38 | quadratic_U1 | external review r2 (5): X > 3s/(1+ε), L > 9s²/(1+ε), A+2 > … | match; |η| = εX²/L relaxed to ≤ (stronger). Identities (3) are HYPOTHESES via hP, hQ (stated in log). Satisfied by row W with η, ε exact. |
| 39 | two_vector_no_event | external review r2 §2 adjacent-vector exclusion | match |
| 40 | adjacent_bound | external review r2 (1) threshold (3+√(5−4ε))/2 | match, sufficiency direction only (the one used). NOTE: inequality (1) F(v_{i+1})/q ≤ (y+(1+ε)/y)/3 itself is not formalized; this is the scalar inequality only. |
| 41 | adjacent_bound_two | "1 < y ≤ 2" | match |
| 42 | band_edge_short | external review r2 §2: F(v_i)/q < (2+ε)/3 | scalar inequality only; the identity F(v_i)/q = (X/L + |1+η|/X)/3 is not formalized (NOTE, same kind as #40). |
| 43 | det_eq_q_mul_detC | external review r2 §3 |det C| = I | match |
| 44 | sq_dvd_detC | h² ∣ I | match |
| 45 | h_mul_H_dvd_detC | (2) H_i ∣ I/h | match (H written as gcd(tT1 − pT0, tQ1 − pQ0) = gcd(T_i, Q_i)) |
| 46 | H_dvd_g_dvd_qH | "H_i ∣ g_i, g_i/H_i a power of p" | match (g ∣ qH with q = p^a gives the power-of-p claim) |
| 47 | inGamma_div_iff | full-precision criterion | match |
| 48 | g_dvd_T_iff | "full congruence iff g_i = H_i" | match |
| 49 | U2_exact_test | external review r2 (4) | match for PRIMITIVE events (source definition); strict |z| < Z of (4) replaced by ≤ consistently with InBox. Lemma-T parallelism is a hypothesis `hpar`, discharged by lemmaT_parallel / lemmaT_of_dvd in Witness (both a positive and a precision-loss negative case). |
| 50 | U2_red | U_S1 §3.1 U2-red | match (non-log form of lg J' ≤ min(zroom, rroom) and 9F'²J'² ≤ s(1+ε)) |

No statement is weaker than its math claim. No hypothesis is over-strong: every hypothesis set is met by concrete data (§2).

## 2. Vacuity witnesses (Task 2): `EffectiveAudit/Witness.lean` builds (0 errors, 0 sorry)

Every one of the 50 theorems' hypothesis sets (all main ones, plus the helpers) is instantiated at concrete data.
PRIORITY theorems, which take identities as hypotheses, all on the genuine row W (q = 3^8, B = 2^5, R = 1, I = 2, Z = 729/2, V0 = (64,-2), V1 = (31,-206), event (z,r) = (205,-1)):
- theoremU1_size: q = 6561, I = 2, g = 2, j = 1, Qb = 32/3, P0 = 64, ε = 1/11664, θ = 31/64, ip = ⟨V0,e⟩ = 13122, v_P = -2, (c0,c1) = (1,2). The hypotheses hC, hZP, hP0, hgj and hvP are the row's EXACT identities, and hvR is tight (|r| = R).
- pq_bound: θ = 31/64 = [0;2,15,2], t = 2, p = 1, t' = 1, α = 31/2 (true complete quotient), A = 15. The CF identity |2θ−1| = 1/32 = 1/(α·2+1) holds exactly.
- quadratic_U1: s = I/H_i = 1, X = 16/3, L = 16, η = −1/6561 (equal to εX²/L exactly), 3sX/L = 1 (tight), (3s/X)|1+η| < 1, L = 16 < A+2 = 17.
- U2_exact_test, positive case on row W: u = e^⊥, v = 2u, T = −2, hpar discharged by lemmaT_parallel. The iff then yields an actual primitive event.
- U2_exact_test, negative precision-loss case: q = 27, B = 32, Z = 1, R = 4, v = (−12,−3), g = 3, T = −4. hpar is discharged by Lemma T at precision 9. The test correctly gives "no primitive event".
- U2_red on row W: F' = J' = 1, δ = 1/32 (hb tight).
- content_mul_dvd_index is also run on row W' (q = 81, I = 4, g = 2, F' = 2), so the F' factor is genuinely exercised.
- no_event_of_side: q = 27, u = (5,−1), R = 4. Control: with R = 5, the same u IS an event.
- two_vector_no_event: (5,−1), (2,5) in Γ'(27,32).
- adjacent_bound: tested at y = 2.5, which needs the sharp threshold (3+√5)/2.
- Hermite: sharp at the hexagonal lattice (bound = 4 = min).
Note: row W is a genuine lattice/event instance, but not a Padé row. A real Padé band row is not expected to have an event, and an event is exactly what these theorems assume.

## 3. Mutants (Task 3): 38 built, 38 KILLED, 0 survivors

Method:
- **single**: the mutant imports the original module and restates the theorem with its original proof under a `_mut` name.
- **chain** (Defs changes): Defs + LemmaT + Lattice + TheoremC + U2 are concatenated into one file under a new namespace.
- Each mutant was built alone with `lake env lean`, LEAN_NUM_THREADS = 2, affinity 0x3, and a 400 s timeout.

| # | mutation | result | how | semantic |
|---|---|---|---|---|
| M01 | lemmaT F(u) < q → ≤ q | KILLED | linarith | false (Semantics: q=2 example) |
| M02 | lemmaT drop hu | KILLED | unknown id | false |
| M03 | lemmaT_core < → ≤ | KILLED | type mismatch | false (det = ±q) |
| M04 | side |u_P| > R → ≥ R | KILLED | linarith | false (u is an event when |u_P| = R) |
| M05 | side drop primitive | KILLED | unknown id | false (u = 2u0, u0 event) |
| M06 | side swap Z/R | KILLED | linarith | false |
| M07 | Fw swap Z/R pairing (chain) | KILLED | abs_det_le_Fw, abs_ipe_le_Fw | false |
| M08 | InBox swap Z/R (chain) | KILLED | abs_det_le_Fw, no_event_of_side, U2_exact_test | false |
| M09 | det sign flip (chain) | KILLED | det_dvd, abs_det_le_Fw, eq_smul, theoremC_identity, content_mul_dvd_index, det_eq_q_mul_detC | killed by proof shape; only det_eq_q_mul_detC is semantically false; the rest are sign-invariant |
| M10 | Hermite √3 → 2 (constant 1) | KILLED | show | false (hexagonal) |
| M11 | Hermite ≤ → < | KILLED | show | false (Semantics, hexagonal) |
| M12 | Gauss 3^{1/4} → 3^{1/2} | KILLED | unsolved goals | false (Semantics, diamond lattice) |
| M13 | Gauss row q²/9 → q²/8 | KILLED | rewrite | **proof-shape kill; mutant TRUE** (optimal constant is √2/3 ≈ 0.4714, §4 note 1) |
| M14 | ℓ¹ ≤ √2ℓ²: 2 → 1 | KILLED | linarith | false (Semantics) |
| M15 | C(i) c1 ↔ c0 | KILLED | unsolved | false |
| M16 | JB drop F' from |g|F' ≤ I | KILLED | mod_cast | false (row W with F' = 2) |
| M17 | JB ≤ → < | KILLED | type mismatch | false (Semantics: equality case) |
| M18 | content drop F' ⊥ q | KILLED | unknown id | false (V = (3,0),(0,3), q = 3) |
| M19 | content drop (c0,c1) coprime | KILLED | unknown id | false |
| M20 | U1(c) 9 → 10 | KILLED | unsolved | false (Semantics: (a),(b) tight) |
| M21 | U1 r-side g·R → g·Z | KILLED | type mismatch | false |
| M22 | U1(d) 9j²/2 → 9j² | KILLED | linarith | false (θ = 2/5, 1/3 not a convergent) |
| M23 | Legendre 1/2 → 1 | KILLED | linarith | false (same) |
| M24 | pq α < A+1 → A+2 | KILLED | linarith | false |
| M25 | pq drop t' ≤ t | KILLED | linarith | false |
| M26 | quadratic U1 9 → 10 | KILLED | type mismatch | false (X = 3.05, L = 9.15) |
| M27 | quadratic U1 hQ < → ≤ | KILLED | rewrite | false (X = 3s) |
| M28 | adjacent 5−4ε → 6−4ε | KILLED | linarith | false (y = 2.7) |
| M29 | adjacent_two y ≤ 2 → 3 | KILLED | linarith | false |
| M30 | band-edge (2+ε)/3 → (1+ε)/3 | KILLED | linarith | false |
| M31 | two-vector drop independence | KILLED | unknown id | false |
| M32 | U2 test drop Primitive | KILLED | rcases | false (log note confirmed) |
| M33 | U2 test |v_Q| ≤ gZ → gR | KILLED | type mismatch | false |
| M34 | inGamma_div drop p ∤ g' | KILLED | unknown id | false |
| M35 | U2_red 9 → 10 | KILLED | type mismatch | false |
| M36 | g ∣ qH → g ∣ H | KILLED | type mismatch | false (T=1, Q=3, B=0, q=3) |
| M37 | h·H ∣ detC drop coprime | KILLED | unknown id | false (p = t = 0) |
| M38 | Fw_div_lt drop g' ≠ 0 | KILLED | unknown id | false |

Builds: 38 mutants + 4 Witness + 3 Semantics + 1 AxiomCheck rerun, all sequential. 9.4–13.0 s each, peak 1.89 GB, 0 leftover lean/lake after each.
AxiomCheck rerun: 50 theorems, 44 × [propext, Classical.choice, Quot.sound], 5 × [propext, Quot.sound], 1 × [propext]. No sorryAx, no ofReduceBool.
Target SHA-256 values are unchanged after the audit (all 8 files).

## 4. Verdict: SOUND WITH NOTES

1. gauss_row_bound's 0.5066q (2/(3·3^{1/4})) is valid but not sharp. The ℓ¹ ball's critical determinant (a parallelogram, Δ = vol/4) gives min F ≤ √(2ZRΔ) = (√2/3)q ≈ 0.4714q, and this is attained by the diamond lattice (Semantics). This is a note, not a defect, since only F < q is used. It is also why M13 is a true statement.
2. gauss_row_bound is an existence statement ("some primitive combination"). It does not say which vector is the Gauss vector, which is consistent with external review's counterexample to Gauss = band-edge. Downstream needs only existence.
3. adjacent_bound and band_edge_short formalize only the scalar inequalities. The identities F(v_i)/q = (X/L+|1+η|/X)/3 and (1) for v_{i+1} are not in Lean. Likewise pq_bound, quadratic_U1, theoremU1_size and U2_exact_test take the CF and coordinate identities as hypotheses (as the log states). The witnesses show these are consistent and met by a real instance.
4. Box |z| ≤ Z and an IsEvent without primitivity or p ∤ z make every no-event theorem stronger than the source. U2_exact_test correctly re-adds Primitive.
5. Cosmetic: legendre_step's coprimality hypothesis is unused, and "c1 = ±q_i" is not stated.
