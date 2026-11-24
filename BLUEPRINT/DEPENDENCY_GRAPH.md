# Dependency graph

These are the same nodes as [blueprint.tex](blueprint.tex) (labels in brackets). An arrow `X --> Y` means "X is used to prove Y".

**Colours:**

| colour | status |
|---|---|
| green | PROVED-LEAN |
| light green | PROVED-LEAN, built but not yet mutant-audited |
| blue | PROVED-PAPER |
| orange | SKETCH |
| red | OPEN |
| grey | CITED (published theorem) |
| white, dashed | remark / witness (a statement about the method) |

## 1. Lean layer and the spine

```mermaid
flowchart TD
  classDef lean fill:#2e7d32,color:#fff,stroke:#1b5e20;
  classDef leanNA fill:#a5d6a7,color:#000,stroke:#2e7d32;
  classDef paper fill:#1565c0,color:#fff,stroke:#0d47a1;
  classDef sketch fill:#ef6c00,color:#fff,stroke:#e65100;
  classDef open fill:#c62828,color:#fff,stroke:#8e0000;
  classDef cited fill:#9e9e9e,color:#000,stroke:#616161;
  classDef remark fill:#fff,color:#000,stroke:#000,stroke-dasharray:4 3;

  Defs["Defs: T, e, o, C, x, W, Survives, A, Gap<br/>[def:shortcut, def:window, def:gap]"]:::lean
  GapSound["gapLoop_sound [lem:gaploop-sound]"]:::lean
  Gap18["Gap 18 1538 (kernel) [lem:gap-18-1538]"]:::lean
  GapMono["gap_mono [lem:gap-mono]"]:::lean
  Gap20["Gap 20 2592 (kernel) [lem:gap-20-2592]"]:::leanNA
  L11["Lemma 1.1 affine [lem:affine]"]:::lean
  L12["Lemma 1.2 direction [lem:direction]"]:::lean
  Cb["C_bound [lem:C-bound]"]:::lean
  L14["Lemma 1.4 exactness [lem:exactness]"]:::lean
  SA["survivor_alive [cor:survivor-alive]"]:::lean
  TS["Terras shift [lem:terras-shift]"]:::lean
  TB["Terras bijection, Cor 2.3 [prop:terras-bij]"]:::lean
  CW["card_le_sum_weights [lem:card-weights]"]:::lean
  P15i["Prop 1.5(i) [prop:chernoff-i]"]:::lean
  K["Constants: r = -log2 rho, 0 < r < 1/2 [lem:constants]"]:::leanNA
  L13["Lemma 1.3 Baker-free [lem:bakerfree-1-3]"]:::leanNA
  AeqA["A' = A for 19 <= l <= 2592 [lem:Aprime-eq-A]"]:::leanNA
  P15ii["Prop 1.5(ii) [prop:chernoff-ii]"]:::leanNA
  CFAp["CF_A'(L,k), CF_A'[c] (Prop defs) [def:CFAprime, def:CFAprime-c]"]:::open
  WB["window_bound, g(L) -> 1 [lem:window-bound]"]:::leanNA
  Spine["SPINE: CF_A'[c] => T_c, any C > 3*2^r [thm:spine]"]:::leanNA
  Tc["T_c [def:Tc]"]:::lean

  Defs --> GapSound --> Gap18
  GapSound --> Gap20
  Defs --> GapMono
  Defs --> L11 --> L12
  Defs --> Cb
  L11 --> L14
  L12 --> L14
  Cb --> L14
  Gap18 --> SA
  GapMono --> SA
  L14 --> SA
  Defs --> TS --> TB
  L14 --> P15i
  CW --> P15i
  Gap18 --> P15i
  L11 --> L13 --> P15ii
  CW --> P15ii
  Gap18 --> AeqA
  Gap20 --> AeqA
  GapMono --> AeqA
  P15ii --> WB
  K --> WB
  CFAp --> WB
  WB --> Spine
  CFAp --> Spine
  Tc --> Spine
```

## 2. Pen-and-paper chain into the spine

```mermaid
flowchart TD
  classDef lean fill:#2e7d32,color:#fff,stroke:#1b5e20;
  classDef leanNA fill:#a5d6a7,color:#000,stroke:#2e7d32;
  classDef paper fill:#1565c0,color:#fff,stroke:#0d47a1;
  classDef sketch fill:#ef6c00,color:#fff,stroke:#e65100;
  classDef open fill:#c62828,color:#fff,stroke:#8e0000;
  classDef cited fill:#9e9e9e,color:#000,stroke:#616161;
  classDef remark fill:#fff,color:#000,stroke:#000,stroke-dasharray:4 3;

  ST["p-adic Subspace Theorem (Schlickewei / Ridout) [thm:subspace]"]:::cited
  Ell["Ellison 1971 [thm:ellison]"]:::cited

  ThS["Theorem S (mod ST) [thm:S]"]:::paper
  T1A["A2D T1 collision criterion [lem:A2-T1]"]:::paper
  T2A["A2D T2 Bohr separation (mod ST) [lem:A2-T2]"]:::paper
  T3A["A2D T3 first moment [lem:A2-T3]"]:::paper
  A["(A): excess 2^0.2172m, T4 + 3-adic sieve (mod ST) [thm:A]"]:::paper

  Tri["T1 triangle partition, all eps < 1/2 [lem:T1]"]:::paper
  T2w["T2 white exits, eps < 1/13 [lem:T2]"]:::paper
  LB["Lemma B, eps < 1/4 [lem:B]"]:::paper
  LE["Lemma E, eps < 1/5 [lem:E]"]:::paper
  SM["exit supermartingale + Ville [lem:supermart]"]:::paper
  PM["Prop M (small triangles) [prop:M]"]:::paper
  R2["Theorem R2, two triangles (mod ST) [thm:R2]"]:::paper
  BR["bounded R [prop:boundedR]"]:::sketch
  HS["H_S: medium-triangle chain bound [def:HS]"]:::open
  DCB["DCB_kappa (stronger) [def:DCB]"]:::open
  DH["DCB_kappa => H_S [lem:DCB-HS]"]:::paper
  CM["change of measure; (U) SKETCH [lem:change-measure]"]:::sketch
  Sh["shell reduction [prop:shell]"]:::sketch
  BfH["(B**) at rate 0.1815 from coverage [thm:Bss-from-HS]"]:::sketch
  Bss["(B**) [def:Bss]"]:::open

  CD["COLL = (A) x (B**)^2, borrow coupling O(m^4) [thm:coll-decomp]"]:::paper
  T5["T5: COLL <= (B**) at 0.1815 [thm:T5]"]:::paper
  COLL["COLL(l,m) [def:coll]"]:::open
  Fac["CFA Thm 2/3 exact factorisation [thm:factorisation]"]:::paper
  HSum["CFA Lemma 1.1 head sum [lem:head-sum]"]:::paper
  LV["Lemma V: Var <= 1.219 rho^m [lem:var]"]:::paper
  Pl["Plancherel + CS: COLL => CF_A(l,l+m) [prop:plancherel]"]:::paper
  Bal["CFA Lemma 1.3 ballot bound [lem:ballot]"]:::paper
  Head["CFA Thm 1: CF_A on head range (no count gain) [thm:cfa-head]"]:::paper
  CFA["CF_A[c] [def:CFA]"]:::open
  C93["Cor 9.3b paper: CF_A[c] => T_c, C = 3*2^r [cor:93b-paper]"]:::paper
  Br["bridge CF_A[c] => CF_A'[c] [lem:bridge]"]:::paper
  Spine["SPINE (Lean) [thm:spine]"]:::leanNA
  TB["Terras bijection (Lean) [prop:terras-bij]"]:::lean
  P15i["Prop 1.5(i) (Lean) [prop:chernoff-i]"]:::lean
  AeqA["A' = A to 2592 (Lean) [lem:Aprime-eq-A]"]:::leanNA
  Main["Conditional main theorem: T_c, c ~ 0.03-0.04 (H_S) / 0.10 (DCB) [thm:main-conditional]"]:::sketch

  Stair["staircase witness [rem:staircase]"]:::remark
  Carp["carpet witness [rem:carpet]"]:::remark

  ST --> ThS --> T2A
  T1A --> T2A --> A
  T3A --> A
  ST --> R2
  ThS --> R2
  Tri --> T2w --> LE
  Tri --> LB
  Tri --> R2
  Tri --> LE
  LE --> SM --> PM
  R2 --> BR
  DCB --> DH --> HS
  Tri --> CM
  Bss --> Sh
  Sh --> BfH
  CM --> BfH
  PM --> BfH
  HS --> BfH
  ThS --> BfH
  R2 --> BfH
  BfH --> Bss
  A --> CD
  Bss --> CD
  CD --> T5
  A --> T5
  T5 --> COLL
  HSum --> Fac
  TB --> HSum
  TB --> Fac
  Fac --> Pl
  LV --> Pl
  COLL --> Pl
  Pl --> CFA
  HSum --> Head
  Bal --> Head
  CFA --> C93
  P15i --> C93
  Ell --> C93
  CFA --> Br
  Ell --> Br
  AeqA --> Br
  Br --> Spine
  Spine --> Main
  C93 --> Main
  T5 --> Main
  BfH --> Main

  Stair -.-> HS
  Carp -.-> HS
  LB -.-> Stair
  BR -.-> Stair
```

**How to read graph 2.**
- The only red node that is a genuine open hypothesis is **H_S**. DCB_kappa is a stronger alternative to it, and implies it.
- Every other red node is an intermediate statement (CF_A[c], COLL, (B**)). Each becomes proved once the chain below it is.
- The dashed witnesses do not prove anything. They show that the proved local constraints cannot by themselves give H_S.
- The orange nodes on the path (shell reduction, change of measure, (B**) from coverage, final constants) are SKETCH, and each needs a written proof before the chain is complete.
