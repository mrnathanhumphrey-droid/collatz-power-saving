# LIT_LATTICE3: what the literature says about short vectors of $\Lambda(3^o,2^K)$ (2026-11-24)

**Scope.** Literature check only: reading, web search, web fetch. No compute was run.
**Serves.** ZU_DECAY §WH (Hypothesis LB) and CFA_HEAD §8 (hypothesis COLL, route 8.4.5).
**Tags.**
- [V] = read in the source (abstract or theorem text fetched today).
- [M] = from memory or a secondary source. Check before citing.
- [D] = my own derivation in this note, not in the literature. SKETCH level unless marked PROVED.
- [V-sec] = the exact statement was read, but in a secondary source that quotes it; the primary text was not read.

**Verification pass (2026-11-24, later; reading and web only).** Changes are marked **(VP)**. Summary:
- **Rhin:** exponent 13.3 [V-sec]. The bounded-height extension is corrected.
- **Vandehey:** exact statements [V]. The ε-dependence of δ is derived.
- **Moshchevitin–Ushanov:** prime modulus only [V].
- **§2.2 Subspace:** redone, now PROVED modulo the Subspace Theorem. It is stronger than first stated: uniform in $o$ for $K\ge K_0(\varepsilon)$.
- **Bugeaud–Laurent:** exact form [V-sec]. The exclusion range is corrected to $2^{K/(158E^2)}$, $E\approx\max(10,\ln o)$.
- **Tao Prop 1.17:** [V] in v7. It is superpolynomial, not polynomial.
- **Stewart:** constant corrected [V-sec].
- **New finds:** Bugeaud arXiv 2608.23017; Shkredov 2603.14116; MMS 2212.14646; Steele–Vigna 2001.05304.
- **Russian Korobov-school search:** found nothing on lagged multipliers $\lambda^o\bmod2^K$.

---

## 0. Answer in five lines

1. **Worst-case LB (poly(K) loss) is OPEN.** No result proves it, it is not known to be false, and the random model says it is true for an exponent $C\gtrsim3$. No known tool gets near it: abc and the Subspace Theorem both stop at a $2^{\varepsilon K}$ loss.
2. **What IS known for every $o$:**
   - an ineffective $2^{\varepsilon K}$ loss, from the $p$-adic Subspace Theorem. **(VP)** This is PROVED modulo the cited theorem, and uniform in $o$ once $K\ge K_0(\varepsilon)$ (§2.2);
   - an effective statement only when **both** coordinates are small. **(VP) corrected:** Bugeaud–Laurent Cor 2 excludes non-exact vectors with $\max(\lvert x\rvert,\lvert y\rvert)<2^{K/(158E^2)}$, $E=\max(10,\ln o+O(1))$ [V-sec]. Yu's bound, with a single $\log o$, is [M];
   - an exponential loss on the single vector $y=1$, $K=o$: Zudilin's $\lVert(3/2)^k\rVert>0.5803^k$ [V].
3. **The averaged form over $o$-intervals of length $\sim K$ is not in the literature.**
   - Every averaged result over multipliers in a cyclic subgroup needs the averaging set to have polynomial size in the modulus: Larcher 1986, Moshchevitin–Ushanov ($\#R\ge p^{7/8}$, $p$ prime) [V], Chang 2011 [V abstract].
   - Over the full orbit of 3 mod $2^K$ (length $2^{K-2}$) the averaged form is trivial, because the orbit is a coset.
4. **Short-orbit exponential sums.** The best bound for $\sum_{o<N}e(\xi3^o/2^K)$ is Vandehey's (arXiv 1606.07911), which explicitly covers $m=2^K$, $b=3$ [V]. It is nontrivial only for $N\ge\exp(K\log2/(\log_2K-3\log_2\log K))=2^{K(1+o(1))/\log_2K}$. Korobov-type and Bourgain-type bounds need $N\ge\exp(cK^{2/3})$ or $N\ge2^{\gamma K}$.
   - **At $N\asymp K$ there is no bound, and no uniform-in-$\xi$ bound can exist.** For $\xi=1$ the terms with $o<K/\log_23$ give $\lvert S\rvert\ge0.63N$.
5. **Nothing in the literature plugs in to prove COLL on $m\le cl$.** The closest pieces are Vandehey Cor 1.2 and the Moshchevitin–Ushanov method. Both need orbit length $2^{\varepsilon K}$ (§5).

---

## 1. Reformulations (standard) [M]

$\Lambda(a,K)=\{(x,y):x\equiv ay\bmod2^K\}$ has covolume $2^K$.

- **Partial quotients.** Write $\rho(a,2^K):=\min_{v\ne0}\lvert x\rvert\lvert y\rvert$ (the Zaremba index, or "figure of merit" in 2D QMC). Then
  $$\frac{2^K}{A+2}<\rho(a,2^K)\le\frac{2^K}{A},\qquad A=\max\text{ partial quotient of }a/2^K .$$
  Source: Niederreiter, *Random Number Generation and Quasi-Monte Carlo Methods* (SIAM CBMS-NSF 63, 1992), Ch. 5 (2D good lattice points) [M; theorem number not checked]. So LB for $a=3^o\bmod2^K$ is the statement "every partial quotient of $(3^o\bmod2^K)/2^K$ is $\le\mathrm{poly}(K)$, except those forced by the exact vector $(3^o,1)$".
- **Arcs.** A vector $(x,y)$ with $\lvert xy\rvert\le2^K/T$ puts $a/2^K$ within $1/(T y^2)$ of a rational $k/y$. The bad set $B_T$ is therefore a union of arcs of total measure about $K/T$.
- **Exact family.** $(3^o,1)\in\Lambda$ always. Any vector independent of it has $\lvert\eta-3^or\rvert\ge2^K$.
  - When $3^o<2^K$ ($o<0.631K$), the exact vector is the unbalanced shortest vector. The second minimum is about $2^K/3^o$.
  - This is ZU_DECAY WH.8's "two families".
- **Pseudorandom-number view.** $\Lambda(3^o,2^K)$ is the lattice of lag-$o$ pairs $(u_n,u_{n+o})$ of the multiplicative congruential generator $u_{n+1}=3u_n\bmod2^K$. LB is a lagged 2D spectral-test or figure-of-merit bound for multiplier 3, uniformly over lags $o\le l$.
  - The MCG/QMC literature computes $\rho$ for chosen multipliers. It proves nothing uniform over lags for a fixed small multiplier [M].

## 2. Worst case (Hypothesis LB)

### 2.1 Random-model heuristic [D]
- A random $a\bmod2^K$ has a vector with $\lvert xy\rvert\le2^K/T$ with probability about $K/T$. This is the count of $(x,y)$ in the hyperbolic region, times $2^{-K}$.
- LB quantifies over about $l\cdot N$ pairs $(j,K)$, so violations are expected for $T\lesssim lNK\approx l^3$.
- **Prediction: LB holds for $C>3$ (up to logs), and fails at small fixed $C$.**
- The restriction $\lvert\eta\rvert\le2^{m+t_0}$ cuts the per-pair probability by a factor of about $(m+t_0)/K$, which changes only logs.
- Not proved. Not refuted.

### 2.2 Ineffective $2^{\varepsilon K}$ bound, via the $p$-adic Subspace Theorem. (VP) PROVED, modulo the Subspace Theorem as cited [M]

**Theorem (D).** For every $\varepsilon>0$ there is an ineffective $K_0(\varepsilon)$ with the following property. For all $K\ge1$, all $o\ge0$, and every $(x,y)\in\Lambda(3^o,K)$ with $y\ne0$ and $x\ne3^oy$,
$$\lvert xy\rvert\ \ge\ 2^{K-K_0(\varepsilon)}\,\max(3^o\lvert y\rvert,\lvert x\rvert)^{-\varepsilon}.$$
In particular, for the vectors that matter ($\lvert x\rvert,\lvert y\rvert\le2^K$) this gives $\lvert xy\rvert\ge2^{K(1-\varepsilon)-K_0}3^{-\varepsilon o}$. The bound is uniform in $o$: there is no exceptional set of $o$.

**Input** [M; the statement was not re-read today]. The $p$-adic Subspace Theorem (Schlickewei, Arch. Math. 29 (1977) 267–270; Schmidt, LNM 1467 (1991), Ch. V; survey: Bilu, Sém. Bourbaki 967 (2006)), in the form for $n=2$:
- let $S\ni\infty$ be a finite set of places;
- for each $v\in S$, let $L_{1v},L_{2v}$ be linearly independent linear forms with rational coefficients;
- then the primitive $X\in\mathbb Z^2$ with $\prod_{v\in S}\prod_i\lvert L_{iv}(X)\rvert_v<H(X)^{-\varepsilon}$ lie in finitely many lines through 0, where $H(X)=\max\lvert X_i\rvert$.

**Proof.**
1. **Reduce to primitive vectors.**
   - Let $g=\gcd(x,y)$ and $v=v_2(g)$. Then $(x',y')=(x,y)/g$ lies in $\Lambda(3^o,K-v)$. It is non-exact, and $\gcd(x',y')=1$.
   - If the claim holds for $(x',y')$ at level $K-v$, then $\lvert xy\rvert=g^2\lvert x'y'\rvert\ge2^{2v}2^{K-v-K_0}H^{-\varepsilon}\ge2^{K-K_0}H^{-\varepsilon}$, since $H$ only shrinks.
   - So assume $\gcd(x,y)=1$. Then $x\equiv3^oy\pmod 2$ forces $x$ and $y$ both odd.
2. **Make the point primitive.**
   - Write $3^oy-x=k2^K$ with $k\ne0$.
   - Since $\gcd(x,y)=1$, $\gcd(3^oy,x)=3^e$ with $e=v_3(x)\le o$.
   - Set $X=(A,B)=(3^{o-e}y,\ x/3^e)$. This is primitive, $H(X)\le\max(3^o\lvert y\rvert,\lvert x\rvert)$, and $A-B=k2^K/3^e$.
3. **Forms**, for $S=\{\infty,2,3\}$:
   - at $\infty$: $X_1$ and $X_2$, giving $\lvert A\rvert\lvert B\rvert=\lvert xy\rvert\,3^{o-2e}$;
   - at 2: $X_1-X_2$ and $X_2$, giving $\lvert k2^K\rvert_2\cdot\lvert B\rvert_2\le2^{-K}$ (as $B$ is odd);
   - at 3: $X_1$ and $X_2$, giving $\lvert A\rvert_3\lvert B\rvert_3\le3^{-(o-e)}$.
   - The product is $\le\lvert xy\rvert\,3^{-e}2^{-K}\le\lvert xy\rvert\,2^{-K}$.
4. **Apply the theorem.**
   - If $\lvert xy\rvert<2^KH(X)^{-\varepsilon}$, then $X$ lies on one of finitely many lines $\ell_1,\dots,\ell_t$, which depend only on $\varepsilon$.
   - Each line through 0 contains only $\pm$ one primitive point $P_i$.
   - The point $X=P_i$ fixes $A-B=:D_i$. This is a nonzero integer, since $A=B$ would mean $x=3^oy$.
   - Then $2^K\mid3^e(A-B)$ gives $2^K\le\lvert D_i\rvert$.
   - So $K\le K_1(\varepsilon):=\max_i\log_2\lvert D_i\rvert$, uniformly in $o$ and $e$.
5. **Conclude.**
   - For $K>K_1$ the claim holds with $K_0=0$.
   - For $K\le K_1$ it holds trivially with $K_0=K_1$, because $\lvert xy\rvert\ge1$.
   - So $K_0=K_1$. ∎

**Status:** PROVED, given the Subspace Theorem in the stated form. The constant $K_0(\varepsilon)$ is ineffective. The only external input is that theorem, which I did not re-read today.

- **abc gives the same, and no more** [D]. Applied to $x+k2^K=3^oy$ it yields $\lvert xy\rvert\ge2^K(3^o\lvert y\rvert)^{-\varepsilon}$.
- **So LB at poly(K) loss lies beyond abc.** It is a uniform "Littlewood-type" multiplicative 2-adic statement for the family $3^o$.
- Corvaja–Zannier, Acta Math. 193 (2004) 175–191, arXiv math/0403522, Thm 1 [V via abstract or secondary]: if $\lVert\alpha^n\rVert<\ell^n$ for infinitely many $n$, then some power of $\alpha$ is Pisot. For $\alpha=3/2$ this is the $y=1$, $K=o$ slice of §2.2, and it is likewise ineffective.

### 2.3 Effective results (all with a loss of at least $\log$ in the exponent)
- **$y=1$, $K=o$ (Mahler's $(3/2)^k$).** Zudilin, "A new lower bound for $\lVert(3/2)^k\rVert$", JTNB 19 (2007) 311–323, doi 10.5802/jtnb.588 [V abstract]:
  - $\lVert(3/2)^k\rVert>0.5803^k$ for $k\ge K_0$ (effective);
  - in lattice terms, $\lvert3^o\bmod2^o\rvert_{\rm centred}\ge2^o\cdot0.5803^o=2^{o(1-0.785)}$, which is an exponential loss;
  - earlier constants 0.5770 and 0.5769 (Dubickas, Habsieger) [M]; survey: Bugeaud, *Distribution Modulo One and Diophantine Approximation*, CUP Tracts 193 (2012), Ch. 3 [M].
- **2-adic linear forms in two logarithms: Bugeaud–Laurent.** (VP) [V-sec]
  - **Source.** Bugeaud–Laurent, "Minoration effective de la distance p-adique entre puissances de nombres algébriques", J. Number Theory 61 (1996) 311–342, **Corollary 2**. Read as quoted in arXiv 2606.18500, Thm 2.3.
  - **Statement.** Let $\eta_1,\eta_2$ be multiplicatively independent, with $\nu_p(\eta_i)=0$, and let $b_1,b_2$ be positive integers. Put $D=[\mathbb Q(\eta_1,\eta_2):\mathbb Q]$, $h'(\eta_i)\ge\max(h(\eta_i),\log p/D)$, and $g$ = the least integer with $\nu_p(\eta_i^g-1)>0$ for both $i$. Put
    $$E'=b_1/h'(\eta_2)+b_2/h'(\eta_1),\qquad E=\max(\log E'+\log\log p+0.4,\ 10,\ 10\log p).$$
    Then
    $$\nu_p(\eta_1^{b_1}\eta_2^{b_2}-1)\le\frac{24\,p\,g}{(p-1)(\log p)^4}\,E^2D^4\,h'(\eta_1)h'(\eta_2).$$
  - **Application [D].** Take $p=2$, $\eta_1=3$, $b_1=o$, $\eta_2=y/x$ (both odd, primitive), $b_2=1$, so $D=1$ and $g=1$.
    - Independence fails only if $y/x=\pm3^j$. That gives the vectors $(\pm3^j,1)$, which are in $\Lambda$ only for $j=o$ with the plus sign, the exact family, because $-1\notin\langle3\rangle\bmod8$.
    - With $48/(\ln2)^4=207.9$ and $h'(3)=\ln3$:
      $$K\le\nu_2(3^oy-x)\le228.4\,E^2\,\ln\max(\lvert x\rvert,\lvert y\rvert),\qquad E=\max\big(10,\ \ln(o/h'(y/x)+1/\ln3)+0.033\big).$$
  - **Exclusion (corrected).**
    - No non-exact vector has $\max(\lvert x\rvert,\lvert y\rvert)<2^{K/(158.3\,E^2)}$. That is at best $2^{K/15830}$, and $2^{K/(158\ln^2o)}$ once $\ln o>10$.
    - This needs **both** coordinates small. The earlier wording "a small coordinate" was wrong.
    - It matches ZU_DECAY WH.8, with $(\log o)^2$ for two logs.
  - **Yu**, "p-adic logarithmic forms and group varieties III", Forum Math. 19 (2007) 187–280, doi 10.1515/FORUM.2007.009 [bibliographic V; statement M]. It gives a single $\log B$ but larger constants. Not read.
- **Archimedean Baker on the near-coincidence piece $3^o\approx2^K$.** (VP)
  - **Source.** Rhin, "Approximants de Padé et mesures effectives d'irrationalité", in *Séminaire de Théorie des Nombres, Paris 1985–86*, Progr. Math. 71, Birkhäuser (1987) 155–164 [V-sec].
  - **Statement**, as quoted in Rozier–Terracol, arXiv 2502.00948, **Prop 6.3**: for rational integers $u_0,u_1,u_2$ with $H=\max(\lvert u_1\rvert,\lvert u_2\rvert)\ge2$,
    $$\lvert u_0+u_1\log2+u_2\log3\rvert\ge H^{-13.3}.$$
  - **Not obtained:** Rhin's own theorem number (the primary text was not reachable). Also, the exponent 7.616 sometimes quoted is the linear-independence measure $\nu(1,\log2,\log3)\le7.616$ (Marcovecchio's survey, secondary); it is not this bound.
  - **Implied bound [D].**
    - Take $u_0=0$, $\Lambda=o\log3-K\log2$, $H=\max(o,K)$.
    - For $\lvert\Lambda\rvert\le1$: $\lvert3^o-2^K\rvert=2^K\lvert e^\Lambda-1\rvert\ge(1-e^{-1})2^K\lvert\Lambda\rvert\ge0.63\cdot2^KH^{-13.3}$.
    - So the vector $(\eta,r)=(3^o-2^K,1)$ has $T^2=2^K/\lvert\eta\rvert\le1.6\,H^{13.3}$, i.e. **$T\le1.26\,H^{6.65}$**. This confirms $T\le K^{6.7}$ (with $H=\max(o,K)$).
    - The same holds for $(3^o-j2^K,1)$ with $j$ a power of 2, absorbed into $K$.
  - **(VP) correction.** Rhin's $u_0\in\mathbb Z$ does **not** cover $(3^or-k2^K)$ with general bounded $r,k$: that needs $\log(r/k)$, a third logarithm. That extension is by general Baker–Matveev, with loss $\exp(C\log o\cdot h(r/k))$ [M]. Poly(K) is retained only for $h(r/k)=O(1)$.
- **Binary digits of $3^n$.** A $y=1$ violation at level $K$ is a run of about $\log_2T$ equal binary digits of $3^o$ just below bit $K$.
  - (VP) Stewart, J. reine angew. Math. 319 (1980) 63–72 [V-sec, as quoted in Bugeaud arXiv 2608.23017]: for large $m$, $3^m$ has **more than $\log m/(2\log\log m)$** nonzero binary digits. It is Baker-based, and far from controlling runs at the $\log K$ scale.
  - **(VP) New:** Bugeaud, "On the binary representation of powers of 3", arXiv 2608.23017 (Aug 2026) [V]:
    - **Thm 1.1:** for large $m$, the binary word of $3^m$ is not Sturmian. This uses the $p$-adic Subspace Theorem and is ineffective.
    - **Thm 1.6** (effective, via Matveev): a bounded number of repetitions $W^t$.
    - Nothing on runs of identical digits or on partial quotients of $3^m/2^K$. It confirms that Subspace-strength, ineffective tools are the state of the art for the digits of $3^m$.
  - Runs of length $\varepsilon o$ are excluded only ineffectively (§2.2).

### 2.4 Verdict on the worst-case form
- **Open.** It is consistent with the random model for $C\gtrsim3$, and stronger than what abc or Subspace give.
- Pieces that are known:
  - vectors with **both** coordinates below $2^{K/(158E^2)}$ (Bugeaud–Laurent; §2.3);
  - the near-coincidence family $3^o\approx2^K$ (Rhin, $T\le1.26\max(o,K)^{6.65}$). With a bounded-height rational factor it is Baker–Matveev [M];
  - everything at a $2^{\varepsilon K}$ loss, uniformly in $o$ (Subspace, ineffective; §2.2, PROVED modulo the theorem).
- **Untested routes:**
  - a 2-adic Padé / hypergeometric method à la Beukers–Zudilin for $3^o\bmod2^K$ with general $y$. It is effective, but historically gives only exponential losses;
  - a Subspace-with-moving-targets / quantitative Subspace (Evertse–Schlickewei) count of the exceptional $(o,K)$. It would give a count, not a poly bound.

## 3. Averaged form over $o\in I$, $\lvert I\rvert\sim K$

### 3.1 Literature on multipliers in a subgroup
- **Larcher**, "On the distribution of sequences connected with good lattice points", Monatsh. Math. 101 (1986) 135–150, doi 10.1007/BF01298926 [M]. Averages over multipliers in subgroups, $p$ prime.
- **Moshchevitin–Ushanov**, "On Larcher's theorem concerning good lattice points and multiplicative subgroups modulo p", arXiv 0906.4209 [V]:
  - **Thm 1:** for $p$ prime, $R=vU$ a coset of a subgroup with $\#R\ge10^5p^{7/8}\log^{3/2}p$, at least half of $a\in R$ have every partial quotient of $a/p$ below $16\log p$.
  - **Thm 2:** for $\#R\ge10^8p^{7/8}\log^{5/2}p$, some $a\in R$ has $\sum b_i\le500\log p\log\log p$.
  - **Method:** cover $\{xy\le p/t\}$ by rectangles, then apply Burgess character-sum bounds to count $ax\equiv y$.
  - **(VP) Hypotheses, exactly [V]:**
    - "Let $p$ be prime, $U$ be a multiplicative subgroup in $\mathbb Z_p^*$", $R=v\cdot U$ with $v\ne0$; $U$ is arbitrary.
    - The Burgess lemma used is stated "for a non-principal character to prime modulus", applied with $r=2$.
    - The paper treats **prime moduli only**. It has no remark on $p^n$ or $2^n$, and no version allows a prime-power modulus.
  - **Versions and journal.** v1 had a $p^{15/16}$ threshold; v2 has $p^{7/8}$ (per the arXiv listing). The journal is cited as Unif. Distrib. Theory 5 (2010) no. 1, 45–52 [secondary, unverified].
  - **Porting to $2^K$ [D].** Short character sums mod $p^n$ with $p$ fixed have Postnikov/Gallagher-type bounds [M], so a Burgess substitute for modulus $2^K$ should exist. But the subgroup-size requirement $\#R\ge q^{7/8}$ is unchanged in kind, and our averaging set has size $\sim K$.
- **(VP) Shkredov**, "On some results of Korobov and Larcher and Zaremba's conjecture", arXiv 2603.14116 (Mar/Jun 2026) [V abstract]:
  - Zaremba for prime denominators;
  - $O(\sqrt{\log q})$ partial quotients for most $q$ under mild conditions;
  - counts of $a$ improving Korobov and Larcher.
  - The abstract mentions no subgroup or coset version.
- **(VP) Moshchevitin–Murphy–Shkredov**, "On Korobov bound concerning Zaremba's conjecture", arXiv 2212.14646 [V abstract]: for every large prime $p$, some $a$ has all partial quotients $O(\log p/\log\log p)$; also composite denominators. Existence only.
- **Chang**, "Partial quotients and equidistribution", C. R. Math. Acad. Sci. Paris 349 (2011) 713–718, doi 10.1016/j.crma.2011.06.007 [V abstract]: average bounds on the partial quotients of $b/p$ for $b$ in a multiplicative subgroup of $(\mathbb Z/p)^*$; improves Larcher. The subgroup size hypothesis was not read; [M] says $\lvert H\rvert>p^{\delta}$.
- **For modulus $2^K$ and the orbit of 3:**
  - Over the **full** orbit ($o<2^{K-2}$), $3^o$ runs over the coset $\{a\equiv1,3\bmod8\}$, so the average is the unrestricted average (Korobov/Niederreiter-type counting). Trivial [D].
  - Over an interval of length $\sim K$ there is **no result**. Every method above needs the averaging set to have size $\ge q^{\delta}$, to beat the $\sqrt q$-type error in completing sums.
- **Zaremba-type existence results** produce *some* good $a$, not the specific $a=3^o$. So they do not apply. For the record:
  - Niederreiter, "Dyadic fractions with small partial quotients", Monatsh. Math. 101 (1986) 309–316, doi 10.1007/BF01559394 [V bibliographic; content M]: Zaremba holds for $q=2^\alpha,3^\alpha$ with bound 4 (secondary sources say $c=3$ for $2^\alpha$), and for $5^\alpha$ with bound 5.
  - Bourgain–Kontorovich, Ann. Math. 180 (2014) 137–196 [M]; Huang (A=5) [M].
  - Moshchevitin–Shkredov, Pacific J. Math. 309 (2020) 195–211, arXiv 1911.07487 [V abstract].
  - Moshchevitin–Murphy–Shkredov, "Popular products and continued fractions", Israel J. Math. 238 (2020) 807–835, arXiv 1808.05845 [V bibliographic]: bound $O(\log q/\log\log q)$ for a moduli set containing all primes, and a result for $q=p^n$, $n$ large.
  - Shulga, arXiv 2310.09801 [V title/secondary].
  - Zhang, "Expansion in SL₂(Z/qZ) and Zaremba's conjecture", arXiv 2605.02518 (May 2026) [V abstract]: claims full Zaremba. Unrefereed. Also existence-only.

### 3.2 Why Fourier / large sieve cannot reach $\lvert I\rvert\sim K$ [D]
- Write $N_B=\#\{o\in I:3^o\in B_T\}$ and expand $1_{B_T}$ in Fourier.
  - The large-sieve/Parseval error is $\sqrt{\lvert B_T\rvert\,\lvert I\rvert}\gg\lvert I\rvert$. Useless.
  - A pointwise route needs $\max_{\xi}\lvert S_I(\xi)\rvert\le\lvert I\rvert\,2^{-K/2}$, i.e. square-root cancellation in a sum of about $K$ terms. That is impossible.
  - Splitting by the small coordinate $y\le Y$ gives $N_B\le\lvert I\rvert K/T+Y\max_{\xi\ne0}\lvert S_I(\xi)\rvert$. This needs a saving of $2^{-K/2}$ for balanced vectors.
- Even with $\lvert I\rvert=2^{\varepsilon K}$, Korobov/Vandehey savings ($m^{-\delta}$, small $\delta$) handle only vectors with $\min(\lvert x\rvert,\lvert y\rvert)\le2^{\delta K}$.
- **So the averaged form is open at every orbit length below $2^{K(1-o(1))}$ for balanced vectors.** At length $\sim K$ it is open outright.

### 3.3 Structural facts usable in a counting proof [D]
- **Propagation.** If $(x,y)\in\Lambda(3^o,K)$, then $(3^dx,y)\in\Lambda(3^{o+d},K)$ and $(x,3^dy)\in\Lambda(3^{o-d},K)$.
  - A vector with $T$ at $o$ forces about $2\log_3(T/T')$ neighbours at level $T'$.
  - So bad $o$ come in ×3-chains, and the right count is chains, not individual $o$.
- **Lifting.** If $o_1<o_2$ in the same interval are both bad, with vectors $v_1,v_2$ and $3^{o_2-o_1}\lvert x_1y_2\rvert+\lvert x_2y_1\rvert<2^K$, then $3^{o_2-o_1}x_1y_2=x_2y_1$ holds in $\mathbb Z$. That is the same chain.
  - So distinct chains are separated by about $\log_3$ of the vectors' imbalance.
  - This is the Bourgain–Konyagin–Shparlinski "lift to $\mathbb Z$" trick. Source: BKS, "Product sets of rationals, multiplicative translates of subgroups in residue rings, and fixed points of the discrete logarithm", IMRN 2008 rnn090 [V bibliographic; content M]. It works when heights are $\le q^{1/(2k)}$, not at balanced height $q^{1/2}/\sqrt T$.
- **Exact-family threshold.** For $o<K/\log_23$ the lattice is dominated by $(3^o,1)$. In CFA §8.4.5 ($K=2m$), the relevant $o_p$ are in the bulk, and the nontrivial regime is $o_p>1.26m$.

## 4. Exponential sums over short orbits of 3 mod $2^K$

$S_N(\xi)=\sum_{o<N}e(\xi3^o/2^K)$, $\xi$ odd.

| result | modulus | range of $N$ for a nontrivial bound | saving | tag |
|---|---|---|---|---|
| Korobov, complete-sum/Pólya–Vinogradov type (Vandehey Lemmas 2.2–2.3) | general $m$ | $N\gtrsim\sqrt m=2^{K/2}$ | $\sqrt m\log m$ error | [V via Vandehey] |
| Korobov, prime powers (Vandehey Thm 2.4) | $p^\alpha$, $p$ **odd** | $N\ge\exp((\log m)^{2/3})$ roughly | $3N\exp(-\gamma(\log N)^3/(\log p^\alpha)^2)$, $\gamma=1/(2\cdot10^6)$ | [V via Vandehey; original Korobov, Mat. Sb. 1972/74, M] |
| Bourgain, sum-product (Vandehey Thm 2.5, Cor 2.6 = Bourgain Thm 8.28, Cor 8.31 in the cited survey) | general $m$ with order conditions | $N>m^{\gamma}$, any fixed $\gamma>0$ | $N^{1-\varepsilon(\gamma)}$, $\tau_0\approx1/\exp\exp(1/\gamma_0^2)$ | [V via Vandehey] |
| **Vandehey**, "Differencing methods for Korobov-type exponential sums", arXiv 1606.07911, **Thm 1.1, Cor 1.2, Cor 1.3, Thm 1.4** | $m\in\mathbb N_P$, $P$ a finite set of primes; **covers $m=2^K$, $b=3$** ($P=\{2\}$) | Thm 1.4: $N\ge\exp\big(\log m/(\log_2\log m-3\log_2\log\log m)\big)$ | $\lvert S\rvert/N\le\exp(-c(\log\log m)^{3/2})$ | [V] |
| Vandehey Cor 1.2 | $m=2^K$ | $N\ge m^{\varepsilon}$ | $\lvert S\rvert\le C(\varepsilon)m^{-\delta(\varepsilon)}N\log m$ | [V] |

**(VP) Exact statements of Vandehey's results** [V, ar5iv text of arXiv 1606.07911; the statements are long, so they are paraphrased with exact formulas]:
- **Setting.**
  - $S=\sum_{n=1}^{N}e(ab^n/m)$, with $e(z)=e^{2\pi iz}$, $b\ge2$, and the sum over $n=1..N$.
  - $P$ is a finite set of primes, and $\mathbb N_P$ is the set of integers $\ge1$ with all prime factors in $P$.
  - Hypotheses in all four results: $m\in\mathbb N_P$, $\gcd(a,m)=1$, $\gcd(m,b)=1$.
  - For us: $P=\{2\}$, $m=2^K$, $b=3$, frequency $a=\xi$ odd.
  - A sum over $o\in[o_0,o_0+N)$ is the same sum with $a$ replaced by $a3^{o_0-1}$, which is still odd.
- **Thm 1.1.** For every integer $k\ge0$ and every $N\ge1$,
  $$\lvert S\rvert\le K_1K_2^k\,m^{\frac1{2^{k+2}-2}}N^{1-\frac{k+3+c_k}{2^{k+2}}}(1+\log m)^{2^{-k}}+K_3\,m^{-\frac1{2^{k+2}-2}}N^{1+\frac{k-1+c_k}{2^{k+2}}}(1+\log m)^{2^{-k}}.$$
  - $c_k=c+O((k+7)/2^{k-1})$, where $c$ is a fixed absolute constant. The paper gives $c\approx-1.1709$ without proof, and says the implicit constant is 11.
  - $K_2=2^{\lvert P\rvert}$. $K_1$ and $K_3$ are explicit in $P$ and $b$; for $b=3$, $P=\{2\}$, my evaluation of the paper's formulas gives about $1.7\times10^7$ and $1.1\times10^3$.
- **Cor 1.2.** For every $\varepsilon>0$ there are $\delta=\delta(\varepsilon)>0$ and $C=C(\varepsilon,b,P)$ with $\lvert S\rvert\le C\,m^{-\delta}N(1+\log m)$ for all $N\ge m^{\varepsilon}$.
- **Cor 1.3.** For $k\ge1$ and $m^{1/(k+c+2)}\le N\le m^{1/(k+c+1)}$: $\lvert S\rvert\le C_1C_2^kN^{1-1/2^{k+3}}(1+\log m)^{2^{-k}}$. It is nontrivial for $k\le\log_2\log m-(2+\varepsilon)\log_2\log\log m$.
- **Thm 1.4.** For $m\in\mathbb N_P$ sufficiently large, all $a$ coprime to $m$, and $N\ge\exp\big(\log m/(\log_2\log m-3\log_2\log\log m)\big)$: $\lvert S\rvert/N\le\exp(-c'(\log\log m)^{3/2})$, with $c'=c'(P)>0$. The paper prints "=", but the proof gives "≤".
- **Uniformity in the frequency** [V]. All four bounds hold for **every** $a$ with $\gcd(a,m)=1$, i.e. every odd $\xi$ for $m=2^K$, with constants depending only on $P$, $b$ (and $k$ or $\varepsilon$). So Cor 1.2's saving is uniform over odd frequencies. (Bourgain's Thm 2.5, as quoted there, is a max over $a$.) Even $\xi$ reduce to a smaller modulus.
- **ε-dependence of δ in Cor 1.2 [D, from Thm 1.1].**
  - With $N=m^{\varepsilon}$, the first term's exponent relative to $N$ is about $(1-\varepsilon(k+3+c))/2^{k+2}$. Making it negative forces $k\approx1/\varepsilon-3-c$.
  - The second term is then fine, and the saving is $\delta(\varepsilon)\asymp\varepsilon\,2^{-1/\varepsilon-O(1)}$.
  - So δ is **exponentially small in 1/ε**. At $N=2^{\varepsilon K}$ the saving is $2^{-\delta K}$ with that δ.
| Bourgain–Chang, GAFA 16 (2006) 327–366; Bourgain, J. Anal. Math. 2007/2008 (sum-product in $\mathbb Z_q$) | $Q$ with few prime factors | subgroups of size $Q^{\delta}$ | $Q^{-\varepsilon}$ | [M] |
| Kerr, arXiv 1302.4170 | $p$ prime, $g$ not necessarily primitive | Korobov range, fourth moment in $\lambda$ | via Shkredov's subgroup energy | [V abstract] |

- **Best bound for $N\approx cK$: none.** Moreover no bound uniform in $\xi$ can exist [D]:
  - $\xi=1$: for $o<K/\log_23$ the phases $3^o/2^K<1$ increase geometrically, so $\lvert S_N(1)\rvert\ge(0.63-o(1))\cdot N$ for $N\le K$;
  - $\xi=2^{K-s}u$ reduces to modulus $2^s$.
- Any short-orbit statement must therefore be restricted in $\xi$, or averaged.
- The smallest $N$ with a proved bound for $m=2^K$ is $2^{K(1+o(1))/\log_2K}$ (Vandehey Thm 1.4). That is super-polynomially larger than $K$.

## 5. Collatz-side literature

- **Tao**, "Almost all orbits of the Collatz map attain almost bounded values", arXiv 1909.03562 (v7, 16 Jul 2026, read from a local text extract). The journal reference Forum Math. Pi 10 (2022) e12 is [M]; it is not in the arXiv text.
  - **(VP) Prop 1.17 (Decay of characteristic function)** [V]: "Let $n\ge1$, and let $\xi\in\mathbb Z/3^n\mathbb Z$ be not divisible by 3. Then
    $$\mathbb E\,e^{-2\pi i\xi\,\mathrm{Syrac}(\mathbb Z/3^n\mathbb Z)/3^n}\ll_A n^{-A}\qquad(1.28)$$
    for any fixed $A>0$."
  - **Correction:** this is **superpolynomial** decay, uniform in ξ. It is not a fixed-exponent polynomial bound.
  - Tao remarks that it might improve to $O(e^{-cn})$ but does not pursue it.
  - It is equivalent to Prop 1.14 (fine-scale mixing, $\mathrm{Osc}_{m,n}\ll_A m^{-A}$).
  - It is proved in §7 via Prop 7.3, where the renewal process meets many white points (the triangles argument), and then Prop 7.8.
  - This is the 3-adic side. ZU_DECAY ports it to the 2-adic side.
- **Siegel**, "(p,q)-adic Analysis and the Collatz Conjecture", arXiv 2412.02902 (PhD thesis, 467 pp.) [V abstract].
  - Builds $\chi_H:\mathbb Z_p\to\mathbb Z_q$.
  - Periodic points correspond to the values of $\chi_H$ at suitable $p$-adic integers.
  - A $(p,q)$-adic Wiener Tauberian theorem reduces periodicity to the density of translates of $\hat\chi_H$.
  - **No statement about $3^o\bmod2^K$, lattices, or short-orbit sums appears in the abstract.** The body was not read. Not a source for LB/COLL as far as checked.
- **Lagarias** [M]:
  - Bernstein–Lagarias, "The 3x+1 conjugacy map", Canad. J. Math. 48 (1996) 1154–1169. The 2-adic conjugacy $\Phi$ is solenoidal; nothing on lattice balance.
  - Lagarias, "Ternary expansions of powers of 2", J. London Math. Soc. (2) 79 (2009) 562–588. This is the dual 3-adic digit problem: 3-adic digits of $2^n$, with conjectures and $p$-adic dimension results. It is the closest literature to "digits of $3^o\bmod2^K$". It proves nothing at the $\log$ scale.
  - Lagarias, ed., *The Ultimate Challenge: The 3x+1 Problem*, AMS 2010. Surveys; none treat LB.
- **Additive energy / Bernoulli-convolution analogues in $\mathbb Z_2$ for $\{\sum_j2^{a_j}3^{-j}\bmod2^K\}$.**
  - No paper found that bounds collision probabilities of the 2-adic Syracuse sums at the top digits.
  - The nearest are Tao's 3-adic decay (above) and Kontorovich–Lagarias stochastic models [M], which are heuristic.
  - The energy of $\{3^o\bmod2^K:o<N\}$ reduces, for small multiples of $2^K$, to $S$-unit equations with uniform solution counts (Evertse–Schlickewei–Schmidt, Ann. Math. 155 (2002)) [M]. With an unbounded multiple of $2^K$ it is not an $S$-unit equation. Untested.

## 6. What could be plugged into COLL on $m\le c\,l$

**Need (CFA §8.4.5 route).** Count the $o$ in the bulk of the prefix distribution for which $\{(q,x):x\equiv3^oq\bmod2^{2m}\}$ has a vector with $\lvert qx\rvert\le2^{2m}/T$. The count must be at most $\mathrm{poly}(l)/T$ of the mass, with $o$ ranging over a window of width $O(\sqrt l)$ to $O(l)$ around its mean.

| candidate | gives | gap to COLL |
|---|---|---|
| Subspace (§2.2, PROVED mod theorem) | $T\le2^{\varepsilon K+K_0(\varepsilon)}3^{\varepsilon o}$ for every $o$ (ineffective) | needs $T=\mathrm{poly}$; exponential loss in $m$ kills a linear range |
| Bugeaud–Laurent / Yu (§2.3) | no non-exact vector with $\max(\lvert x\rvert,\lvert y\rvert)<2^{2m/(158E^2)}$, i.e. only the extremely short vectors ($T\ge2^{m(1-O(1/\log^2l))}$) are excluded | every vector with one large coordinate, and every balanced vector, is untouched |
| Rhin (§2.3) | $(3^o-2^{K},1)$: $T\le1.26\max(o,K)^{6.65}$ | one family; a bounded-height rational factor needs Baker–Matveev |
| Vandehey Cor 1.2 / Korobov | equidistribution for orbit length $\ge2^{\varepsilon\cdot2m}$, saving $2^{-2m\delta}$ | orbit length here is $\sim l$, not $2^{\varepsilon m}$; balanced vectors need saving $2^{-m}$ |
| Moshchevitin–Ushanov / Chang / Larcher | averaged small partial quotients over a large subgroup coset | prime modulus, and the set must have size $\ge q^{7/8}$ or $q^{\delta}$ |
| Zaremba existence results | some good $a$ exists | not the specific $3^o$ |

**Verdict.** No literature result plugs in. The input COLL needs is a new statement: "short orbits of 3 rarely hit unbalanced lattices mod $2^K$".
- **Best available partial input [D]:** combine
  1. Bugeaud–Laurent, which removes only the extremely short vectors, those with $\max(\lvert x\rvert,\lvert y\rvert)<2^{K/(158E^2)}$ (VP corrected);
  2. §2.2, which gives $T\le2^{\varepsilon K+O_\varepsilon(1)}$ for all $o$;
  3. the ×3-chain propagation and lifting of §3.3, which reduce the count to chains;
  4. the random-model prediction of §2.1.
- **What is left:** every non-exact vector with $\max(\lvert x\rvert,\lvert y\rvert)\ge2^{K/(158E^2)}$ and $\mathrm{poly}(K)<T\le2^{\varepsilon K}$. This includes both vectors with one small coordinate and balanced vectors. No known tool reaches them.
- **Untested routes.**
  - (a) A Moshchevitin–Ushanov-style rectangle count with Burgess replaced by Korobov sums mod $2^K$. It needs orbit length $2^{\varepsilon K}$, so it would work only if the CFA averaging could be widened from $o$ to a $2^{\varepsilon m}$-size family. Example: also average over the suffix multiplier $3^{o_s}$ and the shift $c(s)$, which 8.4.5 notes re-mix $Y$.
  - (b) A quantitative Subspace count (Evertse–Schlickewei) of the exceptional $(o,K)$. It gives a count of exceptional lines, not poly-$T$.
  - (c) Reformulate COLL so that the suffix re-mixing supplies the averaging set. This is the most promising: it turns a length-$K$ orbit into a $2^{\Theta(m)}$-size family, where §4's sums become nontrivial.

**Next decisive build.**
- **What it is:** write out (c) on paper. Show that the intra-block collision count in CFA §8.4.5, averaged over suffix bits as well as prefixes, is governed by $\Lambda(3^{o}u,2^{2m})$ with $u$ ranging over a set of size $2^{\Theta(m)}$ in $(\mathbb Z/2^{2m})^*$.
- **The input it then needs:** a Vandehey Cor 1.2-type equidistribution, or a Moshchevitin–Ushanov count adapted to $2^K$ with Korobov sums in place of Burgess.
- **The decision it forces:** whether COLL is reachable with existing exponential-sum technology (if the averaging set has size $2^{\Theta(m)}$), or genuinely needs a new short-orbit Diophantine theorem (if the averaging set stays $O(l)$).

## 7. Red team of this note
1. **§2.2 (VP).**
   - The gcd bookkeeping is redone: primitive reduction, the 3-part $e=v_3(x)$, and $A-B\ne0$ fixed per line. No restriction on $\lvert y\rvert$ is needed; $H$ appears explicitly.
   - Status: PROVED given the Subspace Theorem in the quoted form. The one residual risk is that statement's normalisation, which I did not re-read today ([M]: Schmidt LNM 1467, Ch. V).
   - The result is ineffective.
2. **(VP) Tag status after the pass.**
   - **[V]:** Vandehey Thms 1.1/1.4 and Cors 1.2/1.3; Moshchevitin–Ushanov Thms 1–2 and their prime-only hypothesis; Tao Prop 1.17 (v7); Zudilin; Bugeaud 2608.23017.
   - **[V-sec]** (statement read in a quoting paper): Rhin's 13.3 (Rozier–Terracol, arXiv 2502.00948, Prop 6.3); Bugeaud–Laurent Cor 2 (arXiv 2606.18500, Thm 2.3); Stewart's $\log m/(2\log\log m)$ (Bugeaud 2608.23017).
   - **Still [M]:** Rhin's own theorem number; Yu 2007's exact statement; the Subspace Theorem's normalisation; the Niederreiter-book theorem number; Tao's journal reference; the contents of Larcher, Chang (beyond the abstract) and BKS.
3. **(VP) Russian / Korobov-school search done**, with no hit on lagged multipliers $\lambda^o\bmod2^K$. Searched:
   - "оптимальные коэффициенты модуль 2^n степени множителя";
   - "lagged spectral test multiplicative congruential powers of the multiplier modulus 2^k";
   - "partial quotients 3^n/2^m".

   Found:
   - Dobrovolsky-school surveys on optimal coefficients for composite moduli (Chebyshevskii Sbornik; existence and computation, nothing on $\lambda^o$);
   - Steele–Vigna, arXiv 2001.05304 (Softw. Pract. Exp. 2021): MCGs mod $2^k$ with a computational lagged spectral test up to lag 8 for screening multipliers. No theorems on lags, and nothing for a fixed small multiplier like 3;
   - Bugeaud 2608.23017 (§2.3);
   - Shkredov 2603.14116 and MMS 2212.14646 (§3.1).

   The absence is not proof that nothing exists. MathNet.ru full-text search in Russian was not done; its PDFs did not render.

## Sources fetched today
- Vandehey, arXiv 1606.07911 (ar5iv HTML; theorems read): https://ar5iv.labs.arxiv.org/html/1606.07911
- Moshchevitin–Ushanov, arXiv 0906.4209 (Thms 1–2 read): https://ar5iv.labs.arxiv.org/html/0906.4209
- Siegel, arXiv 2412.02902 (abstract): https://arxiv.org/abs/2412.02902
- Kerr, arXiv 1302.4170 (abstract): https://arxiv.org/abs/1302.4170
- Zudilin, JTNB 19 (2007): https://www.numdam.org/item/JTNB_2007__19_1_311_0
- Corvaja–Zannier, arXiv math/0403522: https://arxiv.org/abs/math/0403522
- Chang, CRAS 349 (2011) (abstract): https://comptes-rendus.academie-sciences.fr/mathematique/item/10.1016/j.crma.2011.06.007/
- Niederreiter 1986 (bibliographic): https://eudml.org/doc/178282
- Moshchevitin–Shkredov, arXiv 1911.07487: https://arxiv.org/pdf/1911.07487
- Moshchevitin–Murphy–Shkredov: https://link.springer.com/article/10.1007/s11856-020-2039-3
- Zhang, arXiv 2605.02518 (abstract): https://arxiv.org/abs/2605.02518
- BKS IMRN 2008 (bibliographic): https://researchers.mq.edu.au/en/publications/product-sets-of-rationals-multiplicative-translates-of-subgroups-/
- (VP) Rozier–Terracol, arXiv 2502.00948, Prop 6.3 (Rhin's bound): https://arxiv.org/html/2502.00948
- (VP) arXiv 2606.18500, Thm 2.3 (Bugeaud–Laurent Cor 2): https://arxiv.org/html/2606.18500
- (VP) Bugeaud, arXiv 2608.23017: https://arxiv.org/html/2608.23017
- (VP) Shkredov, arXiv 2603.14116: https://arxiv.org/abs/2603.14116
- (VP) Moshchevitin–Murphy–Shkredov, arXiv 2212.14646: https://arxiv.org/abs/2212.14646
- (VP) Steele–Vigna, arXiv 2001.05304: https://arxiv.org/abs/2001.05304
- (VP) Tao v7: local text extract of arXiv 1909.03562v7 (lines 984–997)
