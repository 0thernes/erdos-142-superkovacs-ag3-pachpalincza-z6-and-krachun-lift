# Statement Fidelity Audit (`STATEMENT_FIDELITY.md`)

- **Author:** Alexander Stephen Donahue (`ORCID: 0009-0006-8168-9648`, Independent Researcher, Spokane, Washington, USA)
- **Toolchain:** `leanprover/lean4:v4.36.0` (Zero Mathlib, `autoImplicit = false`, `warningAsError = true`)

## 1. Anti-Loophole & Definition Audit

Every core predicate is stated directly in elementary finite arithmetic with zero division-by-zero junk values, zero empty-set degeneracies, and explicit non-vacuity and negative-refutation lemmas in `CrownSweep/NonVacuityAndControls.lean`:

| Predicate | File | Mathematical Meaning | Negative Refutation Proved |
| :--- | :--- | :--- | :--- |
| `IsPrime p` | `CrownSweep/Core.lean` | $p \ge 2$ and every divisor of $p$ is $1$ or $p$. | `isPrime_9000011` (`9000011 ≥ 9000000` prime). |
| `multTableSize X Y` | `CrownSweep/ErdosMultiplicationTable.lean` | Exact cardinality $|\{ab : 1 \le a \le X,\; 1 \le b \le Y\}|$ via `dedup` on `interval1 X × interval1 Y`. | `multTable_exact_4_4` (`9`), `multTable_exact_5_5` (`14`), `multTable_not_full_4_4` (`9 ≠ 16`). |
| `IsLineFree3 p A` | `CrownSweep/SuperKovacsAG3.lean` | Every affine line $t \mapsto (x_0 + t\,dx, y_0 + t\,dy, z_0 + t\,dz) \pmod p$ with $(dx,dy,dz) \neq (0,0,0)$ contains some $t \in \mathrm{Fin}\,p$ outside $A$. | `ag3_f3_full_not_line_free`, `ag3_f3_single_line_not_line_free`, positive control `ag3_f3_cube_minus_one_line_free` (`|A|=8`). |
| `IsLineFreeField3 F A` | `CrownSweep/SubfieldAndBaerAG3.lean` | Exact affine line-freeness over any constructive `FiniteFieldData Q` satisfying all field axioms (zero-divisor-free, $0 \neq 1$, inverses, distributivity, associativity, commutativity). | `ag3_f9_full_not_line_free`. |
| `Is3APFree3 n U` | `CrownSweep/Fp3SliceRank.lean` | No $x, d \in \mathbb{F}_3^n$ with $d \neq 0$ have $x, x+d, x+2d \in U$. | `f3_dim1_full_not_3ap_free`, positive control `f3_dim2_cap_4` (`|U|=4`). |
| `IsProper6APFree n A` | `CrownSweep/PachPalinczaZ6Sweep.lean` | No $x, d \in (\mathbb{Z}/6\mathbb{Z})^n$ whose 6 points $x + j\cdot d$ ($j=0,\dots,5$) are pairwise distinct and all lie in $A$. (Matches Pach–Palincza 2022 verbatim!) | `z6_dim1_full_not_6ap_free`, `z6_dim3_full_not_6ap_free`. |
| `SquareDiffFree N A` | `CrownSweep/SarkozyCompositeLift.lean` | For all $0 \le x < y < N$ with $x, y \in A$ and all $s \in \mathbb{N}$, $x + s^2 \neq y$. | `sarkozy_negative_0_4` (`4-0=2²`), `sarkozy_negative_full_2` (`1-0=1²`), positive control `sarkozy_witness_0_2_free` (`|{0,2}|=2`). |

## 2. Line-by-Line Challenge ↔ Solution Mapping (All 16 Targets)

| # | `Challenge.lean` Specification | `Solution.lean` Proof | Exact Mathematical Statement | Scope Notes |
| :-: | :--- | :--- | :--- | :--- |
| 1 | `Statement_MultTableTwoSieve` | `solve_multTableTwoSieve` | $\forall X,Y,\; M(X,Y) \le XY - \lfloor X/2\rfloor\lfloor Y/2\rfloor$ | Exact for all $X, Y \in \mathbb{N}$. |
| 2 | `Statement_ErdosMultiplicationTableZeroDensity` | `solve_erdosMultiplicationTableZeroDensity` | $\forall a,b > 0,\;\exists N_0,\;\forall X,Y \ge N_0,\; b\,M(X,Y) \le a\,XY$ | Exact $\varepsilon = a/b$ cleared-denominator statement of Erdős (1955). |
| 3 | `Statement_SuperKovacsOmega` | `solve_superKovacsOmega` | $\forall C,\;\exists p_0,\;\forall p \ge p_0$ prime, $\exists$ line-free $A \subseteq AG(3,\mathbb{F}_p)$ with $|A| \ge (p-1)^3 + C p\lfloor\sqrt{p}\rfloor$ | Unbounded $\omega(p^{3/2})$ over all primes; analytic $(\log p)^{\delta/2}$ rate via Ford (2008) is paper-level only. |
| 4 | `Statement_SuperKovacsExplicitBeat` | `solve_superKovacsExplicitBeat` | $\forall p \ge 9{,}000{,}000$ prime, $\exists$ line-free $A \subseteq AG(3,\mathbb{F}_p)$ with $7(p-1)^3 + p\lfloor\sqrt{p}\rfloor \le 7|A|$ | Effective explicit threshold; non-vacuous at $p = 9{,}000{,}011$. |
| 5 | `Statement_SubfieldAG3ZeroDeletion` | `solve_subfieldAG3ZeroDeletion` | $\forall E : \mathrm{QuadExtData}\,q,\;\forall \ell \le q-1,\;\exists$ line-free $A \subseteq AG(3,\mathbb{F}_{q^2})$ with $|A| + \ell(\ell+1)q = (q^2-1)^3 + \ell(q^2+1)$ | Exact equality for every quadratic extension $\mathbb{F}_{q^2}/\mathbb{F}_q$. |
| 6 | `Statement_BaerConeAG3Bound` | `solve_baerConeAG3Bound` | $\forall B : \mathrm{DisjointBaerCubic}\,q,\;\exists$ line-free $A \subseteq AG(3,\mathbb{F}_{q^2})$ with $|A| + 1 + 2(q^2-1)(q^2+q+1) = q^6$ | Exact equality for every quadratic extension admitting an irreducible cubic over $\mathbb{F}_q$ (i.e., every prime power $q$). |
| 7 | `Statement_AG3_F9_Subfield` | `solve_ag3_f9_subfield` | $\exists$ line-free $A \subseteq AG(3,\mathbb{F}_9)$ with $|A| \ge 516$ | Concrete verified field `quadExtF9`. |
| 8 | `Statement_AG3_F25_Subfield` | `solve_ag3_f25_subfield` | $\exists$ line-free $A \subseteq AG(3,\mathbb{F}_{25})$ with $|A| \ge 13{,}846$ | Concrete verified field `quadExtF25`. |
| 9 | `Statement_AG3_F9_Baer` | `solve_ag3_f9_baer` | $\exists$ line-free $A \subseteq AG(3,\mathbb{F}_9)$ with $|A| \ge 520$ | Concrete verified disjoint Baer cones over $\mathbb{F}_9$. |
| 10 | `Statement_AG3_F25_Baer` | `solve_ag3_f25_baer` | $\exists$ line-free $A \subseteq AG(3,\mathbb{F}_{25})$ with $|A| \ge 14{,}136$ | Concrete verified disjoint Baer cones over $\mathbb{F}_{25}$. |
| 11 | `Statement_EllenbergGijswijtF3` | `solve_ellenbergGijswijtF3` | $\forall n,\; U \subseteq \mathbb{F}_3^n$ 3-AP-free $\implies |U| \le 3\,M_3(n,\lfloor 2n/3\rfloor)$ | Self-contained zero-Mathlib proof via Tao's slice rank. |
| 12 | `Statement_AffineSubspace3APSupersat` | `solve_affineSubspace3APSupersat` | $\forall 1 \le m \le n,\; S\subseteq\mathbb{F}_3^n$, $6(3^n-1)|S| \le 18(3^n-1)3^{n-m}M_3(m,\lfloor 2m/3\rfloor) + (3^m-1)t_3(S)$ | Exact elementary double-counting over affine $m$-flats; zero removal lemma. |
| 13 | `Statement_R6_Z6_BeatsPachPalinczaAllN` | `solve_r6_z6_beatsPachPalinczaAllN` | $\forall n \ge 1,\; A \subseteq (\mathbb{Z}/6\mathbb{Z})^n$ proper 6-AP-free $\implies |A|\cdot 2500^n \le 4\cdot 14271^n$ | Holds for **every** $n \ge 1$ with explicit constant $4$ and base $5.7084 < 5.709$. |
| 14 | `Statement_R6_Z6_Beats5709AllN` | `solve_r6_z6_beats5709AllN` | $\forall n \ge 1,\; A \subseteq (\mathbb{Z}/6\mathbb{Z})^n$ proper 6-AP-free $\implies |A|\cdot 1000^n \le 4\cdot 5709^n$ | Direct cleared-denominator beat of Pach–Palincza's $5.709^n$. |
| 15 | `Statement_R6_Z6_CubeGe118` | `solve_r6_z6_cubeGe118` | $\exists$ proper 6-AP-free $A \subseteq (\mathbb{Z}/6\mathbb{Z})^3$ with $|A| \ge 118$ | Beats Pach–Palincza's `117` in pure Lean kernel (zero `native_decide`). |
| 16 | `Statement_SarkozyAllNBeatsKrachun07531` | `solve_sarkozyAllNBeatsKrachun07531` | $\exists N_0,\;\forall N \ge N_0,\;\exists$ square-difference-free $A \subseteq [0,N)$ with $N^{7531} < |A|^{10000}$, $N^{753} < |A|^{1000}$, and $N^3 < |A|^4$ | Holds for **every** integer $N \ge N_0 = \mathrm{scaleOf}(33095)$ (not merely infinitely often!), beating Krachun's 10-prime limit `0.75279646` and Ruzsa's `3/4`. |
