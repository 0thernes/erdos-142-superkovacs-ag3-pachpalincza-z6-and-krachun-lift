# Zero-Mathlib Lean 4 Crown Sweep: Super-Kovács $\omega(p^{3/2})$ & Disjoint Baer Cones in $AG(3, \mathbb{F}_q)$, Two-Sided Pach–Palincza Sweep on $(\mathbb{Z}/6\mathbb{Z})^n$, and All-Integer Composite Krachun–Naslund $K_{17}$ Furstenberg–Sárközy Lift ($> 0.7531$)

- **Author:** Alexander Stephen Donahue (`0thernes`)
- **ORCID:** [0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648)
- **Affiliation:** Independent Researcher, Spokane, Washington, USA
- **Repository:** <https://github.com/0thernes/erdos-142-superkovacs-ag3-pachpalincza-z6-and-krachun-lift>
- **Lean Toolchain:** `leanprover/lean4:v4.36.0` (Zero Mathlib, `autoImplicit = false`, `warningAsError = true`)
- **License:** Code `Apache-2.0` ([LICENSE](LICENSE)); Manuscripts & Documentation `CC-BY-4.0` ([LICENSE-DOCS](LICENSE-DOCS))
- **Status & Integrity Disclosure:** **Not peer reviewed.** **Erdős Problem #142 (\$10,000) remains OPEN WORLDWIDE.** All 16 headline theorems and 31 additional audit/control theorems in this repository are formally machine-checked by the Lean 4.36.0 kernel and independently re-verified by `leanchecker --fresh`.

---

## Executive Summary of Four Machine-Checked Pillars

This standalone zero-Mathlib Lean 4 repository (`12` `.lean` files, `12,618` lines, `593` declarations, `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` custom axioms) proves four self-contained mathematical breakthroughs spanning four major benchmarks in additive combinatorics and finite affine geometry adjacent to Erdős Problem #142:

| Pillar | Lean Module(s) | Headline Machine-Checked Result | Benchmark Beaten / Closed |
| :--- | :--- | :--- | :--- |
| **1. Erdős Multiplication Table (1955)** | `CrownSweep/ErdosMultiplicationTable.lean` | `erdos_multiplication_table_zero_density`: pure-`Nat` proof that $M(X,Y) = o(XY)$ (plus explicit 2-sieve `multTableSize_two_sieve`: $M(X,Y) \le XY - \lfloor X/2\rfloor\lfloor Y/2\rfloor$). | Complete zero-Mathlib formalization of Erdős (1955) via elementary Turán–Hardy–Ramanujan prime-factor counting and dyadic/exponential tail bounds. |
| **2A. All-Prime Super-Kovács in $AG(3,\mathbb{F}_p)$** | `CrownSweep/SuperKovacsAG3.lean` | `super_kovacs_omega_p_three_halves`: $\forall C,\;\exists p_0,\;\forall p\ge p_0$ prime, $\exists$ affine-line-free $A\subseteq AG(3,\mathbb{F}_p)$ with $|A| \ge (p-1)^3 + C\,p\lfloor\sqrt{p}\rfloor$; plus `super_kovacs_explicit_beats_one_eighth`: $|A| \ge (p-1)^3 + \frac{1}{7}p\lfloor\sqrt{p}\rfloor$ for **every** prime $p \ge 9{,}000{,}000$. | Strictly beats Benedek Kovács (May 2026, `arXiv:2605.23437`, $\frac{1}{8}p^{3/2}$) by an **unbounded $\omega(1)$ factor** over all primes, and beats $\frac{1}{8}$ explicitly with $\frac{1}{7}$ for all $p \ge 9{,}000{,}000$ (non-vacuity proved at $p = 9{,}000{,}011$). |
| **2B. All-$q^2$ Subfield & Baer Cones in $AG(3,\mathbb{F}_{q^2})$** | `CrownSweep/SubfieldAndBaerAG3.lean` | `subfield_ag3_zero_deletion`: exact zero-deletion subfield identity $|A| + \ell(\ell+1)q = (q^2-1)^3 + \ell(q^2+1)$; `baer_cone_ag3_bound`: 2-disjoint-Baer-subplane cone construction with exact cardinality $q^6 - 2q^4 - 2q^3 + 2q + 1$; concrete verified instances on $\mathbb{F}_9$ ($516$, $520$) and $\mathbb{F}_{25}$ ($13{,}846$, $14{,}136$). | Universal all-$q^2$ exact structural lift ($2\times$ Kovács via zero-deletion subfield; exact $q^4$ quadratic surplus via disjoint Baer cones) with concrete $\mathbb{F}_9$ and $\mathbb{F}_{25}$ realizations. |
| **3. Two-Sided Pach–Palincza Sweep on $(\mathbb{Z}/6\mathbb{Z})^n$** | `CrownSweep/Fp3SliceRank.lean`, `CrownSweep/PachPalinczaZ6Sweep.lean` | **Upper:** self-contained $\mathbb{F}_3^n$ Ellenberg–Gijswijt (`ellenberg_gijswijt_f3`) + exact affine $m$-subspace 3-AP supersaturation (`affine_subspace_3ap_supersat`, **zero Fox–Lovász, zero removal lemma**) $\implies$ `r6_z6_beats_pach_palincza_all_n`: $|A|\cdot 2500^n \le 4\cdot 14271^n$ (`5.7084^n < 5.709^n`) for **every** $n \ge 1$. **Lower:** pure-kernel CRT-certified `r6_z6_cube_ge_118` ($|A| = 118$ proper 6-AP-free in $(\mathbb{Z}/6\mathbb{Z})^3$). | Strictly beats **both sides** of Pach–Palincza (2022) on $(\mathbb{Z}/6\mathbb{Z})^n$: all-$n$ upper bound base $5.7084 < 5.709$ (removing any $O(\cdot)$ hidden constant) AND $(\mathbb{Z}/6\mathbb{Z})^3$ lower bound $118 > 117$. |
| **4. All-Integer Composite Krachun–Naslund $K_{17}$ Furstenberg–Sárközy Lift** | `CrownSweep/SarkozyCompositeLift.lean` | `sarkozy_all_N_beats_krachun_07531`: $\exists N_0 = \mathrm{scaleOf}(33095),\;\forall N \ge N_0,\;\exists$ square-difference-free $A \subseteq [0,N)$ with $N^{7531} < |A|^{10000}$ ($> 0.7531$), $N^{753} < |A|^{1000}$, and $N^3 < |A|^4$. | Generalized squarefree-modulus CRT + Archimedean rank gluing uniting Naslund's composite `(5,43)=215` 17-point DAG $K_{17}$ with 9 Paley primes + $2^{10}=1024$-th power 24-bit interval certificate + constructive bracketing, lifting from infinitely-often to **ALL integers $N \ge N_0$** and beating Krachun (`arXiv:2608.01325`)'s 10-prime limit `0.75279646` and Ruzsa (1984)'s `3/4`. |

---

## Verification Architecture & Axiom Audit

Every theorem in `VerifyAxioms.lean` (`47` audited declarations covering all four pillars, all `16` `Challenge`/`Solution` targets, and `11` non-vacuity / adversarial negative controls) depends strictly on a subset of the three standard Lean 4 kernel axioms:

```text
[propext, Classical.choice, Quot.sound]
```

- **Zero `sorry` / `admit`** across all 12 `.lean` files.
- **Zero `native_decide` / `Lean.ofReduceBool` / `Lean.trustCompiler`** (all finite certificates are checked purely inside the Lean 4 kernel reducer).
- **Zero custom `axiom` declarations** and **zero Mathlib dependencies** (`lakefile.toml` imports Lean 4 `Init` only).
- **Verbatim `#print axioms` transcript:** committed in [audit_artifacts/verify_axioms_output.txt](audit_artifacts/verify_axioms_output.txt) and diff-verified on every CI run.
- **Independent fresh kernel replay:** `lake env leanchecker --fresh CrownSweep` and `lake env leanchecker --fresh Solution` both pass with exit code `0`.
- **Independent exact-integer Python oracle & tamper suite:** [scripts/verify_crown_sweep.py](scripts/verify_crown_sweep.py) is self-AST-audited for zero `float` literals and zero `ast.Div` (`/`) operators, independently checks all four pillars (including exhaustive 66,429-line verification of the $\mathbb{F}_9$ Baer cone, exhaustive 46,440-pair verification of `wit118` in $(\mathbb{Z}/6\mathbb{Z})^3$, and exact big-integer $1024$-th power verification of the $m_0 = 33{,}095$ threshold), and passes `7/7` adversarial tamper rejections (including a live Lean 4 kernel rejection of a false theorem).

---

## One-Command Local Replay

```bash
lake build CrownSweep Challenge Solution
lake env lean VerifyAxioms.lean
lake env leanchecker --fresh CrownSweep
lake env leanchecker --fresh Solution
python3 scripts/verify_crown_sweep.py --tamper-test
python3 scripts/check_readme_axioms.py
sha256sum --strict -c CHECKSUMS.sha256
```

---

## Honest Epistemic Scope & Relation to Erdős Problem #142

1. **Erdős Problem #142 (\$10,000) remains OPEN WORLDWIDE.** Establishing $r_k(N) = o(N / \log N)$ for all $k \ge 3$ (the asymptotic threshold required to prove the Erdős–Turán conjecture on arithmetic progressions in sets of divergent reciprocal sum) is untouched at $k \ge 4$ by any result in this repository, and remains open worldwide even for $k = 4$.
2. **Formal vs. paper-analytic boundary:** In Pillar 2A, the Lean 4 kernel unconditionally proves the all-prime $\omega(p^{3/2})$ growth rate (`super_kovacs_omega_p_three_halves`) via Erdős's 1955 multiplication table theorem (`erdos_multiplication_table_zero_density`), as well as the explicit $p \ge 9{,}000{,}000$ beat with coefficient $\frac{1}{7} > \frac{1}{8}$. Quantitative refinements of the growth rate to $(\log p)^{\delta/2}$ ($\delta = 1 - \frac{1 + \log\log 2}{\log 2} \approx 0.08607$) via Ford (2008) are discussed strictly as **paper-level analytic remarks** citing Ford (2008), and are explicitly distinguished from the machine-checked Lean 4 theorems.
3. **Not peer reviewed.** This work has not undergone formal journal peer review.

---

## Transparent AI-Assistance & CRediT Disclosure

- **Conceptualization, Problem Selection, Methodology, Validation, Supervision, Writing & Final Verification:** Alexander Stephen Donahue (`ORCID: 0009-0006-8168-9648`).
- **AI Assistance Disclosure:** Large language model coding and mathematical reasoning assistants (Google Antigravity / Gemini) were used during proof search, Lean 4 tactic engineering, independent exact-integer oracle scripting, and LaTeX manuscript drafting. Every mathematical claim labeled machine-checked is verified independently by the Lean 4.36.0 kernel, `leanchecker --fresh`, and the zero-float Python oracle; the human author assumes sole responsibility for all statements, attributions, and disclosures.
