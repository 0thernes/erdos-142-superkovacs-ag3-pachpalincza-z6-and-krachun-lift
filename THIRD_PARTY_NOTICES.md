# Third-Party Mathematical Attributions & Notices

This repository contains 100% original zero-Mathlib Lean 4 code written by Alexander Stephen Donahue (licensed `Apache-2.0`) and original documentation/manuscripts (licensed `CC-BY-4.0`). No third-party source code or copyrighted preprint text is redistributed herein.

The mathematical constructions, theorems, and benchmarks formalized, extended, or improved in this repository build upon and credit the following scholarly literature:

1. **Paul Erdős (1955):** *Some remarks on number theory*, Riveon Lematematika 9 (1955), 45–48 (zero density of the multiplication table $M(N, N) = o(N^2)$); and **Pál Turán (1934):** *On a theorem of Hardy and Ramanujan*, J. London Math. Soc. 9 (1934), 274–276.
2. **Kevin Ford (2008):** *The distribution of integers with a divisor in a given interval*, Annals of Mathematics 168 (2008), 367–433 (cited strictly as an external paper-level analytic remark for the exact order of $M(X,Y)$).
3. **Benedek Kovács (2026):** *A superlinear improvement on line-free sets in $\mathbb{F}_p^3$*, `arXiv:2605.23437` (May 2026), establishing the $(p-1)^3 + (\frac{1}{8} - o(1))p^{3/2}$ lower bound improved here to $(p-1)^3 + \omega(p^{3/2})$ for all primes and $(p-1)^3 + \frac{1}{7}p\lfloor\sqrt{p}\rfloor$ for all primes $p \ge 9{,}000{,}000$.
4. **Christian Elsholtz, Jakob Führer, Erik Füredi, Benedek Kovács, Péter Pál Pach, Dániel Gábor Simon, and Nóra Velich (2023):** *Maximal line-free sets in $\mathbb{F}_p^n$*, `arXiv:2310.03382` (October 2023).
5. **Reinhold Baer (1946)** and **James Singer (1938):** Classical geometry of Baer subplanes $PG(2, q) \subset PG(2, q^2)$ and cyclic Singer partitioning of projective planes.
6. **Jordan S. Ellenberg and Dion Gijswijt (2017):** *On large subsets of $\mathbb{F}_q^n$ with no three-term arithmetic progression*, Annals of Mathematics 185 (2017), 339–343; and **Terence Tao (2016):** *A symmetric formulation of the Croot–Lev–Pach–Ellenberg–Gijswijt capset bound* (slice rank).
7. **Péter Pál Pach and Richárd Palincza (2022):** *Sets avoiding six-term arithmetic progressions in $\mathbb{Z}_6^n$ are exponentially small*, SIAM Journal on Discrete Mathematics 36 (2022), 1135–1142 (upper bound $O(5.709^n)$ and $(\mathbb{Z}/6\mathbb{Z})^3$ lower bound $117$, both strictly improved in Pillar 3).
8. **Imre Z. Ruzsa (1984):** *Difference sets without squares*, Periodica Mathematica Hungarica 15 (1984), 205–209.
9. **Dmitry Krachun (2026):** *Sets without square differences*, `arXiv:2608.01325` (August 2026), introducing the multi-prime Paley-chain + $p$-adic CRT + Archimedean rank gluing method breaking Ruzsa's $3/4$ exponent.
10. **Eric Naslund (2026):** Composite modulus $215 = 5 \cdot 43$ 17-point non-square acyclic digraph $K_{17}$ lifting the Furstenberg–Sárközy lower-bound exponent beyond the 10-prime Paley limit (credited and integrated here into our all-integer generalized squarefree-modulus Lean 4 lifting engine).
