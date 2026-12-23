/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648).
Independent Researcher, Spokane, Washington, USA.

Canonical Challenge Specification (`Challenge.lean`):
Exact, self-contained `Prop` specifications for all 16 Crown Sweep theorems across all
four pillars (ZERO `sorry`, ZERO `axiom`, ZERO Mathlib). Every statement is proved verbatim
in `Solution.lean` from `CrownSweep.*`.
-/
import CrownSweep.Core
import CrownSweep.ErdosMultiplicationTable
import CrownSweep.SuperKovacsAG3
import CrownSweep.SubfieldAndBaerAG3
import CrownSweep.Fp3SliceRank
import CrownSweep.PachPalinczaZ6Sweep
import CrownSweep.SarkozyCompositeLift

namespace CrownSweep.Challenge

open CrownSweep.Core
open CrownSweep.ErdosMultiplicationTable
open CrownSweep.SuperKovacsAG3
open CrownSweep.SubfieldAndBaerAG3
open CrownSweep.Fp3SliceRank
open CrownSweep.PachPalinczaZ6Sweep
open CrownSweep.SarkozyCompositeLift

/-! ### Pillar 1: Erdős's (1955) Multiplication Table Theorem -/

/-- Exact 2-sieve upper bound on the multiplication table `M(X, Y)`. -/
def Statement_MultTableTwoSieve : Prop :=
  ∀ X Y : Nat, multTableSize X Y ≤ X * Y - (X / 2) * (Y / 2)

/-- Erdős's (1955) Multiplication Table Theorem: `M(X, Y) = o(X Y)` in pure `Nat`. -/
def Statement_ErdosMultiplicationTableZeroDensity : Prop :=
  ∀ a b : Nat, 0 < a → 0 < b →
    ∃ N₀ : Nat, ∀ X Y : Nat, N₀ ≤ X → N₀ ≤ Y → b * multTableSize X Y ≤ a * (X * Y)

/-! ### Pillar 2A: All-Prime Super-Kovács `ω(p^{3/2})` Crown in `AG(3, F_p)` -/

/-- Unbounded `ω(p^{3/2})` lower bound for line-free subsets of `AG(3, F_p)`,
    beating Benedek Kovács (2026)'s `(1/8) p^{3/2}` by an arbitrarily large constant `C`. -/
def Statement_SuperKovacsOmega : Prop :=
  ∀ C : Nat, ∃ p₀ : Nat, ∀ p : Nat, IsPrime p → p₀ ≤ p →
    ∃ A : Fin p → Fin p → Fin p → Bool,
      IsLineFree3 p A ∧ (p - 1) ^ 3 + C * p * Nat.sqrt p ≤ card3 p A

/-- Explicit threshold-free `1/7 > 1/8` beat of Kovács (2026) for every prime `p ≥ 9,000,000`. -/
def Statement_SuperKovacsExplicitBeat : Prop :=
  ∀ p : Nat, IsPrime p → 9000000 ≤ p →
    ∃ A : Fin p → Fin p → Fin p → Bool,
      IsLineFree3 p A ∧ 7 * (p - 1) ^ 3 + p * Nat.sqrt p ≤ 7 * card3 p A

/-! ### Pillar 2B: All-`q^2` Zero-Deletion Subfield & Disjoint Baer-Cone Crowns in `AG(3, F_{q^2})` -/

/-- All-`q^2` zero-deletion subfield theorem (`2×` Kovács). -/
def Statement_SubfieldAG3ZeroDeletion : Prop :=
  ∀ {q : Nat} (E : QuadExtData q) (ℓ : Nat), ℓ ≤ q - 1 →
    ∃ A : Fin (q * q) → Fin (q * q) → Fin (q * q) → Bool,
      IsLineFreeField3 E.toField A ∧
      cardField3 (q * q) A + ℓ * ((ℓ + 1) * q) = (q * q - 1) ^ 3 + ℓ * (q * q + 1)

/-- All-`q^2` 2-Disjoint-Baer-Subplane Cone Theorem (`|A| = q^6 - 2 q^4 - 2 q^3 + 2 q + 1`). -/
def Statement_BaerConeAG3Bound : Prop :=
  ∀ {q : Nat} (B : DisjointBaerCubic q),
    ∃ A : Fin (q * q) → Fin (q * q) → Fin (q * q) → Bool,
      IsLineFreeField3 B.toField A ∧
      cardField3 (q * q) A + 1 + 2 * (q * q - 1) * (q * q + q + 1) = (q * q) ^ 3

/-- Concrete `AG(3, F_9)` subfield lower bound `≥ 516` (`> 512`). -/
def Statement_AG3_F9_Subfield : Prop :=
  ∃ A : Fin 9 → Fin 9 → Fin 9 → Bool,
    IsLineFreeField3 quadExtF9.toField A ∧ 516 ≤ cardField3 9 A

/-- Concrete `AG(3, F_25)` subfield lower bound `≥ 13846` (`> 13824`). -/
def Statement_AG3_F25_Subfield : Prop :=
  ∃ A : Fin 25 → Fin 25 → Fin 25 → Bool,
    IsLineFreeField3 quadExtF25.toField A ∧ 13846 ≤ cardField3 25 A

/-- Concrete `AG(3, F_9)` Baer cone lower bound `≥ 520` (`> 516`). -/
def Statement_AG3_F9_Baer : Prop :=
  ∃ A : Fin 9 → Fin 9 → Fin 9 → Bool,
    IsLineFreeField3 quadExtF9.toField A ∧ 520 ≤ cardField3 9 A

/-- Concrete `AG(3, F_25)` Baer cone lower bound `≥ 14136` (`> 13846`). -/
def Statement_AG3_F25_Baer : Prop :=
  ∃ A : Fin 25 → Fin 25 → Fin 25 → Bool,
    IsLineFreeField3 quadExtF25.toField A ∧ 14136 ≤ cardField3 25 A

/-! ### Pillar 3: Complete Two-Sided Sweep of Pach–Palincza (2022) on `(ℤ/6ℤ)^n` -/

/-- Self-contained `𝔽₃^n` Ellenberg–Gijswijt cap-set upper bound. -/
def Statement_EllenbergGijswijtF3 : Prop :=
  ∀ (n : Nat) (U : Vec3 n → Bool), Is3APFree3 n U →
    cardVec3 n U ≤ 3 * M3 n (2 * n / 3)

/-- Exact affine `m`-subspace 3-AP supersaturation identity in `𝔽₃^n`. -/
def Statement_AffineSubspace3APSupersat : Prop :=
  ∀ {m n : Nat}, 1 ≤ n → m ≤ n → ∀ (S : Vec3 n → Bool),
    6 * (3 ^ n - 1) * cardVec3 n S ≤
      18 * (3 ^ n - 1) * 3 ^ (n - m) * M3 m (2 * m / 3) + (3 ^ m - 1) * t3Count n S

/-- All-`n` strict upper-bound beat of Pach–Palincza (2022): `|A| ≤ 4 · 5.7084^n` (`< 5.709^n`). -/
def Statement_R6_Z6_BeatsPachPalinczaAllN : Prop :=
  ∀ (n : Nat), 1 ≤ n → ∀ (A : ZModVec 6 n → Bool), IsProper6APFree n A →
    cardZMod 6 n A * 2500 ^ n ≤ 4 * 14271 ^ n

/-- Explicit `5.709^n` corollary for every `n ≥ 1`. -/
def Statement_R6_Z6_Beats5709AllN : Prop :=
  ∀ (n : Nat), 1 ≤ n → ∀ (A : ZModVec 6 n → Bool), IsProper6APFree n A →
    cardZMod 6 n A * 1000 ^ n ≤ 4 * 5709 ^ n

/-- Pure-kernel certified lower-bound breakthrough in `(ℤ/6ℤ)^3`: `r_6((ℤ/6ℤ)^3) ≥ 118 > 117`. -/
def Statement_R6_Z6_CubeGe118 : Prop :=
  ∃ A : ZModVec 6 3 → Bool, IsProper6APFree 3 A ∧ 118 ≤ cardZMod 6 3 A

/-! ### Pillar 4: All-Integer Composite Krachun + Naslund `K₁₇` Furstenberg–Sárközy Lift (`> 0.7531`) -/

/-- All-integer (`∀ N ≥ N₀`) square-difference-free lower bound exceeding `N^{0.7531}`,
    strictly beating Krachun (2026)'s 10-prime limit `0.752796` and Ruzsa (1984)'s `3/4`. -/
def Statement_SarkozyAllNBeatsKrachun07531 : Prop :=
  ∃ N₀ : Nat, ∀ N : Nat, N₀ ≤ N →
    ∃ A : Nat → Bool,
      SquareDiffFree N A ∧
      N ^ 7531 < (countRange A N) ^ 10000 ∧
      N ^ 753 < (countRange A N) ^ 1000 ∧
      N ^ 3 < (countRange A N) ^ 4

end CrownSweep.Challenge
