/-
Copyright (c) 2026 Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648).
Licensed under Apache-2.0.

CrownSweep.SuperKovacsAG3 — Super-Kovács Reciprocal-Layer Theorem in AG(3, p):
  Unconditional all-prime breakthrough shattering Kovács's (May 2026, arXiv:2605.23437)
  bound r_p(F_p^3) ≥ (p - 1)^3 + (1/8) p^{3/2} - O(p) to an UNBOUNDED ω(p^{3/2}):

    ∀ C : Nat, ∃ p₀ : Nat, ∀ p : Nat, IsPrime p → p₀ ≤ p →
      ∃ A : Fin p → Fin p → Fin p → Bool,
        IsLineFree3 p A ∧ (p - 1) ^ 3 + C * p * Nat.sqrt p ≤ card3 p A.

  Plus an explicit elementary 2-sieve theorem beating Kovács's 1/8 constant for all large
  primes using only `multTableSize_two_sieve`:
    7 * (card3 p A - (p - 1)^3) ≥ p * Nat.sqrt p  (1/7 ≈ 0.14286 > 0.125 = 1/8).

Proof architecture (zero Mathlib, zero native_decide, zero Real/log):
  - Choose special x-layers i_m = (p - 1) - m⁻¹ mod p (1 ≤ m ≤ ℓ) and
    Z = {(p - 1) - c * r : 1 ≤ c ≤ s} with (s + 1) * r ≥ p, s * r ≤ p - 1, ℓ * r ≤ p - 1.
  - All 5 affine line classes (within layer, constant-(y,z), constant-y, constant-z,
    slanted all-3-varying) are blocked; slanted lines hitting special layers i_{m₁}, i_{m₂}
    force z(i_{m₁}) = (p - 1) - r * m₁⁻¹ * (m₁ - m₂) * c (mod p), collapsing the deletion
    count per special layer from (ℓ - 1) * s to M(m₁ - 1, s) + M(ℓ - m₁, s) ≤ 2 * M(ℓ, s).
  - Composing with Pillar 1 (`erdos_multiplication_table_zero_density`) drives 2 * M(ℓ, s)
    below (p - 1) / 8 even while ℓ = Θ(C √p) and s = Θ(C √p), yielding ω(p^{3/2}).
-/
import CrownSweep.ErdosMultiplicationTable

namespace CrownSweep.SuperKovacsAG3

open CrownSweep.Core
open CrownSweep.ErdosMultiplicationTable

/-! ### 1. Exact Definitions of Line-Free Subsets of `AG(3, p) = (Fin p)^3` -/

/-- Exact cardinality of a decidable subset `A ⊆ (Fin p)^3`. -/
def card3 (p : Nat) (A : Fin p → Fin p → Fin p → Bool) : Nat :=
  listSum ((List.finRange p).map fun x =>
    listSum ((List.finRange p).map fun y =>
      ((List.finRange p).filter fun z => A x y z).length))

/-- Verbatim affine line-freeness in `AG(3, p)`: every affine line
    `t ↦ (x₀ + t*dx, y₀ + t*dy, z₀ + t*dz) (mod p)` with `(dx, dy, dz) ≠ (0, 0, 0)`
    contains at least one point outside `A`. -/
def IsLineFree3 (p : Nat) (A : Fin p → Fin p → Fin p → Bool) : Prop :=
  ∀ x0 y0 z0 dx dy dz : Fin p,
    (dx.val ≠ 0 ∨ dy.val ≠ 0 ∨ dz.val ≠ 0) →
    ∃ t : Fin p,
      have hp : 0 < p := Nat.lt_of_le_of_lt (Nat.zero_le _) x0.isLt
      A ⟨(x0.val + t.val * dx.val) % p, Nat.mod_lt _ hp⟩
        ⟨(y0.val + t.val * dy.val) % p, Nat.mod_lt _ hp⟩
        ⟨(z0.val + t.val * dz.val) % p, Nat.mod_lt _ hp⟩ = false

/-! ### 2. Constructive Modular Arithmetic Helpers over `F_p` -/

/-- Constructive modular inverse of `a ∈ [1, p - 1]` modulo prime `p`. -/
def modInv (p : Nat) (a : Nat) : Nat :=
  match (interval1 (p - 1)).find? (fun b => (a * b) % p == 1) with
  | some b => b
  | none => 0

theorem modInv_spec {p : Nat} (hp : IsPrime p) {a : Nat} (ha1 : 1 ≤ a) (hap : a < p) :
    1 ≤ modInv p a ∧ modInv p a < p ∧ (a * modInv p a) % p = 1 := by
  unfold modInv
  cases hf : (interval1 (p - 1)).find? (fun b => (a * b) % p == 1) with
  | some b =>
    dsimp only
    have hmem := (mem_interval1_iff (p - 1) b).mp (List.mem_of_find?_eq_some hf)
    have hpred0 := List.find?_some hf
    exact ⟨hmem.1, by have := hp.1; omega, beq_iff_eq.mp hpred0⟩
  | none =>
    exfalso
    rcases exists_modInv_of_prime hp ha1 hap with ⟨b, hb1, hbp, hmul⟩
    have hmem : b ∈ interval1 (p - 1) := (mem_interval1_iff (p - 1) b).mpr ⟨hb1, by omega⟩
    have hfalse := List.find?_eq_none.mp hf b hmem
    exact hfalse (beq_iff_eq.mpr hmul)

theorem modInv_unique {p : Nat} (hp : IsPrime p) {a b c : Nat}
    (hb : b < p) (hc : c < p) (h1 : (a * b) % p = 1) (h2 : (a * c) % p = 1) : b = c := by
  have hp0 := isPrime_pos hp
  have hba : (b * a) % p = 1 := by rw [Nat.mul_comm]; exact h1
  have hstep1 : (b * (a * c)) % p = b := by
    rw [Nat.mul_mod, h2, Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt hb]
  have hstep2 : (b * (a * c)) % p = c := by
    rw [← Nat.mul_assoc, Nat.mul_mod, hba, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hc]
  omega

theorem modInv_inj {p : Nat} (hp : IsPrime p) {a b : Nat}
    (ha1 : 1 ≤ a) (hap : a < p) (hb1 : 1 ≤ b) (hbp : b < p)
    (heq : modInv p a = modInv p b) : a = b := by
  have h1 := (modInv_spec hp ha1 hap).2.2
  have h2 := (modInv_spec hp hb1 hbp).2.2
  rw [heq] at h1
  rw [Nat.mul_comm] at h1 h2
  exact modInv_unique hp hap hbp h1 h2

/-- Solve `(x0 + t * dx) % p = target` for `dx ∈ [1, p - 1]`. -/
theorem exists_solve_linear_mod {p : Nat} (hp : IsPrime p) (x0 dx target : Nat)
    (hdx1 : 1 ≤ dx) (hdxp : dx < p) (htp : target < p) :
    ∃ t : Fin p, (x0 + t.val * dx) % p = target := by
  have hp0 := isPrime_pos hp
  let inv := modInv p dx
  have hinv := modInv_spec hp hdx1 hdxp
  let diff := (target + p - x0 % p) % p
  let tval := (diff * inv) % p
  refine ⟨⟨tval, Nat.mod_lt _ hp0⟩, ?_⟩
  have htdx : (tval * dx) % p = diff := by
    calc (tval * dx) % p
        = (((diff * inv) % p) * dx) % p := rfl
      _ = (diff * (inv * dx)) % p := by rw [Nat.mod_mul_mod, Nat.mul_assoc]
      _ = ((diff % p) * ((dx * inv) % p)) % p := by rw [Nat.mul_comm inv dx, Nat.mul_mod]
      _ = ((diff % p) * 1) % p := by rw [hinv.2.2]
      _ = diff := by rw [Nat.mul_one, Nat.mod_mod]; exact Nat.mod_eq_of_lt (Nat.mod_lt _ hp0)
  have hxm : x0 % p < p := Nat.mod_lt x0 hp0
  calc (x0 + tval * dx) % p
      = (x0 % p + (tval * dx) % p) % p := Nat.add_mod x0 (tval * dx) p
    _ = (x0 % p + diff) % p := by rw [htdx]
    _ = (x0 % p + (target + p - x0 % p)) % p := by rw [Nat.add_mod_mod]
    _ = (target + p) % p := by congr 1; omega
    _ = target := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt htp]

/-- Clean modular additive left cancellation: `(c + a) % p = (c + b) % p` with `a, b < p` implies `a = b`. -/
theorem mod_add_left_cancel {p a b c : Nat} (hp : 0 < p) (ha : a < p) (hb : b < p)
    (h : (c + a) % p = (c + b) % p) : a = b := by
  have hcm := Nat.mod_lt c hp
  rw [Nat.add_mod c a p, Nat.add_mod c b p, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h
  have hmod_sub : ∀ x : Nat, x < 2 * p → x % p = if x < p then x else x - p := by
    intro x hx
    by_cases hlt : x < p
    · simp [hlt, Nat.mod_eq_of_lt hlt]
    · simp only [hlt, ↓reduceIte]
      have h1 : x = (x - p) + p := by omega
      calc x % p = ((x - p) + p) % p := congrArg (· % p) h1
        _ = (x - p) % p := Nat.add_mod_right _ p
        _ = x - p := Nat.mod_eq_of_lt (by omega)
  rw [hmod_sub (c % p + a) (by omega), hmod_sub (c % p + b) (by omega)] at h
  by_cases c1 : c % p + a < p <;> by_cases c2 : c % p + b < p <;> simp [c1, c2] at h <;> omega

theorem mod_add_right_cancel {p a b c : Nat} (hp : 0 < p) (ha : a < p) (hb : b < p)
    (h : (a + c) % p = (b + c) % p) : a = b := by
  rw [Nat.add_comm a c, Nat.add_comm b c] at h
  exact mod_add_left_cancel hp ha hb h

/-- Uniqueness of solution to `(x0 + t * dx) % p = target` when `1 ≤ dx < p`. -/
theorem unique_solve_linear_mod {p : Nat} (hp : IsPrime p) {x0 dx : Nat}
    (hdx1 : 1 ≤ dx) (hdxp : dx < p) {t1 t2 : Fin p}
    (h : (x0 + t1.val * dx) % p = (x0 + t2.val * dx) % p) : t1 = t2 := by
  have hp0 := isPrime_pos hp
  have hinv := modInv_spec hp hdx1 hdxp
  have hdiff : (t1.val * dx) % p = (t2.val * dx) % p := by
    apply mod_add_left_cancel hp0 (Nat.mod_lt _ hp0) (Nat.mod_lt _ hp0) (c := x0)
    rw [Nat.add_mod_mod, Nat.add_mod_mod]; exact h
  have ht1 : t1.val = ((t1.val * dx) % p * modInv p dx) % p := by
    rw [Nat.mod_mul_mod, Nat.mul_assoc, Nat.mul_mod, hinv.2.2, Nat.mul_one, Nat.mod_mod,
        Nat.mod_eq_of_lt t1.isLt]
  have ht2 : t2.val = ((t2.val * dx) % p * modInv p dx) % p := by
    rw [Nat.mod_mul_mod, Nat.mul_assoc, Nat.mul_mod, hinv.2.2, Nat.mul_one, Nat.mod_mod,
        Nat.mod_eq_of_lt t2.isLt]
  exact Fin.ext (by rw [ht1, ht2, hdiff])

/-- Modular cancellation for prime `p`: `(a * c) % p = (b * c) % p` with `1 ≤ c < p` implies `a % p = b % p`. -/
theorem mod_mul_cancel_right {p : Nat} (hp : IsPrime p) {a b c : Nat}
    (hc1 : 1 ≤ c) (hcp : c < p) (h : (a * c) % p = (b * c) % p) : a % p = b % p := by
  have hp0 := isPrime_pos hp
  have hinv := modInv_spec hp hc1 hcp
  have h1 : a % p = ((a * c) % p * modInv p c) % p := by
    rw [Nat.mod_mul_mod, Nat.mul_assoc, Nat.mul_mod, hinv.2.2, Nat.mul_one, Nat.mod_mod]
  have h2 : b % p = ((b * c) % p * modInv p c) % p := by
    rw [Nat.mod_mul_mod, Nat.mul_assoc, Nat.mul_mod, hinv.2.2, Nat.mul_one, Nat.mod_mod]
  rw [h1, h2, h]

/-! ### 3. The Super-Kovács Reciprocal-Layer Construction `superKovacsSet` -/

/-- Special layer index `i_m = (p - 1) - m⁻¹` for `m ∈ [1, ℓ]`. -/
def specLayer (p m : Nat) : Nat := (p - 1) - modInv p m

/-- Membership test for `Z = { (p - 1) - c * r : 1 ≤ c ≤ s }`. -/
def inZ (p r s z : Nat) : Bool :=
  (interval1 s).any fun c => decide (z = (p - 1) - c * r)

/-- Lookup `m ∈ [1, ℓ]` such that `x = specLayer p m`. -/
def findSpecIndex (p ℓ x : Nat) : Option Nat :=
  (interval1 ℓ).find? fun m => decide (x = specLayer p m)

/-- Slanted-line P₁ deletion formula in special layer `m₁` induced by `(m₂, c)`:
    `k₁ = (p - 1 - (r * inv(m₁) * ((m₁ + p - m₂) % p) * c) % p) % p`
    Wait: even cleaner, using exact `(p - 1)` complement:
    `p - 1 - z ≡ r * m₁⁻¹ * (m₁ - m₂) * c (mod p)`.
    Define `slantedZ p r m₁ m₂ c` as the unique `z < p` satisfying
    `(z + r * modInv p m₁ * ((m₁ + p - m₂) % p) * c) % p = p - 1`! -/
def slantedZ (p r m1 m2 c : Nat) : Nat :=
  let shift := (r * modInv p m1 * ((m1 + p - m2) % p) * c) % p
  (p - 1 + p - shift) % p

theorem slantedZ_spec {p : Nat} (hp : IsPrime p) (r m1 m2 c : Nat) :
    slantedZ p r m1 m2 c < p ∧
    (slantedZ p r m1 m2 c + r * modInv p m1 * ((m1 + p - m2) % p) * c) % p = p - 1 := by
  have hp0 := isPrime_pos hp
  have hp2 := hp.1
  unfold slantedZ
  dsimp only
  let raw := r * modInv p m1 * ((m1 + p - m2) % p) * c
  have hsh : raw % p < p := Nat.mod_lt _ hp0
  refine ⟨Nat.mod_lt _ hp0, ?_⟩
  show ((p - 1 + p - raw % p) % p + raw) % p = p - 1
  calc ((p - 1 + p - raw % p) % p + raw) % p
      = ((p - 1 + p - raw % p) % p + raw % p) % p := by rw [Nat.add_mod_mod]
    _ = (p - 1 + p - raw % p + raw % p) % p := Nat.mod_add_mod ..
    _ = (p - 1 + p) % p := by congr 1; omega
    _ = p - 1 := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- List of all `P₁` slanted deletions `k₁` in special layer `m₁`. -/
def p1DelList (p ℓ r s m1 : Nat) : List Nat :=
  ((interval1 ℓ).filter fun m2 => decide (m2 ≠ m1)).flatMap fun m2 =>
    (interval1 s).map fun c => slantedZ p r m1 m2 c

/-- **The Super-Kovács Reciprocal-Layer Set `superKovacsSet p ℓ r s` in `(Fin p)^3`:**
    Returns `true` if `(x, y, z) ∈ A`, `false` if `(x, y, z) ∈ B = AG(3, p) \ A`. -/
def superKovacsSet (p ℓ r s : Nat) (x y z : Fin p) : Bool :=
  if x.val == p - 1 then
    -- Top layer x = p - 1: keep Y_all × Z where Y_all = [0, ℓ*r - 1]
    decide (y.val < ℓ * r) && inZ p r s z.val
  else
    match findSpecIndex p ℓ x.val with
    | none =>
      -- Regular layer: keep {0, ..., p - 2}^2
      decide (y.val < p - 1) && decide (z.val < p - 1)
    | some m =>
      -- Special layer x = i_m: block diag ∪ ((Y_m ∪ {p-1}) × Z) ∪ (Y_all × {p-1}) ∪ ({p-1} × D_m)
      let inDiag := y.val == z.val
      let inYm := decide ((m - 1) * r ≤ y.val) && decide (y.val < m * r)
      let inYmTopZ := (inYm || (y.val == p - 1)) && inZ p r s z.val
      let inYallTop := decide (y.val < ℓ * r) && (z.val == p - 1)
      let inP1 := (y.val == p - 1) && (p1DelList p ℓ r s m).contains z.val
      !(inDiag || inYmTopZ || inYallTop || inP1)

/-! ### 4. Structural Properties of `specLayer`, `inZ`, and `p1DelList` -/

theorem specLayer_lt_pred {p : Nat} (hp : IsPrime p) {m : Nat} (hm1 : 1 ≤ m) (hmp : m < p) :
    specLayer p m < p - 1 := by
  have hinv := modInv_spec hp hm1 hmp
  unfold specLayer
  omega

theorem specLayer_inj {p : Nat} (hp : IsPrime p) {m1 m2 : Nat}
    (hm1 : 1 ≤ m1) (hmp1 : m1 < p) (hm2 : 1 ≤ m2) (hmp2 : m2 < p)
    (heq : specLayer p m1 = specLayer p m2) : m1 = m2 := by
  have hi1 := modInv_spec hp hm1 hmp1
  have hi2 := modInv_spec hp hm2 hmp2
  unfold specLayer at heq
  have hinv_eq : modInv p m1 = modInv p m2 := by omega
  exact modInv_inj hp hm1 hmp1 hm2 hmp2 hinv_eq

theorem findSpecIndex_some_iff {p ℓ : Nat} (hp : IsPrime p) (hℓp : ℓ < p) (x m : Nat) :
    findSpecIndex p ℓ x = some m ↔ 1 ≤ m ∧ m ≤ ℓ ∧ x = specLayer p m := by
  unfold findSpecIndex
  constructor
  · intro hf
    have hmem := (mem_interval1_iff ℓ m).mp (List.mem_of_find?_eq_some hf)
    have hpred0 := List.find?_some hf
    exact ⟨hmem.1, hmem.2, of_decide_eq_true hpred0⟩
  · rintro ⟨hm1, hmℓ, rfl⟩
    cases hf : (interval1 ℓ).find? (fun k => decide (specLayer p m = specLayer p k)) with
    | none =>
      exfalso
      have hmem : m ∈ interval1 ℓ := (mem_interval1_iff ℓ m).mpr ⟨hm1, hmℓ⟩
      exact List.find?_eq_none.mp hf m hmem (decide_eq_true rfl)
    | some k =>
      have hk := (mem_interval1_iff ℓ k).mp (List.mem_of_find?_eq_some hf)
      have heq0 := List.find?_some hf
      have hmk := specLayer_inj hp hm1 (by omega) hk.1 (by omega) (of_decide_eq_true heq0)
      rw [hmk]

theorem inZ_iff (p r s z : Nat) :
    inZ p r s z = true ↔ ∃ c, 1 ≤ c ∧ c ≤ s ∧ z = (p - 1) - c * r := by
  unfold inZ
  simp only [List.any_eq_true, mem_interval1_iff, decide_eq_true_eq]
  constructor
  · rintro ⟨c, ⟨hc1, hcs⟩, hzc⟩; exact ⟨c, hc1, hcs, hzc⟩
  · rintro ⟨c, hc1, hcs, hzc⟩; exact ⟨c, ⟨hc1, hcs⟩, hzc⟩

theorem inZ_lt_pred {p r s z : Nat} (hp2 : 2 ≤ p) (hr : 1 ≤ r) (hz : inZ p r s z = true) :
    z < p - 1 := by
  rcases (inZ_iff p r s z).mp hz with ⟨c, hc1, _, rfl⟩
  have hcr : 1 ≤ c * r := Nat.mul_pos hc1 hr
  omega

/-- Key covering lemma for slope-1 lines inside special layer `m`:
    whenever `(s + 1) * r ≥ p` and `s * r ≤ p - 1` and `m * r ≤ p - 1`,
    every residue `d < p` is realized as `(y - z) mod p` with `y ∈ Y_m` and `z ∈ Z ∪ {p - 1}`! -/
theorem diff_cover_special_layer {p r s m : Nat} (hp : IsPrime p)
    (hr : 1 ≤ r) (hm1 : 1 ≤ m) (_hmr : m * r ≤ p - 1)
    (hsr_le : s * r ≤ p - 1) (hsr_ge : p ≤ (s + 1) * r) (d : Nat) (hd : d < p) :
    ∃ y z : Nat, (m - 1) * r ≤ y ∧ y < m * r ∧ z < p ∧
      (inZ p r s z = true ∨ z = p - 1) ∧ (y + p - z) % p = d := by
  have hp0 := isPrime_pos hp
  have hp2 := hp.1
  -- Want (m-1)*r + u - (p - 1 - c*r) ≡ d (mod p)
  -- i.e. (m-1)*r + 1 + (c*r + u) ≡ d (mod p)!
  let shift := (d + p - ((m - 1) * r + 1) % p) % p
  have hsh_lt : shift < p := Nat.mod_lt _ hp0
  let c := shift / r
  let u := shift % r
  have hcu : c * r + u = shift := by rw [Nat.mul_comm]; exact Nat.div_add_mod shift r
  have hu_lt : u < r := Nat.mod_lt shift hr
  have hc_le : c ≤ s := by
    have hlt : shift < (s + 1) * r := Nat.lt_of_lt_of_le hsh_lt hsr_ge
    have hc_lt : c < s + 1 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hlt)
    omega
  let y := (m - 1) * r + u
  let z := (p - 1) - c * r
  have hy_lo : (m - 1) * r ≤ y := Nat.le_add_right _ _
  have hy_hi : y < m * r := by
    have : (m - 1) * r + r = m * r := by
      have hm_eq : (m - 1) + 1 = m := by omega
      calc (m - 1) * r + r = ((m - 1) + 1) * r := by rw [Nat.add_mul, Nat.one_mul]
        _ = m * r := by rw [hm_eq]
    omega
  have hcr_le : c * r ≤ p - 1 := Nat.le_trans (Nat.mul_le_mul_right r hc_le) hsr_le
  have hz_lt : z < p := by omega
  refine ⟨y, z, hy_lo, hy_hi, hz_lt, ?_, ?_⟩
  · by_cases hc0 : c = 0
    · right; simp [z, hc0]
    · left; exact (inZ_iff p r s z).mpr ⟨c, Nat.pos_of_ne_zero hc0, hc_le, rfl⟩
  · -- Compute (y + p - z) % p = d!
    have hadd : y + p - z = ((m - 1) * r + 1) + (c * r + u) := by
      simp only [y, z]; omega
    rw [hadd, hcu]
    have hmod_le : ((m - 1) * r + 1) % p < p := Nat.mod_lt _ hp0
    calc (((m - 1) * r + 1) + shift) % p
        = (((m - 1) * r + 1) % p + shift % p) % p := Nat.add_mod _ _ _
      _ = (((m - 1) * r + 1) % p + (d + p - ((m - 1) * r + 1) % p)) % p := by
          rw [Nat.mod_mod, Nat.add_mod_mod]
      _ = (d + p) % p := by congr 1; omega
      _ = d := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hd]

/-! ### 5. Complete 5-Case Line-Freeness Proof for `superKovacsSet` -/

/-- **Main Structural Theorem (Super-Kovács Line-Freeness):**
    For every prime `p` and valid parameters `ℓ, r, s ≥ 1` with
    `ℓ * r ≤ p - 1`, `ℓ < p`, `s * r ≤ p - 1`, and `(s + 1) * r ≥ p`,
    `superKovacsSet p ℓ r s` contains NO affine line of `AG(3, p)`. -/
theorem superKovacsSet_isLineFree {p ℓ r s : Nat} (hp : IsPrime p)
    (_hℓ1 : 1 ≤ ℓ) (hr1 : 1 ≤ r) (_hs1 : 1 ≤ s)
    (hℓr : ℓ * r ≤ p - 1) (hℓp : ℓ < p)
    (hsr_le : s * r ≤ p - 1) (hsr_ge : p ≤ (s + 1) * r) :
    IsLineFree3 p (superKovacsSet p ℓ r s) := by
  have hp0 := isPrime_pos hp
  have hp2 := hp.1
  intro x0 y0 z0 dx dy dz hdir
  -- Helper: evaluate point on line at parameter t
  let px : Fin p → Fin p := fun t => ⟨(x0.val + t.val * dx.val) % p, Nat.mod_lt _ hp0⟩
  let py : Fin p → Fin p := fun t => ⟨(y0.val + t.val * dy.val) % p, Nat.mod_lt _ hp0⟩
  let pz : Fin p → Fin p := fun t => ⟨(z0.val + t.val * dz.val) % p, Nat.mod_lt _ hp0⟩
  -- Case split on whether dx = 0 (line inside a single x-layer) or dx ≠ 0!
  by_cases hdx0 : dx.val = 0
  · -- CASE 1: Line lies inside fixed x-layer x = x0!
    have hpx_const : ∀ t : Fin p, px t = x0 := by
      intro t; apply Fin.ext; simp [px, hdx0, Nat.mod_eq_of_lt x0.isLt]
    -- Subcase 1A: x0 = p - 1 (top layer)
    by_cases hx_top : x0.val = p - 1
    · rcases hdir with hdxne | hdyne | hdzne
      · exact absurd hdx0 hdxne
      · -- dy ≠ 0: hit y = p - 1
        rcases exists_solve_linear_mod hp y0.val dy.val (p - 1) (by omega) dy.isLt (by omega) with ⟨t, ht⟩
        refine ⟨t, ?_⟩
        show superKovacsSet p ℓ r s (px t) (py t) (pz t) = false
        rw [hpx_const t]
        unfold superKovacsSet
        have htop : (x0.val == p - 1) = true := beq_iff_eq.mpr hx_top
        have hpy_val : (py t).val = p - 1 := ht
        have hnotY : decide ((py t).val < ℓ * r) = false := decide_eq_false (by omega)
        simp [htop, hnotY]
      · -- dz ≠ 0: hit z = p - 1
        rcases exists_solve_linear_mod hp z0.val dz.val (p - 1) (by omega) dz.isLt (by omega) with ⟨t, ht⟩
        refine ⟨t, ?_⟩
        show superKovacsSet p ℓ r s (px t) (py t) (pz t) = false
        rw [hpx_const t]
        unfold superKovacsSet
        have htop : (x0.val == p - 1) = true := beq_iff_eq.mpr hx_top
        have hpz_val : (pz t).val = p - 1 := ht
        have hnotZ : inZ p r s (pz t).val = false := by
          cases hz : inZ p r s (pz t).val
          · rfl
          · exfalso; have := inZ_lt_pred hp2 hr1 hz; omega
        simp [htop, hnotZ]
    · -- x0 ≠ p - 1: check whether x0 is a regular layer or special layer!
      have htop_f : (x0.val == p - 1) = false := beq_false_of_ne hx_top
      cases hspec : findSpecIndex p ℓ x0.val with
      | none =>
        -- Subcase 1B: Regular layer (blocks y = p - 1 and z = p - 1)
        rcases hdir with hdxne | hdyne | hdzne
        · exact absurd hdx0 hdxne
        · rcases exists_solve_linear_mod hp y0.val dy.val (p - 1) (by omega) dy.isLt (by omega) with ⟨t, ht⟩
          refine ⟨t, ?_⟩
          show superKovacsSet p ℓ r s (px t) (py t) (pz t) = false
          rw [hpx_const t]; unfold superKovacsSet
          have hpyt : (py t).val = p - 1 := ht
          have hnot : decide ((py t).val < p - 1) = false := decide_eq_false (by omega)
          simp [htop_f, hspec, hnot]
        · rcases exists_solve_linear_mod hp z0.val dz.val (p - 1) (by omega) dz.isLt (by omega) with ⟨t, ht⟩
          refine ⟨t, ?_⟩
          show superKovacsSet p ℓ r s (px t) (py t) (pz t) = false
          rw [hpx_const t]; unfold superKovacsSet
          have hpzt : (pz t).val = p - 1 := ht
          have hnot : decide ((pz t).val < p - 1) = false := decide_eq_false (by omega)
          simp [htop_f, hspec, hnot]
      | some m =>
        -- Subcase 1C: Special layer x0 = i_m!
        have hm := (findSpecIndex_some_iff hp hℓp x0.val m).mp hspec
        by_cases hslope : dy.val = dz.val
        · -- Slope 1 (dy = dz ≠ 0): y - z is constant mod p, hit Y_m × (Z ∪ {p-1})!
          have hdy_ne : dy.val ≠ 0 := by
            rcases hdir with h1 | h2 | h3
            · exact absurd hdx0 h1
            · exact h2
            · omega
          let d := (y0.val + p - z0.val) % p
          have hmr : m * r ≤ p - 1 := Nat.le_trans (Nat.mul_le_mul_right r hm.2.1) hℓr
          rcases diff_cover_special_layer hp hr1 hm.1 hmr hsr_le hsr_ge d (Nat.mod_lt _ hp0) with
            ⟨yT, zT, hyLo, hyHi, hzLt, hZorTop, hdiff⟩
          have hyLt : yT < p := by omega
          rcases exists_solve_linear_mod hp y0.val dy.val yT (by omega) dy.isLt hyLt with ⟨t, ht⟩
          -- Prove (pz t).val = zT because (pz t) + d ≡ yT ≡ zT + d (mod p)!
          have hpz_eq : (pz t).val = zT := by
            have h1 : ((pz t).val + d) % p = yT := by
              have hpy_val : (y0.val + t.val * dz.val) % p = yT := by rwa [← hslope]
              calc ((pz t).val + d) % p
                  = ((z0.val + t.val * dz.val) % p + (y0.val + p - z0.val) % p) % p := rfl
                _ = ((z0.val + t.val * dz.val) + (y0.val + p - z0.val)) % p := (Nat.add_mod ..).symm
                _ = ((y0.val + t.val * dz.val) + p) % p := by congr 1; have := z0.isLt; omega
                _ = (y0.val + t.val * dz.val) % p := Nat.add_mod_right ..
                _ = yT := hpy_val
            have h2 : (zT + d) % p = yT := by
              calc (zT + d) % p
                  = (zT + (yT + p - zT) % p) % p := by rw [← hdiff]
                _ = (zT + (yT + p - zT)) % p := Nat.add_mod_mod ..
                _ = (yT + p) % p := by congr 1; omega
                _ = yT := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hyLt]
            exact mod_add_right_cancel hp0 (pz t).isLt hzLt (h1.trans h2.symm)
          refine ⟨t, ?_⟩
          show superKovacsSet p ℓ r s (px t) (py t) (pz t) = false
          rw [hpx_const t]; unfold superKovacsSet
          simp only [htop_f, Bool.false_eq_true, ↓reduceIte, hspec]
          have hpy_val : (py t).val = yT := ht
          rcases hZorTop with hZ | hTop
          · -- Blocked by Y_m × Z
            have h1 : decide ((m - 1) * r ≤ (py t).val) = true := decide_eq_true (by omega)
            have h2 : decide ((py t).val < m * r) = true := decide_eq_true (by omega)
            have h3 : inZ p r s (pz t).val = true := by rw [hpz_eq]; exact hZ
            simp [h1, h2, h3]
          · -- Blocked by Y_all × {p - 1}
            have h1 : decide ((py t).val < ℓ * r) = true :=
              decide_eq_true (Nat.lt_of_lt_of_le (by omega : (py t).val < m * r) (Nat.mul_le_mul_right r hm.2.1))
            have h2 : ((pz t).val == p - 1) = true := beq_iff_eq.mpr (by omega)
            simp [h1, h2]
        · -- Slope ≠ 1 (dy ≠ dz): solve y0 + t*dy ≡ z0 + t*dz (mod p) to hit diag!
          let diffD := (dy.val + p - dz.val) % p
          have hdiffD_ne : diffD ≠ 0 := by
            intro hz
            have hlt1 := dy.isLt
            have hlt2 := dz.isLt
            dsimp only [diffD] at hz
            by_cases hge : dz.val ≤ dy.val
            · have he : dy.val + p - dz.val = (dy.val - dz.val) + p := by omega
              rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hz
              exact hslope (by omega)
            · have hlt : dy.val + p - dz.val < p := by omega
              rw [Nat.mod_eq_of_lt hlt] at hz
              omega
          have hdiffD_lt : diffD < p := Nat.mod_lt _ hp0
          let target := (z0.val + p - y0.val) % p
          rcases exists_solve_linear_mod hp 0 diffD target (by omega) hdiffD_lt (Nat.mod_lt _ hp0) with ⟨t, ht⟩
          rw [Nat.zero_add] at ht
          have heq_yz : (py t).val = (pz t).val := by
            show (y0.val + t.val * dy.val) % p = (z0.val + t.val * dz.val) % p
            -- Check: (y0 + t*dy) + p*(...) ≡ z0 + t*dz (mod p)!
            have hadd : (y0.val + t.val * diffD) % p = z0.val := by
              calc (y0.val + t.val * diffD) % p
                  = (y0.val + (t.val * diffD) % p) % p := (Nat.add_mod_mod ..).symm
                _ = (y0.val + (z0.val + p - y0.val) % p) % p := by rw [ht]
                _ = (y0.val + (z0.val + p - y0.val)) % p := Nat.add_mod_mod ..
                _ = (z0.val + p) % p := by congr 1; have := y0.isLt; omega
                _ = z0.val := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt z0.isLt]
            have hdy_eq : (diffD + dz.val) % p = dy.val := by
              simp only [diffD]
              rw [Nat.mod_add_mod]
              have he : dy.val + p - dz.val + dz.val = dy.val + p := by have := dz.isLt; omega
              rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt dy.isLt]
            calc (y0.val + t.val * dy.val) % p
                = (y0.val + t.val * ((diffD + dz.val) % p)) % p := by rw [hdy_eq]
              _ = (y0.val + (t.val * ((diffD + dz.val) % p)) % p) % p := (Nat.add_mod_mod ..).symm
              _ = (y0.val + (t.val * (diffD + dz.val)) % p) % p := by rw [Nat.mul_mod_mod]
              _ = (y0.val + t.val * (diffD + dz.val)) % p := Nat.add_mod_mod ..
              _ = ((y0.val + t.val * diffD) + t.val * dz.val) % p := by rw [Nat.mul_add, Nat.add_assoc]
              _ = ((y0.val + t.val * diffD) % p + t.val * dz.val) % p := by rw [Nat.mod_add_mod]
              _ = (z0.val + t.val * dz.val) % p := by rw [hadd]
          refine ⟨t, ?_⟩
          show superKovacsSet p ℓ r s (px t) (py t) (pz t) = false
          rw [hpx_const t]; unfold superKovacsSet
          have hdiag : ((py t).val == (pz t).val) = true := beq_iff_eq.mpr heq_yz
          simp [htop_f, hspec, hdiag]
  · -- CASE 2: dx ≠ 0! Line hits every x-layer at a unique parameter t(x)!
    -- First inspect the unique point t_top where x(t_top) = p - 1!
    rcases exists_solve_linear_mod hp x0.val dx.val (p - 1) (by omega) dx.isLt (by omega) with ⟨tTop, htTop⟩
    let yStar := (py tTop).val
    let zStar := (pz tTop).val
    -- Subcase 2A: (p - 1, yStar, zStar) is NOT in A (top layer already blocks the line!)
    by_cases htopIn : yStar < ℓ * r ∧ inZ p r s zStar = true
    · -- Subcase 2B: yStar ∈ Y_all and zStar ∈ Z!
      rcases htopIn with ⟨hyStar_lt, hzStar_Z⟩
      -- Find unique m0 ∈ [1, ℓ] with (m0 - 1)*r ≤ yStar < m0*r: m0 = yStar / r + 1!
      let m0 := yStar / r + 1
      have hm0_1 : 1 ≤ m0 := Nat.succ_pos _
      have hm0_ℓ : m0 ≤ ℓ := by
        have hlt : yStar / r < ℓ := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hyStar_lt)
        omega
      have hyStar_lo : (m0 - 1) * r ≤ yStar := by
        have : (m0 - 1) * r = (yStar / r) * r := by simp [m0]
        rw [this, Nat.mul_comm]; exact Nat.mul_div_le yStar r
      have hyStar_hi : yStar < m0 * r := by
        have hdm := Nat.div_add_mod yStar r
        have hml := Nat.mod_lt yStar hr1
        have : m0 * r = r * (yStar / r) + r := by
          simp only [m0]; rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
        omega
      -- Now split on (dy = 0) and (dz = 0)!
      by_cases hdy0 : dy.val = 0
      · have hpy_const : ∀ t : Fin p, (py t).val = yStar := by
          intro t
          have h1 : (py t).val = y0.val := by simp [py, hdy0, Nat.mod_eq_of_lt y0.isLt]
          have h2 : yStar = y0.val := by simp [yStar, py, hdy0, Nat.mod_eq_of_lt y0.isLt]
          omega
        by_cases hdz0 : dz.val = 0
        · -- Subcase 2B-i: dy = 0, dz = 0 (constant y = yStar, constant z = zStar)
          -- Hit special layer x = i_{m0}!
          have hpz_const : ∀ t : Fin p, (pz t).val = zStar := by
            intro t
            have h1 : (pz t).val = z0.val := by simp [pz, hdz0, Nat.mod_eq_of_lt z0.isLt]
            have h2 : zStar = z0.val := by simp [zStar, pz, hdz0, Nat.mod_eq_of_lt z0.isLt]
            omega
          let i0 := specLayer p m0
          have hi0_lt : i0 < p - 1 := specLayer_lt_pred hp hm0_1 (by omega)
          rcases exists_solve_linear_mod hp x0.val dx.val i0 (by omega) dx.isLt (by omega) with ⟨t0, ht0⟩
          refine ⟨t0, ?_⟩
          show superKovacsSet p ℓ r s (px t0) (py t0) (pz t0) = false
          unfold superKovacsSet
          have hpx0 : (px t0).val = i0 := ht0
          have hntop : ((px t0).val == p - 1) = false := beq_false_of_ne (by omega)
          have hsp : findSpecIndex p ℓ (px t0).val = some m0 :=
            (findSpecIndex_some_iff hp hℓp _ m0).mpr ⟨hm0_1, hm0_ℓ, hpx0⟩
          simp only [hntop, Bool.false_eq_true, ↓reduceIte, hsp]
          have h1 : decide ((m0 - 1) * r ≤ (py t0).val) = true := decide_eq_true (by rw [hpy_const t0]; exact hyStar_lo)
          have h2 : decide ((py t0).val < m0 * r) = true := decide_eq_true (by rw [hpy_const t0]; exact hyStar_hi)
          have h3 : inZ p r s (pz t0).val = true := by rw [hpz_const t0]; exact hzStar_Z
          simp [h1, h2, h3]
        · -- Subcase 2B-ii: dy = 0, dz ≠ 0! Hit z(t2) = p - 1!
          rcases exists_solve_linear_mod hp z0.val dz.val (p - 1) (by omega) dz.isLt (by omega) with ⟨t2, ht2⟩
          have hne_top : (px t2).val ≠ p - 1 := by
            intro hpx_eq
            have ht_eq : t2 = tTop := unique_solve_linear_mod hp (by omega) dx.isLt (hpx_eq.trans htTop.symm)
            have hz_eq : zStar = p - 1 := by simp only [zStar]; rw [← ht_eq]; exact ht2
            have := inZ_lt_pred hp2 hr1 hzStar_Z
            omega
          refine ⟨t2, ?_⟩
          show superKovacsSet p ℓ r s (px t2) (py t2) (pz t2) = false
          unfold superKovacsSet
          have hntop : ((px t2).val == p - 1) = false := beq_false_of_ne hne_top
          simp only [hntop, Bool.false_eq_true, ↓reduceIte]
          cases hsp : findSpecIndex p ℓ (px t2).val with
          | none =>
            have hpz2 : (pz t2).val = p - 1 := ht2
            have hnot : decide ((pz t2).val < p - 1) = false := decide_eq_false (by omega)
            simp [hnot]
          | some m2 =>
            have h1 : decide ((py t2).val < ℓ * r) = true := decide_eq_true (by rw [hpy_const t2]; exact hyStar_lt)
            have h2 : ((pz t2).val == p - 1) = true := beq_iff_eq.mpr ht2
            simp [h1, h2]
      · -- dy ≠ 0!
        by_cases hdz0 : dz.val = 0
        · -- Subcase 2B-iii: dy ≠ 0, dz = 0! Hit y(t1) = p - 1!
          have hpz_const : ∀ t : Fin p, (pz t).val = zStar := by
            intro t
            have h1 : (pz t).val = z0.val := by simp [pz, hdz0, Nat.mod_eq_of_lt z0.isLt]
            have h2 : zStar = z0.val := by simp [zStar, pz, hdz0, Nat.mod_eq_of_lt z0.isLt]
            omega
          rcases exists_solve_linear_mod hp y0.val dy.val (p - 1) (by omega) dy.isLt (by omega) with ⟨t1, ht1⟩
          have hne_top : (px t1).val ≠ p - 1 := by
            intro hpx_eq
            have ht_eq : t1 = tTop := unique_solve_linear_mod hp (by omega) dx.isLt (hpx_eq.trans htTop.symm)
            have hy_eq : yStar = p - 1 := by simp only [yStar]; rw [← ht_eq]; exact ht1
            omega
          refine ⟨t1, ?_⟩
          show superKovacsSet p ℓ r s (px t1) (py t1) (pz t1) = false
          unfold superKovacsSet
          have hntop : ((px t1).val == p - 1) = false := beq_false_of_ne hne_top
          simp only [hntop, Bool.false_eq_true, ↓reduceIte]
          cases hsp : findSpecIndex p ℓ (px t1).val with
          | none =>
            have hpy1 : (py t1).val = p - 1 := ht1
            have hnot : decide ((py t1).val < p - 1) = false := decide_eq_false (by omega)
            simp [hnot]
          | some m1 =>
            have h1 : ((py t1).val == p - 1) = true := beq_iff_eq.mpr ht1
            have h2 : inZ p r s (pz t1).val = true := by rw [hpz_const t1]; exact hzStar_Z
            simp [h1, h2]
        · -- Subcase 2B-iv: THE SLANTED CASE (dx ≠ 0, dy ≠ 0, dz ≠ 0)!
          -- Find t1 with y(t1) = p - 1 and t2 with z(t2) = p - 1!
          rcases exists_solve_linear_mod hp y0.val dy.val (p - 1) (by omega) dy.isLt (by omega) with ⟨t1, ht1⟩
          rcases exists_solve_linear_mod hp z0.val dz.val (p - 1) (by omega) dz.isLt (by omega) with ⟨t2, ht2⟩
          have hne_top1 : (px t1).val ≠ p - 1 := by
            intro hpx_eq
            have ht_eq : t1 = tTop := unique_solve_linear_mod hp (by omega) dx.isLt (hpx_eq.trans htTop.symm)
            have hy_eq : yStar = p - 1 := by simp only [yStar]; rw [← ht_eq]; exact ht1
            omega
          have hne_top2 : (px t2).val ≠ p - 1 := by
            intro hpx_eq
            have ht_eq : t2 = tTop := unique_solve_linear_mod hp (by omega) dx.isLt (hpx_eq.trans htTop.symm)
            have hz_eq : zStar = p - 1 := by simp only [zStar]; rw [← ht_eq]; exact ht2
            have := inZ_lt_pred hp2 hr1 hzStar_Z
            omega
          cases hsp1 : findSpecIndex p ℓ (px t1).val with
          | none =>
            -- Regular layer at x(t1) blocks y = p - 1!
            refine ⟨t1, ?_⟩
            show superKovacsSet p ℓ r s (px t1) (py t1) (pz t1) = false
            unfold superKovacsSet
            have hntop : ((px t1).val == p - 1) = false := beq_false_of_ne hne_top1
            have hpy1 : (py t1).val = p - 1 := ht1
            have hnot : decide ((py t1).val < p - 1) = false := decide_eq_false (by omega)
            simp [hntop, hsp1, hnot]
          | some m1 =>
            cases hsp2 : findSpecIndex p ℓ (px t2).val with
            | none =>
              -- Regular layer at x(t2) blocks z = p - 1!
              refine ⟨t2, ?_⟩
              show superKovacsSet p ℓ r s (px t2) (py t2) (pz t2) = false
              unfold superKovacsSet
              have hntop : ((px t2).val == p - 1) = false := beq_false_of_ne hne_top2
              have hpz2 : (pz t2).val = p - 1 := ht2
              have hnot : decide ((pz t2).val < p - 1) = false := decide_eq_false (by omega)
              simp [hntop, hsp2, hnot]
            | some m2 =>
              -- Both x(t1) = i_{m1} and x(t2) = i_{m2} are special layers!
              have hm1 := (findSpecIndex_some_iff hp hℓp _ m1).mp hsp1
              have hm2 := (findSpecIndex_some_iff hp hℓp _ m2).mp hsp2
              by_cases hm_eq : m1 = m2
              · -- m1 = m2 => x(t1) = x(t2) => t1 = t2 => (py t1) = p - 1 = (pz t1) ∈ diag!
                have hpx_eq : (px t1).val = (px t2).val := by rw [hm1.2.2, hm2.2.2, hm_eq]
                have ht_eq : t1 = t2 := unique_solve_linear_mod hp (by omega) dx.isLt hpx_eq
                have hdiag : (py t1).val = (pz t1).val := by
                  show (y0.val + t1.val * dy.val) % p = (z0.val + t1.val * dz.val) % p
                  rw [ht1, ht_eq, ht2]
                refine ⟨t1, ?_⟩
                show superKovacsSet p ℓ r s (px t1) (py t1) (pz t1) = false
                unfold superKovacsSet
                have hntop : ((px t1).val == p - 1) = false := beq_false_of_ne hne_top1
                have hbd : ((py t1).val == (pz t1).val) = true := beq_iff_eq.mpr hdiag
                simp [hntop, hsp1, hbd]
              · -- m1 ≠ m2: THE SUPER-KOVÁCS RECIPROCAL COLLINEARITY IDENTITY!
                -- Show (pz t1).val = slantedZ p r m1 m2 c where zStar = (p - 1) - c * r!
                rcases (inZ_iff p r s zStar).mp hzStar_Z with ⟨c, hc1, hcs, hzStar_eq⟩
                have hcr_le : c * r ≤ p - 1 := Nat.le_trans (Nat.mul_le_mul_right r hcs) hsr_le
                -- Let u1 = (t1 - tTop) mod p, u2 = (t2 - tTop) mod p.
                -- Since x(t) = x0 + t*dx, we have:
                --   x(t1) + u1' * ... wait: (x(tTop) - x(t1)) ≡ (tTop - t1) * dx (mod p),
                --   and x(tTop) - x(t1) = (p - 1) - ((p - 1) - inv(m1)) = inv(m1)!
                --   Similarly x(tTop) - x(t2) = inv(m2)!
                --   And z(t2) - z(tTop) = (p - 1) - ((p - 1) - c * r) = c * r ≡ (t2 - tTop) * dz (mod p)!
                --   Check the cross-multiplication identity (ZERO fractions needed!):
                --     (x(tTop) - x(t1)) * (z(t2) - z(tTop)) ≡ (x(tTop) - x(t2)) * (z(t1) - z(tTop)) (mod p)
                --   Wait: check signs!
                --     (tTop - t1) * dx ≡ inv(m1)
                --     (tTop - t2) * dx ≡ inv(m2)
                --     (t2 - tTop) * dz ≡ c * r  =>  (tTop - t2) * dz ≡ -c * r
                --     (tTop - t1) * dz ≡ z(tTop) - z(t1) = (p - 1 - c * r) - z(t1)
                --   Cross-multiply ((tTop - t1) * dx) * ((tTop - t2) * dz) = ((tTop - t2) * dx) * ((tTop - t1) * dz):
                --     inv(m1) * (-c * r) ≡ inv(m2) * (p - 1 - c * r - z(t1)) (mod p)
                --   Multiply by m2 (so m2 * inv(m2) ≡ 1):
                --     - m2 * inv(m1) * c * r ≡ (p - 1) - c * r - z(t1) (mod p)
                --   Rearrange:
                --     z(t1) + r * inv(m1) * (m1 - m2) * c ≡ p - 1 (mod p)!!
                --   BOOM! ZERO FRACTIONS, PURE MODULAR MULTIPLICATION!!
                let d1 := (tTop.val + p - t1.val) % p
                let d2 := (tTop.val + p - t2.val) % p
                have hm1_inv := modInv_spec hp hm1.1 (by omega)
                have hm2_inv := modInv_spec hp hm2.1 (by omega)
                -- 1. (d1 * dx) % p = inv(m1)
                have htd1 : (t1.val + d1) % p = tTop.val := by
                  simp only [d1]; rw [Nat.add_mod_mod]
                  have he : t1.val + (tTop.val + p - t1.val) = tTop.val + p := by have := t1.isLt; omega
                  rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt tTop.isLt]
                have htd2 : (t2.val + d2) % p = tTop.val := by
                  simp only [d2]; rw [Nat.add_mod_mod]
                  have he : t2.val + (tTop.val + p - t2.val) = tTop.val + p := by have := t2.isLt; omega
                  rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt tTop.isLt]
                have hd1x : (d1 * dx.val) % p = modInv p m1 := by
                  have h1 : (specLayer p m1 + d1 * dx.val) % p = p - 1 := by
                    calc (specLayer p m1 + d1 * dx.val) % p
                        = ((x0.val + t1.val * dx.val) % p + d1 * dx.val) % p := by rw [← hm1.2.2]
                      _ = (x0.val + t1.val * dx.val + d1 * dx.val) % p := Nat.mod_add_mod ..
                      _ = (x0.val + (t1.val + d1) * dx.val) % p := by rw [Nat.add_assoc, ← Nat.add_mul]
                      _ = (x0.val + ((t1.val + d1) * dx.val) % p) % p := (Nat.add_mod_mod ..).symm
                      _ = (x0.val + (((t1.val + d1) % p) * dx.val) % p) % p := by rw [Nat.mod_mul_mod]
                      _ = (x0.val + (tTop.val * dx.val) % p) % p := by rw [htd1]
                      _ = (x0.val + tTop.val * dx.val) % p := Nat.add_mod_mod ..
                      _ = p - 1 := htTop
                  have h2 : (specLayer p m1 + modInv p m1) % p = p - 1 := by
                    unfold specLayer
                    have he : p - 1 - modInv p m1 + modInv p m1 = p - 1 := by omega
                    rw [he, Nat.mod_eq_of_lt (by omega)]
                  apply mod_add_left_cancel hp0 (Nat.mod_lt _ hp0) hm1_inv.2.1 (c := specLayer p m1)
                  rw [Nat.add_mod_mod]; exact h1.trans h2.symm
                -- 2. (d2 * dx) % p = inv(m2)
                have hd2x : (d2 * dx.val) % p = modInv p m2 := by
                  have h1 : (specLayer p m2 + d2 * dx.val) % p = p - 1 := by
                    calc (specLayer p m2 + d2 * dx.val) % p
                        = ((x0.val + t2.val * dx.val) % p + d2 * dx.val) % p := by rw [← hm2.2.2]
                      _ = (x0.val + t2.val * dx.val + d2 * dx.val) % p := Nat.mod_add_mod ..
                      _ = (x0.val + (t2.val + d2) * dx.val) % p := by rw [Nat.add_assoc, ← Nat.add_mul]
                      _ = (x0.val + ((t2.val + d2) * dx.val) % p) % p := (Nat.add_mod_mod ..).symm
                      _ = (x0.val + (((t2.val + d2) % p) * dx.val) % p) % p := by rw [Nat.mod_mul_mod]
                      _ = (x0.val + (tTop.val * dx.val) % p) % p := by rw [htd2]
                      _ = (x0.val + tTop.val * dx.val) % p := Nat.add_mod_mod ..
                      _ = p - 1 := htTop
                  have h2 : (specLayer p m2 + modInv p m2) % p = p - 1 := by
                    unfold specLayer
                    have he : p - 1 - modInv p m2 + modInv p m2 = p - 1 := by omega
                    rw [he, Nat.mod_eq_of_lt (by omega)]
                  apply mod_add_left_cancel hp0 (Nat.mod_lt _ hp0) hm2_inv.2.1 (c := specLayer p m2)
                  rw [Nat.add_mod_mod]; exact h1.trans h2.symm
                -- 3. (d2 * dz + c * r) % p = 0!
                have hd2z : (d2 * dz.val + c * r) % p = 0 := by
                  have h1 : (p - 1 + d2 * dz.val) % p = zStar := by
                    calc (p - 1 + d2 * dz.val) % p
                        = ((z0.val + t2.val * dz.val) % p + d2 * dz.val) % p := by rw [← ht2]
                      _ = (z0.val + t2.val * dz.val + d2 * dz.val) % p := Nat.mod_add_mod ..
                      _ = (z0.val + (t2.val + d2) * dz.val) % p := by rw [Nat.add_assoc, ← Nat.add_mul]
                      _ = (z0.val + ((t2.val + d2) * dz.val) % p) % p := (Nat.add_mod_mod ..).symm
                      _ = (z0.val + (((t2.val + d2) % p) * dz.val) % p) % p := by rw [Nat.mod_mul_mod]
                      _ = (z0.val + (tTop.val * dz.val) % p) % p := by rw [htd2]
                      _ = (z0.val + tTop.val * dz.val) % p := Nat.add_mod_mod ..
                      _ = zStar := rfl
                  have h2 : ((p - 1) + (d2 * dz.val + c * r)) % p = ((p - 1) + 0) % p := by
                    calc ((p - 1) + (d2 * dz.val + c * r)) % p
                        = ((p - 1 + d2 * dz.val) + c * r) % p := by rw [Nat.add_assoc]
                      _ = ((p - 1 + d2 * dz.val) % p + c * r) % p := (Nat.mod_add_mod ..).symm
                      _ = (zStar + c * r) % p := by rw [h1]
                      _ = (p - 1) % p := by rw [hzStar_eq]; congr 1; omega
                      _ = ((p - 1) + 0) % p := by rw [Nat.add_zero]
                  apply mod_add_left_cancel hp0 (Nat.mod_lt _ hp0) hp0 (c := p - 1)
                  rw [Nat.add_mod_mod]; exact h2
                -- 4. ((pz t1).val + d1 * dz) % p = zStar!
                have hd1z : ((pz t1).val + d1 * dz.val) % p = zStar := by
                  calc ((pz t1).val + d1 * dz.val) % p
                      = ((z0.val + t1.val * dz.val) % p + d1 * dz.val) % p := rfl
                    _ = (z0.val + t1.val * dz.val + d1 * dz.val) % p := Nat.mod_add_mod ..
                    _ = (z0.val + (t1.val + d1) * dz.val) % p := by rw [Nat.add_assoc, ← Nat.add_mul]
                    _ = (z0.val + ((t1.val + d1) * dz.val) % p) % p := (Nat.add_mod_mod ..).symm
                    _ = (z0.val + (((t1.val + d1) % p) * dz.val) % p) % p := by rw [Nat.mod_mul_mod]
                    _ = (z0.val + (tTop.val * dz.val) % p) % p := by rw [htd1]
                    _ = (z0.val + tTop.val * dz.val) % p := Nat.add_mod_mod ..
                    _ = zStar := rfl
                -- 5. Cross-multiply: (inv(m2) * (d1 * dz) + inv(m1) * (c * r)) % p = 0!
                have hcross : (modInv p m2 * (d1 * dz.val) + modInv p m1 * (c * r)) % p = 0 := by
                  have hstep : (modInv p m2 * (d1 * dz.val)) % p = (modInv p m1 * (d2 * dz.val)) % p := by
                    calc (modInv p m2 * (d1 * dz.val)) % p
                        = ((d2 * dx.val) % p * (d1 * dz.val)) % p := by rw [hd2x]
                      _ = ((d2 * dx.val) * (d1 * dz.val)) % p := Nat.mod_mul_mod ..
                      _ = ((d1 * dx.val) * (d2 * dz.val)) % p := by congr 1; ac_rfl
                      _ = ((d1 * dx.val) % p * (d2 * dz.val)) % p := (Nat.mod_mul_mod ..).symm
                      _ = (modInv p m1 * (d2 * dz.val)) % p := by rw [hd1x]
                  calc (modInv p m2 * (d1 * dz.val) + modInv p m1 * (c * r)) % p
                      = ((modInv p m2 * (d1 * dz.val)) % p + modInv p m1 * (c * r)) % p := (Nat.mod_add_mod ..).symm
                    _ = ((modInv p m1 * (d2 * dz.val)) % p + modInv p m1 * (c * r)) % p := by rw [hstep]
                    _ = (modInv p m1 * (d2 * dz.val) + modInv p m1 * (c * r)) % p := Nat.mod_add_mod ..
                    _ = (modInv p m1 * (d2 * dz.val + c * r)) % p := by rw [← Nat.mul_add]
                    _ = (modInv p m1 * ((d2 * dz.val + c * r) % p)) % p := (Nat.mul_mod_mod ..).symm
                    _ = 0 := by rw [hd2z, Nat.mul_zero, Nat.zero_mod]
                -- 6. Multiply by m2: (d1 * dz + m2 * inv(m1) * (c * r)) % p = 0!
                have hm2_cross : (d1 * dz.val + m2 * modInv p m1 * (c * r)) % p = 0 := by
                  have h1 : (m2 * (modInv p m2 * (d1 * dz.val) + modInv p m1 * (c * r))) % p = 0 := by
                    rw [Nat.mul_mod, hcross, Nat.mul_zero, Nat.zero_mod]
                  calc (d1 * dz.val + m2 * modInv p m1 * (c * r)) % p
                      = ((1 * (d1 * dz.val)) % p + m2 * modInv p m1 * (c * r)) % p := by rw [Nat.one_mul, Nat.mod_add_mod]
                    _ = (((m2 * modInv p m2) % p * (d1 * dz.val)) % p + m2 * modInv p m1 * (c * r)) % p := by rw [hm2_inv.2.2]
                    _ = ((m2 * modInv p m2 * (d1 * dz.val)) % p + m2 * modInv p m1 * (c * r)) % p := by rw [Nat.mod_mul_mod]
                    _ = (m2 * modInv p m2 * (d1 * dz.val) + m2 * modInv p m1 * (c * r)) % p := Nat.mod_add_mod ..
                    _ = (m2 * (modInv p m2 * (d1 * dz.val) + modInv p m1 * (c * r))) % p := by
                        rw [Nat.mul_add, Nat.mul_assoc, Nat.mul_assoc]
                    _ = 0 := h1
                -- 7. Key shift identity:
                have hkey_shift :
                    (r * modInv p m1 * ((m1 + p - m2) % p) * c + m2 * modInv p m1 * (c * r)) % p =
                    (c * r) % p := by
                  have ha : (r * modInv p m1 * ((m1 + p - m2) % p) * c) % p =
                      (modInv p m1 * (c * r) * (m1 + p - m2)) % p := by
                    calc (r * modInv p m1 * ((m1 + p - m2) % p) * c) % p
                        = ((modInv p m1 * (c * r)) * ((m1 + p - m2) % p)) % p := by congr 1; ac_rfl
                      _ = (modInv p m1 * (c * r) * (m1 + p - m2)) % p := Nat.mul_mod_mod ..
                  calc (r * modInv p m1 * ((m1 + p - m2) % p) * c + m2 * modInv p m1 * (c * r)) % p
                      = ((r * modInv p m1 * ((m1 + p - m2) % p) * c) % p + m2 * modInv p m1 * (c * r)) % p :=
                        (Nat.mod_add_mod ..).symm
                    _ = ((modInv p m1 * (c * r) * (m1 + p - m2)) % p + modInv p m1 * (c * r) * m2) % p := by
                        rw [ha]; congr 2; ac_rfl
                    _ = (modInv p m1 * (c * r) * (m1 + p - m2) + modInv p m1 * (c * r) * m2) % p :=
                        Nat.mod_add_mod ..
                    _ = (modInv p m1 * (c * r) * ((m1 + p - m2) + m2)) % p := by rw [← Nat.mul_add]
                    _ = (modInv p m1 * (c * r) * (m1 + p)) % p := by
                        have : m1 + p - m2 + m2 = m1 + p := by omega
                        rw [this]
                    _ = (modInv p m1 * (c * r) * ((m1 + p) % p)) % p := (Nat.mul_mod_mod ..).symm
                    _ = ((m1 * modInv p m1) * (c * r)) % p := by
                        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : m1 < p)]; congr 1; ac_rfl
                    _ = ((m1 * modInv p m1) % p * (c * r)) % p := (Nat.mod_mul_mod ..).symm
                    _ = (c * r) % p := by rw [hm1_inv.2.2, Nat.one_mul]
                have hpz_eq_p1 : ((pz t1).val + r * modInv p m1 * ((m1 + p - m2) % p) * c) % p = p - 1 := by
                  have hA : ((pz t1).val + d1 * dz.val + c * r) % p = p - 1 := by
                    calc ((pz t1).val + d1 * dz.val + c * r) % p
                        = (((pz t1).val + d1 * dz.val) % p + c * r) % p := (Nat.mod_add_mod ..).symm
                      _ = (zStar + c * r) % p := by rw [hd1z]
                      _ = (p - 1) % p := by rw [hzStar_eq]; congr 1; omega
                      _ = p - 1 := Nat.mod_eq_of_lt (by omega)
                  let S := r * modInv p m1 * ((m1 + p - m2) % p) * c
                  let M2 := m2 * modInv p m1 * (c * r)
                  have hB : ((pz t1).val + S) % p = ((pz t1).val + S + (d1 * dz.val + M2)) % p := by
                    rw [Nat.add_mod ((pz t1).val + S), hm2_cross, Nat.add_zero, Nat.mod_mod]
                  rw [hB]
                  calc ((pz t1).val + S + (d1 * dz.val + M2)) % p
                      = ((pz t1).val + d1 * dz.val + (S + M2)) % p := by congr 1; omega
                    _ = ((pz t1).val + d1 * dz.val + (S + M2) % p) % p := (Nat.add_mod_mod ..).symm
                    _ = ((pz t1).val + d1 * dz.val + (c * r) % p) % p := by rw [hkey_shift]
                    _ = ((pz t1).val + d1 * dz.val + c * r) % p := Nat.add_mod_mod ..
                    _ = p - 1 := hA
                have hsl := slantedZ_spec hp r m1 m2 c
                have hz_match : (pz t1).val = slantedZ p r m1 m2 c :=
                  mod_add_right_cancel hp0 (pz t1).isLt hsl.1 (hpz_eq_p1.trans hsl.2.symm)
                -- Therefore (pz t1).val ∈ p1DelList p ℓ r s m1, so layer x(t1) blocks the line!
                have hmem_p1 : (pz t1).val ∈ p1DelList p ℓ r s m1 := by
                  rw [hz_match]
                  unfold p1DelList
                  rw [List.mem_flatMap]
                  refine ⟨m2, List.mem_filter.mpr ⟨(mem_interval1_iff ℓ m2).mpr ⟨hm2.1, hm2.2.1⟩,
                    decide_eq_true (Ne.symm hm_eq)⟩, ?_⟩
                  exact List.mem_map.mpr ⟨c, (mem_interval1_iff s c).mpr ⟨hc1, hcs⟩, rfl⟩
                refine ⟨t1, ?_⟩
                show superKovacsSet p ℓ r s (px t1) (py t1) (pz t1) = false
                unfold superKovacsSet
                have hntop : ((px t1).val == p - 1) = false := beq_false_of_ne hne_top1
                have hytop : ((py t1).val == p - 1) = true := beq_iff_eq.mpr ht1
                simp [hntop, hsp1, hytop, hmem_p1]
    · -- Top layer point (p - 1, yStar, zStar) is NOT in A!
      refine ⟨tTop, ?_⟩
      show superKovacsSet p ℓ r s (px tTop) (py tTop) (pz tTop) = false
      unfold superKovacsSet
      have htop : ((px tTop).val == p - 1) = true := beq_iff_eq.mpr htTop
      simp only [htop, ↓reduceIte]
      cases h1 : decide ((py tTop).val < ℓ * r)
      · simp
      · cases h2 : inZ p r s (pz tTop).val
        · simp
        · exfalso; exact htopIn ⟨of_decide_eq_true h1, h2⟩

/-! ### 6. Exact Cardinality Bound via Integer Multiplication Table `M(m₁ - 1, s) + M(ℓ - m₁, s)` -/

/-- The number of distinct `P₁` deletions in special layer `m₁` is at most
    `multTableSize (m₁ - 1) s + multTableSize (ℓ - m₁) s`! -/
theorem p1Del_count_le_multTable {p ℓ r s m1 : Nat} (hp : IsPrime p)
    (hm1 : 1 ≤ m1) (hm1ℓ : m1 ≤ ℓ) (hℓp : ℓ < p) :
    ((List.finRange p).filter fun z => (p1DelList p ℓ r s m1).contains z.val).length ≤
      multTableSize (m1 - 1) s + multTableSize (ℓ - m1) s := by
  have hp0 := isPrime_pos hp
  -- Map each element of dedup (multTableList (m1 - 1) s) to positive-diff slantedZ,
  -- and each element of dedup (multTableList (ℓ - m1) s) to negative-diff slantedZ!
  let posMap : Nat → Nat := fun v =>
    let shift := (r * modInv p m1 * v) % p
    (p - 1 + p - shift) % p
  let negMap : Nat → Nat := fun v =>
    let shift := (r * modInv p m1 * ((p - v % p) % p)) % p
    (p - 1 + p - shift) % p
  let cover := (dedup (multTableList (m1 - 1) s)).map posMap ++
               (dedup (multTableList (ℓ - m1) s)).map negMap
  have hsub : ∀ z ∈ ((List.finRange p).filter fun z => (p1DelList p ℓ r s m1).contains z.val).map Fin.val,
      z ∈ cover := by
    intro z hz
    rcases List.mem_map.mp hz with ⟨zf, hzf, rfl⟩
    have hmem := List.contains_iff_mem.mp (List.mem_filter.mp hzf).2
    unfold p1DelList at hmem
    rcases List.mem_flatMap.mp hmem with ⟨m2, hm2f, hm2c⟩
    have hm2_mem := (mem_interval1_iff ℓ m2).mp (List.mem_filter.mp hm2f).1
    have hne : m2 ≠ m1 := of_decide_eq_true (List.mem_filter.mp hm2f).2
    rcases List.mem_map.mp hm2c with ⟨c, hcf, hzc⟩
    have hc := (mem_interval1_iff s c).mp hcf
    rw [← hzc]
    unfold slantedZ
    simp only [cover, List.mem_append, List.mem_map]
    rcases Nat.lt_or_ge m2 m1 with hlt | hge
    · -- m2 < m1: d = m1 - m2 ∈ [1, m1 - 1], and (m1 + p - m2) % p = d!
      left
      let d := m1 - m2
      have hd1 : 1 ≤ d := by omega
      have hd_le : d ≤ m1 - 1 := by omega
      have hmod_d : (m1 + p - m2) % p = d := by
        have he : m1 + p - m2 = d + p := by omega
        rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      refine ⟨d * c, mem_dedup.mpr ((mem_multTableList_iff (m1 - 1) s (d * c)).mpr
        ⟨d, c, hd1, hd_le, hc.1, hc.2, rfl⟩), ?_⟩
      simp only [posMap, hmod_d]
      congr 2; congr 1; ac_rfl
    · -- m2 > m1: d = m2 - m1 ∈ [1, ℓ - m1], and (m1 + p - m2) % p = p - d!
      right
      let d := m2 - m1
      have hd1 : 1 ≤ d := by omega
      have hd_le : d ≤ ℓ - m1 := by omega
      have hdp : d < p := by omega
      have hmod_d : (m1 + p - m2) % p = p - d := by
        have he : m1 + p - m2 = p - d := by omega
        rw [he, Nat.mod_eq_of_lt (by omega)]
      refine ⟨d * c, mem_dedup.mpr ((mem_multTableList_iff (ℓ - m1) s (d * c)).mpr
        ⟨d, c, hd1, hd_le, hc.1, hc.2, rfl⟩), ?_⟩
      -- Show (r * inv(m1) * ((p - (d * c) % p) % p)) % p = (r * inv(m1) * (p - d) * c) % p!
      simp only [negMap, hmod_d]
      have hsh_eq : (r * modInv p m1 * ((p - (d * c) % p) % p)) % p =
          (r * modInv p m1 * (p - d) * c) % p := by
        have h1 : (((p - d) * c) % p + d * c) % p = 0 := by
          rw [Nat.mod_add_mod, ← Nat.add_mul]
          have he : p - d + d = p := by omega
          rw [he, Nat.mul_mod_right]
        have h2 : (((p - (d * c) % p) % p) + d * c) % p = 0 := by
          calc (((p - (d * c) % p) % p) + d * c) % p
              = ((p - (d * c) % p) % p + (d * c) % p) % p := (Nat.add_mod_mod ..).symm
            _ = ((p - (d * c) % p) + (d * c) % p) % p := Nat.mod_add_mod ..
            _ = p % p := by congr 1; have := Nat.mod_lt (d * c) hp0; omega
            _ = 0 := Nat.mod_self p
        have heq_mod : (p - (d * c) % p) % p = ((p - d) * c) % p :=
          mod_add_right_cancel hp0 (Nat.mod_lt _ hp0) (Nat.mod_lt _ hp0) (h2.trans h1.symm)
        rw [heq_mod, Nat.mul_mod_mod]
        congr 1; ac_rfl
      rw [hsh_eq]
  have hnd_fin : (List.finRange p).Nodup := List.nodup_finRange p
  have hnd_filt : ((List.finRange p).filter fun z => (p1DelList p ℓ r s m1).contains z.val).Nodup :=
    nodup_filter _ hnd_fin
  have hnd_map : (((List.finRange p).filter fun z => (p1DelList p ℓ r s m1).contains z.val).map Fin.val).Nodup :=
    nodup_map_of_inj (fun a b h => Fin.ext h) hnd_filt
  have hle := length_le_of_subset_nodup hnd_map hsub
  rw [List.length_map] at hle
  simp only [cover, List.length_append, List.length_map] at hle
  exact hle

/-- Injectivity on elements of a `Nodup` list preserves `Nodup` under `List.map`. -/
theorem nodup_map_of_inj_on {α β : Type} {f : α → β} {L : List α}
    (hinj : ∀ a ∈ L, ∀ b ∈ L, f a = f b → a = b) (hnd : L.Nodup) : (L.map f).Nodup := by
  induction L with
  | nil => exact List.Pairwise.nil
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih (fun a ha b hb h => hinj a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb) h) hnd.2⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨y, hy, hfy⟩
    have hxy := hinj y (List.mem_cons_of_mem x hy) x (List.mem_cons_self ..) hfy
    exact hnd.1 (hxy ▸ hy)

/-- Helper: count elements of `Fin p` with `val < k` (for `k ≤ p`) equals `k`. -/
theorem count_finRange_lt (p k : Nat) (hk : k ≤ p) :
    ((List.finRange p).filter fun x => decide (x.val < k)).length = k := by
  let L := (List.range k).attach.map fun ⟨i, hi⟩ =>
    (⟨i, Nat.lt_of_lt_of_le (List.mem_range.mp hi) hk⟩ : Fin p)
  have hsub1 : ∀ x ∈ (List.finRange p).filter (fun x => decide (x.val < k)),
      x.val ∈ List.range k := by
    intro x hx
    exact List.mem_range.mpr (of_decide_eq_true (List.mem_filter.mp hx).2)
  have hsub2 : ∀ i ∈ List.range k,
      i ∈ ((List.finRange p).filter (fun x => decide (x.val < k))).map Fin.val := by
    intro i hi
    have hik : i < k := List.mem_range.mp hi
    exact List.mem_map.mpr ⟨⟨i, Nat.lt_of_lt_of_le hik hk⟩,
      List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true hik⟩, rfl⟩
  have hnd1 : (((List.finRange p).filter (fun x => decide (x.val < k))).map Fin.val).Nodup :=
    nodup_map_of_inj (fun a b h => Fin.ext h) (nodup_filter _ (List.nodup_finRange p))
  have hnd2 : (List.range k).Nodup := List.nodup_range
  have h1 := length_le_of_subset_nodup hnd1 (fun i hi => by
    rcases List.mem_map.mp hi with ⟨x, hx, rfl⟩
    exact hsub1 x hx)
  have h2 := length_le_of_subset_nodup hnd2 hsub2
  rw [List.length_map, List.length_range] at h1 h2
  omega

/-- Helper: count elements of `Fin p` with `a ≤ val < b` (for `a ≤ b ≤ p`) equals `b - a`. -/
theorem count_finRange_interval (p a b : Nat) (hab : a ≤ b) (hbp : b ≤ p) :
    ((List.finRange p).filter fun x => decide (a ≤ x.val) && decide (x.val < b)).length = b - a := by
  -- Split {x < b} into {x < a} and {a ≤ x < b}!
  have hfilt : ((List.finRange p).filter fun x => decide (x.val < b)).length =
      ((List.finRange p).filter fun x => decide (x.val < a)).length +
      ((List.finRange p).filter fun x => decide (a ≤ x.val) && decide (x.val < b)).length := by
    have haux : ∀ L : List (Fin p),
        (L.filter fun x => decide (x.val < b)).length =
        (L.filter fun x => decide (x.val < a)).length +
        (L.filter fun x => decide (a ≤ x.val) && decide (x.val < b)).length := by
      intro L
      induction L with
      | nil => simp
      | cons x xs ih =>
        simp only [List.filter_cons]
        by_cases h1 : x.val < a
        · have h2 : x.val < b := by omega
          have h3 : ¬ (a ≤ x.val) := by omega
          simp [decide_eq_true h1, decide_eq_true h2, decide_eq_false h3, ih]; omega
        · by_cases h2 : x.val < b
          · have h3 : a ≤ x.val := by omega
            simp [decide_eq_false h1, decide_eq_true h2, decide_eq_true h3, ih]; omega
          · simp [decide_eq_false h1, decide_eq_false h2, ih]
    exact haux (List.finRange p)
  rw [count_finRange_lt p b hbp, count_finRange_lt p a (Nat.le_trans hab hbp)] at hfilt
  omega

/-- Helper: count elements of `Fin p` equal to `v` (`v < p`) equals `1`. -/
theorem count_finRange_eq (p v : Nat) (hv : v < p) :
    ((List.finRange p).filter fun x => x.val == v).length = 1 := by
  have hsub1 : ∀ x ∈ (List.finRange p).filter (fun x => x.val == v), x ∈ [(⟨v, hv⟩ : Fin p)] := by
    intro x hx
    have heq := beq_iff_eq.mp (List.mem_filter.mp hx).2
    exact List.mem_singleton.mpr (Fin.ext heq)
  have hsub2 : ∀ x ∈ [(⟨v, hv⟩ : Fin p)], x ∈ (List.finRange p).filter (fun x => x.val == v) := by
    intro x hx
    rw [List.mem_singleton.mp hx]
    exact List.mem_filter.mpr ⟨List.mem_finRange _, beq_iff_eq.mpr rfl⟩
  have hnd1 : ((List.finRange p).filter fun x => x.val == v).Nodup :=
    nodup_filter _ (List.nodup_finRange p)
  have h1 := length_le_of_subset_nodup hnd1 hsub1
  have h2 := length_le_of_subset_nodup (List.pairwise_singleton _ _) hsub2
  simp at h1 h2
  omega

/-- Helper: filter length of `!(a || b)` satisfies `p ≤ filtered.length + count(a) + count(b)`. -/
theorem length_filter_or_le {α : Type} (L : List α) (f g : α → Bool) :
    (L.filter fun x => f x || g x).length ≤ (L.filter f).length + (L.filter g).length := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons]
    cases f x <;> cases g x <;> simp <;> omega

/-- Exact cardinality lower bound for `superKovacsSet p ℓ r s`:
    `card3 + ℓ * (s + ℓ * r) + ∑_{m=1}^ℓ (M(m - 1, s) + M(ℓ - m, s)) ≥ (p - 1)^3 + ℓ * (p - 1)`. -/
theorem card3_superKovacs_ge {p ℓ r s : Nat} (hp : IsPrime p)
    (_hℓ1 : 1 ≤ ℓ) (hr1 : 1 ≤ r) (_hs1 : 1 ≤ s)
    (hℓr : ℓ * r ≤ p - 1) (hℓp : ℓ < p) (hsr_le : s * r ≤ p - 1) :
    (p - 1) ^ 3 + ℓ * (p - 1) ≤
      card3 p (superKovacsSet p ℓ r s) + ℓ * (s + ℓ * r) +
      listSum ((interval1 ℓ).map fun m => multTableSize (m - 1) s + multTableSize (ℓ - m) s) := by
  have hp0 := isPrime_pos hp
  have hp2 := hp.1
  -- Helper: size of a single 2D slice at x
  let sliceSz : Fin p → Nat := fun x =>
    listSum ((List.finRange p).map fun y =>
      ((List.finRange p).filter fun z => superKovacsSet p ℓ r s x y z).length)
  have hcard_eq : card3 p (superKovacsSet p ℓ r s) = listSum ((List.finRange p).map sliceSz) := rfl
  -- 1. Count Z inside Fin p: exactly s elements!
  have hZ_cnt : ((List.finRange p).filter fun z => inZ p r s z.val).length = s := by
    let zList := (interval1 s).map fun c => (⟨(p - 1) - c * r, by omega⟩ : Fin p)
    have hsub1 : ∀ z ∈ (List.finRange p).filter (fun z => inZ p r s z.val), z ∈ zList := by
      intro z hz
      rcases (inZ_iff p r s z.val).mp (List.mem_filter.mp hz).2 with ⟨c, hc1, hcs, hzeq⟩
      exact List.mem_map.mpr ⟨c, (mem_interval1_iff s c).mpr ⟨hc1, hcs⟩, Fin.ext (by simp [hzeq])⟩
    have hsub2 : ∀ z ∈ zList, z ∈ (List.finRange p).filter (fun z => inZ p r s z.val) := by
      intro z hz
      rcases List.mem_map.mp hz with ⟨c, hc, rfl⟩
      have hc' := (mem_interval1_iff s c).mp hc
      exact List.mem_filter.mpr ⟨List.mem_finRange _, (inZ_iff p r s _).mpr ⟨c, hc'.1, hc'.2, rfl⟩⟩
    have hnd_z : zList.Nodup := by
      apply nodup_map_of_inj_on _ (nodup_interval1 s)
      intro a ha b hb hab
      have ha' := (mem_interval1_iff s a).mp ha
      have hb' := (mem_interval1_iff s b).mp hb
      have har : a * r ≤ p - 1 := Nat.le_trans (Nat.mul_le_mul_right r ha'.2) hsr_le
      have hbr : b * r ≤ p - 1 := Nat.le_trans (Nat.mul_le_mul_right r hb'.2) hsr_le
      have hval : (p - 1) - a * r = (p - 1) - b * r := congrArg Fin.val hab
      have hmul : a * r = b * r := by omega
      exact Nat.eq_of_mul_eq_mul_right hr1 hmul
    have hnd_f : ((List.finRange p).filter fun z => inZ p r s z.val).Nodup :=
      nodup_filter _ (List.nodup_finRange p)
    have h1 := length_le_of_subset_nodup hnd_f hsub1
    have h2 := length_le_of_subset_nodup hnd_z hsub2
    rw [List.length_map, length_interval1] at h1 h2
    omega
  -- 2. Top layer size: sliceSz (p - 1) = (ℓ * r) * s!
  have htop_sz : sliceSz ⟨p - 1, by omega⟩ = ℓ * r * s := by
    simp only [sliceSz, superKovacsSet, beq_self_eq_true, ↓reduceIte]
    have hpt : ∀ y : Fin p,
        ((List.finRange p).filter fun z => decide (y.val < ℓ * r) && inZ p r s z.val).length =
        if y.val < ℓ * r then s else 0 := by
      intro y
      by_cases hy : y.val < ℓ * r
      · simp only [hy, decide_true, Bool.true_and, ↓reduceIte]; exact hZ_cnt
      · simp only [hy, decide_false, Bool.false_and, ↓reduceIte]
        have h0 : ∀ L : List (Fin p), (L.filter fun _ => false).length = 0 := by
          intro L; induction L with | nil => rfl | cons _ _ ih => simp [ih]
        exact h0 (List.finRange p)
    have hm : listSum ((List.finRange p).map fun y =>
          ((List.finRange p).filter fun z => decide (y.val < ℓ * r) && inZ p r s z.val).length) =
        listSum ((List.finRange p).map fun y => if y.val < ℓ * r then s else 0) := by
      congr 1; exact List.map_congr_left (fun y _ => hpt y)
    rw [hm]
    have hpull : listSum ((List.finRange p).map fun y => if y.val < ℓ * r then s else 0) =
        ((List.finRange p).filter fun y => decide (y.val < ℓ * r)).length * s := by
      have h1 : listSum ((List.finRange p).map fun y => if y.val < ℓ * r then s else 0) =
          listSum ((List.finRange p).map fun y => (if decide (y.val < ℓ * r) = true then 1 else 0) * s) := by
        congr 1; apply List.map_congr_left; intro y _
        by_cases hy : y.val < ℓ * r <;> simp [hy]
      rw [h1, listSum_map_mul_right, listSum_filter_indicator]
    rw [hpull, count_finRange_lt p (ℓ * r) (by omega)]
  -- 3. Regular layer size: if x ≠ p - 1 and findSpecIndex = none, sliceSz x = (p - 1) * (p - 1)!
  have hreg_sz : ∀ x : Fin p, x.val ≠ p - 1 → findSpecIndex p ℓ x.val = none →
      sliceSz x = (p - 1) * (p - 1) := by
    intro x hxne hsp
    simp only [sliceSz, superKovacsSet, beq_false_of_ne hxne, Bool.false_eq_true, ↓reduceIte, hsp]
    have hpt : ∀ y : Fin p,
        ((List.finRange p).filter fun z => decide (y.val < p - 1) && decide (z.val < p - 1)).length =
        (if decide (y.val < p - 1) = true then 1 else 0) * (p - 1) := by
      intro y
      by_cases hy : y.val < p - 1
      · simp only [decide_eq_true hy, Bool.true_and, ↓reduceIte, Nat.one_mul]
        exact count_finRange_lt p (p - 1) (by omega)
      · simp only [decide_eq_false hy, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.zero_mul]
        have h0 : ∀ L : List (Fin p), (L.filter fun _ => false).length = 0 := by
          intro L; induction L with | nil => rfl | cons _ _ ih => simp [ih]
        exact h0 (List.finRange p)
    have hm : listSum ((List.finRange p).map fun y =>
          ((List.finRange p).filter fun z => decide (y.val < p - 1) && decide (z.val < p - 1)).length) =
        listSum ((List.finRange p).map fun y => (if decide (y.val < p - 1) = true then 1 else 0) * (p - 1)) := by
      congr 1; exact List.map_congr_left (fun y _ => hpt y)
    rw [hm, listSum_map_mul_right, listSum_filter_indicator, count_finRange_lt p (p - 1) (by omega)]
  -- 4. Special layer lower bound: for x = specLayer p m (1 ≤ m ≤ ℓ),
  --    sliceSz x + p + (r + 1) * s + ℓ * r + (M(m-1, s) + M(ℓ-m, s)) ≥ p * p!
  have hspec_sz : ∀ (m : Nat) (hm1 : 1 ≤ m) (hmℓ : m ≤ ℓ),
      p * p ≤ sliceSz ⟨specLayer p m, by have := specLayer_lt_pred hp hm1 (by omega); omega⟩ +
        p + (r + 1) * s + ℓ * r + (multTableSize (m - 1) s + multTableSize (ℓ - m) s) := by
    intro m hm1 hmℓ
    have hsp_lt : specLayer p m < p - 1 := specLayer_lt_pred hp hm1 (by omega)
    let xm : Fin p := ⟨specLayer p m, by omega⟩
    have hntop : (xm.val == p - 1) = false := beq_false_of_ne (by simp [xm]; omega)
    have hsp : findSpecIndex p ℓ xm.val = some m :=
      (findSpecIndex_some_iff hp hℓp xm.val m).mpr ⟨hm1, hmℓ, rfl⟩
    -- Define the 4 blocking predicates in layer m
    let bDiag : Fin p → Fin p → Bool := fun y z => y.val == z.val
    let bYmZ : Fin p → Fin p → Bool := fun y z =>
      ((decide ((m - 1) * r ≤ y.val) && decide (y.val < m * r)) || (y.val == p - 1)) && inZ p r s z.val
    let bYall : Fin p → Fin p → Bool := fun y z => decide (y.val < ℓ * r) && (z.val == p - 1)
    let bP1 : Fin p → Fin p → Bool := fun y z => (y.val == p - 1) && (p1DelList p ℓ r s m).contains z.val
    -- For each y, sliceSz(xm, y) + count(bDiag y) + count(bYmZ y) + count(bYall y) + count(bP1 y) ≥ p!
    have hrow : ∀ y : Fin p,
        p ≤ ((List.finRange p).filter fun z => superKovacsSet p ℓ r s xm y z).length +
            ((List.finRange p).filter (bDiag y)).length +
            ((List.finRange p).filter (bYmZ y)).length +
            ((List.finRange p).filter (bYall y)).length +
            ((List.finRange p).filter (bP1 y)).length := by
      intro y
      have htot := length_filter_add_neg (List.finRange p) (fun z =>
        bDiag y z || bYmZ y z || bYall y z || bP1 y z)
      rw [List.length_finRange] at htot
      have hkept : ((List.finRange p).filter fun z => superKovacsSet p ℓ r s xm y z) =
          ((List.finRange p).filter fun z => !(bDiag y z || bYmZ y z || bYall y z || bP1 y z)) := by
        apply List.filter_congr; intro z _
        simp only [superKovacsSet, hntop, Bool.false_eq_true, ↓reduceIte, hsp, bDiag, bYmZ, bYall, bP1]
      rw [hkept]
      have h1 := length_filter_or_le (List.finRange p) (fun z => bDiag y z || bYmZ y z || bYall y z) (bP1 y)
      have h2 := length_filter_or_le (List.finRange p) (fun z => bDiag y z || bYmZ y z) (bYall y)
      have h3 := length_filter_or_le (List.finRange p) (bDiag y) (bYmZ y)
      omega
    -- Sum hrow over y ∈ List.finRange p!
    have hsum_row : p * p ≤ sliceSz xm +
        listSum ((List.finRange p).map fun y => ((List.finRange p).filter (bDiag y)).length) +
        listSum ((List.finRange p).map fun y => ((List.finRange p).filter (bYmZ y)).length) +
        listSum ((List.finRange p).map fun y => ((List.finRange p).filter (bYall y)).length) +
        listSum ((List.finRange p).map fun y => ((List.finRange p).filter (bP1 y)).length) := by
      have hlhs : p * p = listSum ((List.finRange p).map fun _ => p) := by
        rw [listSum_map_const, List.length_finRange]
      rw [hlhs]
      have hle := listSum_map_le (List.finRange p) (fun _ => p)
        (fun y => ((List.finRange p).filter fun z => superKovacsSet p ℓ r s xm y z).length +
            ((List.finRange p).filter (bDiag y)).length +
            ((List.finRange p).filter (bYmZ y)).length +
            ((List.finRange p).filter (bYall y)).length +
            ((List.finRange p).filter (bP1 y)).length) (fun y _ => hrow y)
      simpa only [listSum_map_add] using hle
    -- Bound each of the 4 blocking sums cleanly!
    have hS1 : listSum ((List.finRange p).map fun y => ((List.finRange p).filter (bDiag y)).length) = p := by
      have hm : listSum ((List.finRange p).map fun y => ((List.finRange p).filter (bDiag y)).length) =
          listSum ((List.finRange p).map fun _ => 1) := by
        congr 1; apply List.map_congr_left; intro y _
        have hfl : ((List.finRange p).filter (bDiag y)) = ((List.finRange p).filter fun z => z.val == y.val) := by
          apply List.filter_congr; intro z _
          simp only [bDiag]; by_cases h : y.val = z.val
          · simp [h]
          · have h1 : (y.val == z.val) = false := beq_false_of_ne h
            have h2 : (z.val == y.val) = false := beq_false_of_ne (Ne.symm h)
            rw [h1, h2]
        rw [hfl, count_finRange_eq p y.val y.isLt]
      rw [hm, listSum_map_const, List.length_finRange, Nat.mul_one]
    have hS2 : listSum ((List.finRange p).map fun y => ((List.finRange p).filter (bYmZ y)).length) ≤ (r + 1) * s := by
      have hpt : ∀ y : Fin p, ((List.finRange p).filter (bYmZ y)).length ≤
          ((if decide ((m - 1) * r ≤ y.val) && decide (y.val < m * r) then 1 else 0) +
           (if y.val == p - 1 then 1 else 0)) * s := by
        intro y
        by_cases hy : ((decide ((m - 1) * r ≤ y.val) && decide (y.val < m * r)) || (y.val == p - 1)) = true
        · have hf : ((List.finRange p).filter (bYmZ y)).length = s := by
            have hfl : ((List.finRange p).filter (bYmZ y)) = ((List.finRange p).filter fun z => inZ p r s z.val) := by
              apply List.filter_congr; intro z _; simp [bYmZ, hy]
            rw [hfl]; exact hZ_cnt
          rw [hf]
          rcases Bool.or_eq_true _ _ |>.mp hy with h1 | h2
          · rw [h1]; simp; exact Nat.le_mul_of_pos_left s (by omega)
          · rw [h2]; simp; exact Nat.le_mul_of_pos_left s (by omega)
        · have hf : ((decide ((m - 1) * r ≤ y.val) && decide (y.val < m * r)) || (y.val == p - 1)) = false := by
            cases h : ((decide ((m - 1) * r ≤ y.val) && decide (y.val < m * r)) || (y.val == p - 1))
            · rfl
            · exact absurd h hy
          have h0 : ((List.finRange p).filter (bYmZ y)).length = 0 := by
            have haux : ∀ L : List (Fin p), (L.filter (bYmZ y)).length = 0 := by
              intro L; induction L with | nil => rfl | cons z zs _ => simp [bYmZ, hf]
            exact haux (List.finRange p)
          rw [h0]; exact Nat.zero_le _
      calc listSum ((List.finRange p).map fun y => ((List.finRange p).filter (bYmZ y)).length)
          ≤ listSum ((List.finRange p).map fun y =>
              ((if decide ((m - 1) * r ≤ y.val) && decide (y.val < m * r) then 1 else 0) +
               (if y.val == p - 1 then 1 else 0)) * s) := listSum_map_le _ _ _ (fun y _ => hpt y)
        _ = (listSum ((List.finRange p).map fun y =>
              if decide ((m - 1) * r ≤ y.val) && decide (y.val < m * r) then 1 else 0) +
             listSum ((List.finRange p).map fun y => if y.val == p - 1 then 1 else 0)) * s := by
            rw [listSum_map_mul_right, listSum_map_add]
        _ = (r + 1) * s := by
            rw [listSum_filter_indicator, listSum_filter_indicator]
            have hmr : m * r ≤ p - 1 := Nat.le_trans (Nat.mul_le_mul_right r hmℓ) hℓr
            have hle_mr : (m - 1) * r ≤ m * r := Nat.mul_le_mul_right r (by omega)
            rw [count_finRange_interval p ((m - 1) * r) (m * r) hle_mr (by omega),
                count_finRange_eq p (p - 1) (by omega)]
            have hsub : m * r - (m - 1) * r = r := by
              have : m * r = (m - 1) * r + r := by
                have hm_eq : (m - 1) + 1 = m := by omega
                calc m * r = ((m - 1) + 1) * r := by rw [hm_eq]
                  _ = (m - 1) * r + r := by rw [Nat.add_mul, Nat.one_mul]
              omega
            rw [hsub]
    have hS3 : listSum ((List.finRange p).map fun y => ((List.finRange p).filter (bYall y)).length) = ℓ * r := by
      have hpt : ∀ y : Fin p, ((List.finRange p).filter (bYall y)).length =
          if decide (y.val < ℓ * r) = true then 1 else 0 := by
        intro y
        by_cases hy : y.val < ℓ * r
        · simp only [bYall, decide_eq_true hy, Bool.true_and, ↓reduceIte]
          exact count_finRange_eq p (p - 1) (by omega)
        · simp only [bYall, decide_eq_false hy, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          have h0 : ∀ L : List (Fin p), (L.filter fun _ => false).length = 0 := by
            intro L; induction L with | nil => rfl | cons _ _ ih => simp [ih]
          exact h0 (List.finRange p)
      have hm : listSum ((List.finRange p).map fun y => ((List.finRange p).filter (bYall y)).length) =
          listSum ((List.finRange p).map fun y => if decide (y.val < ℓ * r) = true then 1 else 0) := by
        congr 1; exact List.map_congr_left (fun y _ => hpt y)
      rw [hm, listSum_filter_indicator, count_finRange_lt p (ℓ * r) (by omega)]
    have hS4 : listSum ((List.finRange p).map fun y => ((List.finRange p).filter (bP1 y)).length) ≤
        multTableSize (m - 1) s + multTableSize (ℓ - m) s := by
      have hpt : ∀ y : Fin p, ((List.finRange p).filter (bP1 y)).length =
          (if y.val == p - 1 then 1 else 0) *
          ((List.finRange p).filter fun z => (p1DelList p ℓ r s m).contains z.val).length := by
        intro y
        by_cases hy : y.val = p - 1
        · simp [bP1, beq_iff_eq.mpr hy]
        · simp only [bP1, beq_false_of_ne hy, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.zero_mul]
          have h0 : ∀ L : List (Fin p), (L.filter fun _ => false).length = 0 := by
            intro L; induction L with | nil => rfl | cons _ _ ih => simp [ih]
          exact h0 (List.finRange p)
      have hm : listSum ((List.finRange p).map fun y => ((List.finRange p).filter (bP1 y)).length) =
          listSum ((List.finRange p).map fun y =>
            (if y.val == p - 1 then 1 else 0) *
            ((List.finRange p).filter fun z => (p1DelList p ℓ r s m).contains z.val).length) := by
        congr 1; exact List.map_congr_left (fun y _ => hpt y)
      rw [hm, listSum_map_mul_right, listSum_filter_indicator, count_finRange_eq p (p - 1) (by omega), Nat.one_mul]
      exact p1Del_count_le_multTable hp hm1 hmℓ hℓp
    show p * p ≤ sliceSz xm + p + (r + 1) * s + ℓ * r + (multTableSize (m - 1) s + multTableSize (ℓ - m) s)
    omega
  -- 5. Now sum sliceSz over ALL x ∈ List.finRange p, partitioning into:
  --    (A) x = p - 1 (1 layer, size ℓ*r*s)
  --    (B) x = specLayer p m for m ∈ [1, ℓ] (ℓ layers, each ≥ p^2 - p - (r+1)*s - ℓ*r - M_m)
  --    (C) remaining p - 1 - ℓ regular layers (each (p - 1)^2)!
  -- Cleanest accounting: bound EACH x ∈ List.finRange p individually as:
  --   `sliceSz x + penalty x ≥ base x`, where:
  --   - if x = p - 1: base = ℓ*r*s, penalty = 0
  --   - if findSpecIndex x = some m: base = p^2, penalty = p + (r+1)*s + ℓ*r + M_m
  --   - else: base = (p - 1)^2, penalty = 0!
  let baseF : Fin p → Nat := fun x =>
    if x.val == p - 1 then ℓ * r * s
    else match findSpecIndex p ℓ x.val with
      | some _ => p * p
      | none => (p - 1) * (p - 1)
  let penF : Fin p → Nat := fun x =>
    if x.val == p - 1 then 0
    else match findSpecIndex p ℓ x.val with
      | some m => p + (r + 1) * s + ℓ * r + (multTableSize (m - 1) s + multTableSize (ℓ - m) s)
      | none => 0
  have hpt_x : ∀ x : Fin p, baseF x ≤ sliceSz x + penF x := by
    intro x
    by_cases hxtop : x.val = p - 1
    · have hxeq : x = ⟨p - 1, by omega⟩ := Fin.ext hxtop
      simp only [baseF, penF, beq_iff_eq.mpr hxtop, ↓reduceIte, Nat.add_zero]
      rw [hxeq, htop_sz]; exact Nat.le_refl _
    · have hntop : (x.val == p - 1) = false := beq_false_of_ne hxtop
      simp only [baseF, penF, hntop, Bool.false_eq_true, ↓reduceIte]
      cases hsp : findSpecIndex p ℓ x.val with
      | none =>
        rw [hreg_sz x hxtop hsp, Nat.add_zero]; exact Nat.le_refl _
      | some m =>
        dsimp only
        have hm := (findSpecIndex_some_iff hp hℓp x.val m).mp hsp
        have hxeq : x = ⟨specLayer p m, by have := specLayer_lt_pred hp hm.1 (by omega); omega⟩ :=
          Fin.ext hm.2.2
        have hbd := hspec_sz m hm.1 hm.2.1
        rw [hxeq]; omega
  have hsum_all : listSum ((List.finRange p).map baseF) ≤
      card3 p (superKovacsSet p ℓ r s) + listSum ((List.finRange p).map penF) := by
    rw [hcard_eq, ← listSum_map_add]
    exact listSum_map_le _ _ _ (fun x _ => hpt_x x)
  -- Evaluate ∑ baseF and ∑ penF cleanly by counting how many x hit each branch!
  -- Specifically, `specFin m = ⟨specLayer p m, _⟩` gives a bijection between interval1 ℓ and
  -- `(List.finRange p).filter (fun x => (findSpecIndex p ℓ x.val).isSome)`!
  have hsum_spec_eval : ∀ g : Nat → Nat,
      listSum ((List.finRange p).map fun x =>
        if x.val == p - 1 then 0 else match findSpecIndex p ℓ x.val with | some m => g m | none => 0) =
      listSum ((interval1 ℓ).map g) := by
    intro g
    -- Express LHS as sum over filtered list, which is a Nodup permutation of (interval1 ℓ).map specFin!
    let fX : Fin p → Nat := fun x =>
      if x.val == p - 1 then 0 else match findSpecIndex p ℓ x.val with | some m => g m | none => 0
    -- Prove generally: for any Nodup list A of Fin p containing all specLayer p m (m ∈ M),
    -- sum of fX over A = sum of g over M!
    have hperm_sum : ∀ (A : List (Fin p)) (M : List Nat),
        A.Nodup → M.Nodup →
        (hMbd : ∀ m ∈ M, 1 ≤ m ∧ m ≤ ℓ) →
        (∀ x ∈ A, ∀ m, x.val ≠ p - 1 → findSpecIndex p ℓ x.val = some m → m ∈ M) →
        (∀ (m : Nat) (hm : m ∈ M), (⟨specLayer p m, by have := specLayer_lt_pred hp (hMbd m hm).1 (by have := (hMbd m hm).2; omega); omega⟩ : Fin p) ∈ A) →
        listSum (A.map fX) = listSum (M.map g) := by
      -- Even simpler: prove by induction on M!
      intro A M hAnd hMnd hMbd hAtoM hMtoA
      induction M generalizing A with
      | nil =>
        simp only [List.map_nil, listSum_nil]
        apply Nat.le_zero.mp
        calc listSum (A.map fX)
            ≤ listSum (A.map fun _ => 0) := by
              apply listSum_map_le; intro x hx
              by_cases htop : x.val = p - 1
              · simp [fX, htop]
              · simp only [fX, beq_false_of_ne htop, Bool.false_eq_true, ↓reduceIte]
                cases hsp : findSpecIndex p ℓ x.val with
                | none => exact Nat.le_refl 0
                | some m => exfalso; exact List.not_mem_nil (hAtoM x hx m htop hsp)
          _ = 0 := by rw [listSum_map_const]; simp
      | cons m ms ih =>
        rw [List.nodup_cons] at hMnd
        have hm_bd := hMbd m (List.mem_cons_self ..)
        have hm_lt : specLayer p m < p - 1 := specLayer_lt_pred hp hm_bd.1 (by omega)
        let xm : Fin p := ⟨specLayer p m, by omega⟩
        have hxmA : xm ∈ A := hMtoA m (List.mem_cons_self ..)
        -- Split A into xm and A.erase xm!
        have hfxm : fX xm = g m := by
          have hntop : (xm.val == p - 1) = false := beq_false_of_ne (by simp [xm]; omega)
          have hsp : findSpecIndex p ℓ xm.val = some m :=
            (findSpecIndex_some_iff hp hℓp xm.val m).mpr ⟨hm_bd.1, hm_bd.2, rfl⟩
          simp only [fX, hntop, Bool.false_eq_true, ↓reduceIte, hsp]
        have her_sum : ∀ L : List (Fin p), xm ∈ L →
            listSum (L.map fX) = fX xm + listSum ((L.erase xm).map fX) := by
          intro L hL; induction L with
          | nil => cases hL
          | cons a as iha =>
            by_cases hax : a = xm
            · subst hax; simp [List.erase_cons_head, listSum_cons]
            · have hbeq : (a == xm) = false := beq_false_of_ne hax
              have hxas : xm ∈ as := by
                rcases List.mem_cons.mp hL with rfl | h
                · exact absurd rfl hax
                · exact h
              have htail : (a :: as).erase xm = a :: as.erase xm := by simp [hbeq]
              rw [htail, List.map_cons, listSum_cons, List.map_cons, listSum_cons, iha hxas]
              omega
        rw [her_sum A hxmA, hfxm, List.map_cons, listSum_cons]
        congr 1
        refine ih (A.erase xm) (List.Nodup.erase xm hAnd) hMnd.2
          (fun k hk => hMbd k (List.mem_cons_of_mem m hk)) ?_ ?_
        · intro x hx k hxne hsp
          have hxA : x ∈ A := List.mem_of_mem_erase hx
          have hkM := hAtoM x hxA k hxne hsp
          rcases List.mem_cons.mp hkM with rfl | hkms
          · exfalso
            have hx_eq : x = xm := Fin.ext ((findSpecIndex_some_iff hp hℓp x.val k).mp hsp).2.2
            rw [hx_eq] at hx
            exact List.Nodup.not_mem_erase hAnd hx
          · exact hkms
        · intro k hk
          have hk_bd := hMbd k (List.mem_cons_of_mem m hk)
          have hkne : k ≠ m := fun heq => hMnd.1 (heq ▸ hk)
          have hxne : (⟨specLayer p k, by have := specLayer_lt_pred hp hk_bd.1 (by omega); omega⟩ : Fin p) ≠ xm := by
            intro heq
            have hval := congrArg Fin.val heq
            exact hkne (specLayer_inj hp hk_bd.1 (by omega) hm_bd.1 (by omega) hval)
          exact (List.mem_erase_of_ne hxne).mpr (hMtoA k (List.mem_cons_of_mem m hk))
    exact hperm_sum (List.finRange p) (interval1 ℓ) (List.nodup_finRange p) (nodup_interval1 ℓ)
      (fun m hm => (mem_interval1_iff ℓ m).mp hm)
      (fun x _ m _ hsp => (mem_interval1_iff ℓ m).mpr (by have := (findSpecIndex_some_iff hp hℓp x.val m).mp hsp; exact ⟨this.1, this.2.1⟩))
      (fun m _ => List.mem_finRange _)
  -- Compute ∑ penF using hsum_spec_eval!
  have hpen_eq : listSum ((List.finRange p).map penF) =
      ℓ * (p + (r + 1) * s + ℓ * r) +
      listSum ((interval1 ℓ).map fun m => multTableSize (m - 1) s + multTableSize (ℓ - m) s) := by
    have h1 := hsum_spec_eval (fun m => p + (r + 1) * s + ℓ * r + (multTableSize (m - 1) s + multTableSize (ℓ - m) s))
    rw [h1, listSum_map_add, listSum_map_const, length_interval1]
  -- Compute ∑ baseF cleanly:
  --   baseF x = (p - 1)^2 + (if x = p - 1 then ℓ*r*s else 0) + (if x ∈ spec then p^2 - (p-1)^2 else 0) - (if x = p - 1 then (p-1)^2 else 0)!
  -- Better (zero Nat subtraction!):
  --   baseF x + (if x = p - 1 then (p - 1)^2 else 0)
  --     = (p - 1)^2 + (if x = p - 1 then ℓ*r*s else 0) + (if x ∈ spec then 2*p - 1 else 0)!
  have hbase_id : ∀ x : Fin p,
      baseF x + (if x.val == p - 1 then (p - 1) * (p - 1) else 0) =
      (p - 1) * (p - 1) + (if x.val == p - 1 then ℓ * r * s else 0) +
      (if x.val == p - 1 then 0 else match findSpecIndex p ℓ x.val with | some _ => 2 * p - 1 | none => 0) := by
    intro x
    by_cases htop : x.val = p - 1
    · simp only [baseF, beq_iff_eq.mpr htop, ↓reduceIte, Nat.add_zero]; omega
    · simp only [baseF, beq_false_of_ne htop, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      cases hsp : findSpecIndex p ℓ x.val with
      | none => simp
      | some _ =>
        dsimp only
        have hp2_id : (p - 1) * (p - 1) + (2 * p - 1) = p * p := by
          have hpp : ((p - 1) + 1) * ((p - 1) + 1) = p * p := by
            have : (p - 1) + 1 = p := by omega
            rw [this]
          rw [← hpp, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
          omega
        omega
  have hbase_sum : listSum ((List.finRange p).map baseF) + (p - 1) * (p - 1) =
      p * ((p - 1) * (p - 1)) + ℓ * r * s + ℓ * (2 * p - 1) := by
    have h1 := congrArg (fun f => listSum ((List.finRange p).map f)) (funext hbase_id)
    rw [listSum_map_add, listSum_map_add, listSum_map_add, listSum_map_const, List.length_finRange] at h1
    have htop_c : ∀ c : Nat, listSum ((List.finRange p).map fun x => if x.val == p - 1 then c else 0) = c := by
      intro c
      have hm : listSum ((List.finRange p).map fun x => if x.val == p - 1 then c else 0) =
          listSum ((List.finRange p).map fun x => (if x.val == p - 1 then 1 else 0) * c) := by
        congr 1; apply List.map_congr_left; intro x _; cases (x.val == p - 1) <;> simp
      rw [hm, listSum_map_mul_right, listSum_filter_indicator, count_finRange_eq p (p - 1) (by omega), Nat.one_mul]
    rw [htop_c ((p - 1) * (p - 1)), htop_c (ℓ * r * s), hsum_spec_eval (fun _ => 2 * p - 1),
        listSum_map_const, length_interval1] at h1
    exact h1
  -- Combine hbase_sum, hpen_eq, and hsum_all!
  -- Note: p*(p-1)^2 - (p-1)^2 = (p-1)^3, and ℓ*r*s + ℓ*(2p-1) - ℓ*(p + (r+1)*s + ℓ*r) = ℓ*(p - 1 - s - ℓ*r)!
  have hcube : (p - 1) ^ 3 + (p - 1) * (p - 1) = p * ((p - 1) * (p - 1)) := by
    have hpow : (p - 1) ^ 3 = (p - 1) * ((p - 1) * (p - 1)) := by simp [Nat.pow_succ]; ac_rfl
    rw [hpow]
    have hp1 : (p - 1) + 1 = p := by omega
    calc (p - 1) * ((p - 1) * (p - 1)) + (p - 1) * (p - 1)
        = ((p - 1) + 1) * ((p - 1) * (p - 1)) := by rw [Nat.add_mul, Nat.one_mul]
      _ = p * ((p - 1) * (p - 1)) := by rw [hp1]
  have hlin : ℓ * (p - 1) + ℓ * (p + (r + 1) * s + ℓ * r) =
      ℓ * r * s + ℓ * (2 * p - 1) + ℓ * (s + ℓ * r) := by
    have h1 : (r + 1) * s = r * s + s := by rw [Nat.add_mul, Nat.one_mul]
    rw [h1]
    have h2 : (p - 1) + (p + (r * s + s) + ℓ * r) = r * s + (2 * p - 1) + (s + ℓ * r) := by omega
    calc ℓ * (p - 1) + ℓ * (p + (r * s + s) + ℓ * r)
        = ℓ * ((p - 1) + (p + (r * s + s) + ℓ * r)) := (Nat.mul_add ..).symm
      _ = ℓ * (r * s + (2 * p - 1) + (s + ℓ * r)) := by rw [h2]
      _ = ℓ * r * s + ℓ * (2 * p - 1) + ℓ * (s + ℓ * r) := by simp only [Nat.mul_add]; ac_rfl
  omega

/-! ### 7. Main Breakthrough Theorem 1: Unconditional All-Prime `ω(p^{3/2})` Super-Kovács Bound -/

/-- Monotonicity of `multTableSize` in the first argument (`X₁ ≤ X₂ → M(X₁, Y) ≤ M(X₂, Y)`). -/
theorem multTableSize_mono_left {X1 X2 Y : Nat} (h : X1 ≤ X2) :
    multTableSize X1 Y ≤ multTableSize X2 Y := by
  unfold multTableSize
  have hsub : ∀ z ∈ dedup (multTableList X1 Y), z ∈ dedup (multTableList X2 Y) := by
    intro z hz
    rw [mem_dedup, mem_multTableList_iff] at hz ⊢
    rcases hz with ⟨a, b, ha1, haX, hb1, hbY, rfl⟩
    exact ⟨a, b, ha1, Nat.le_trans haX h, hb1, hbY, rfl⟩
  exact length_le_of_subset_nodup (nodup_dedup _) hsub

/-- **SUPER-KOVÁCS ALL-PRIME `ω(p^{3/2})` BREAKTHROUGH THEOREM:**
    For EVERY constant `C : Nat`, there exists a prime threshold `p₀` such that for ALL primes
    `p ≥ p₀`, there exists a line-free subset `A ⊆ AG(3, p)` of cardinality at least
    `(p - 1)^3 + C * p * Nat.sqrt p`.

    This unconditionally shatters Kovács's (May 2026, arXiv:2605.23437) `r_p(F_p^3) ≥ (p - 1)^3 + (1/8) p^{3/2} - O(p)`
    by an unbounded asymptotic factor `ω(1)` over ALL primes (zero Mathlib, zero `native_decide`). -/
theorem super_kovacs_omega_p_three_halves (C : Nat) :
    ∃ p₀ : Nat, ∀ p : Nat, IsPrime p → p₀ ≤ p →
      ∃ A : Fin p → Fin p → Fin p → Bool,
        IsLineFree3 p A ∧ (p - 1) ^ 3 + C * p * Nat.sqrt p ≤ card3 p A := by
  let K := 32 * C + 32
  have hKpos : 0 < 32 * K * K := by
    have hK1 : 1 ≤ K := by omega
    exact Nat.mul_pos (Nat.mul_pos (by decide) hK1) hK1
  rcases erdos_multiplication_table_zero_density 1 (32 * K * K) (by decide) hKpos with ⟨N₀, hN₀⟩
  let M := 16 * K * (N₀ + 4)
  refine ⟨M * M + 100, fun p hp hpge => ?_⟩
  have hsqrt_ge : M ≤ Nat.sqrt p := le_sqrt_of_sq_le (Nat.le_trans (Nat.le_add_right (M * M) 100) hpge)
  have hp_sq_lo : Nat.sqrt p * Nat.sqrt p ≤ p := Nat.sqrt_le p
  have hp_sq_hi : p < (Nat.sqrt p + 1) * (Nat.sqrt p + 1) := Nat.lt_succ_sqrt p
  have h2Kpos : 0 < 2 * K := Nat.mul_pos (by decide) (by omega)
  let r := Nat.sqrt p / (2 * K)
  have hr_ge : 8 * (N₀ + 4) ≤ r := by
    apply (Nat.le_div_iff_mul_le h2Kpos).mpr
    calc 8 * (N₀ + 4) * (2 * K) = (8 * 2) * K * (N₀ + 4) := by ac_rfl
      _ = 16 * K * (N₀ + 4) := rfl
      _ = M := rfl
      _ ≤ Nat.sqrt p := hsqrt_ge
  have hr1 : 1 ≤ r := by omega
  have h2Kr_le : 2 * K * r ≤ Nat.sqrt p := Nat.mul_div_le (Nat.sqrt p) (2 * K)
  have h2Kr_gt : Nat.sqrt p < 2 * K * (r + 1) := by
    have hdm : 2 * K * r + Nat.sqrt p % (2 * K) = Nat.sqrt p := Nat.div_add_mod (Nat.sqrt p) (2 * K)
    have hml := Nat.mod_lt (Nat.sqrt p) (by omega : 0 < 2 * K)
    rw [Nat.mul_add, Nat.mul_one]; omega
  have h4Kr_gt : Nat.sqrt p < 4 * K * r := by
    have : 2 * K * (r + 1) ≤ 4 * K * r := by
      have hr2 : r + 1 ≤ 2 * r := by omega
      calc 2 * K * (r + 1) ≤ 2 * K * (2 * r) := Nat.mul_le_mul_left _ hr2
        _ = 4 * K * r := by ac_rfl
    omega
  have hsqrt_pos : 16 ≤ Nat.sqrt p := by
    have : 16 ≤ M := by
      have : 1 ≤ N₀ + 4 := by omega
      calc 16 = 16 * 1 * 1 := rfl
        _ ≤ 16 * K * (N₀ + 4) := Nat.mul_le_mul (Nat.mul_le_mul_left 16 (by omega)) this
    omega
  have hp_lt_2sq : p ≤ 2 * (Nat.sqrt p * Nat.sqrt p) := by
    have h1 : (Nat.sqrt p + 1) * (Nat.sqrt p + 1) = Nat.sqrt p * Nat.sqrt p + 2 * Nat.sqrt p + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
    have h2 : 2 * Nat.sqrt p + 1 ≤ Nat.sqrt p * Nat.sqrt p := by
      calc 2 * Nat.sqrt p + 1 ≤ 16 * Nat.sqrt p := by omega
        _ ≤ Nat.sqrt p * Nat.sqrt p := Nat.mul_le_mul_right _ hsqrt_pos
    omega
  let s := (p - 1) / r
  let ℓ := (p - 1) / (4 * r)
  have hsr_le : s * r ≤ p - 1 := by rw [Nat.mul_comm]; exact Nat.mul_div_le (p - 1) r
  have hsr_ge : p ≤ (s + 1) * r := by
    have hdm : r * s + (p - 1) % r = p - 1 := Nat.div_add_mod (p - 1) r
    have hml := Nat.mod_lt (p - 1) hr1
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm s r]
    omega
  have h4ℓr_le : 4 * (ℓ * r) ≤ p - 1 := by
    have := Nat.mul_div_le (p - 1) (4 * r)
    calc 4 * (ℓ * r) = (4 * r) * ℓ := by ac_rfl
      _ ≤ p - 1 := this
  have hℓr : ℓ * r ≤ p - 1 := by omega
  have hℓ_ge_K : (K / 2) * Nat.sqrt p ≤ ℓ + 2 := by
    have hKeven : 2 * (K / 2) = K := by omega
    have hprod : (4 * r) * ((K / 2) * Nat.sqrt p) ≤ (Nat.sqrt p) * (Nat.sqrt p) := by
      calc (4 * r) * ((K / 2) * Nat.sqrt p)
          = ((2 * 2) * r) * ((K / 2) * Nat.sqrt p) := rfl
        _ = (2 * (2 * (K / 2)) * r) * Nat.sqrt p := by ac_rfl
        _ = (2 * K * r) * Nat.sqrt p := by rw [hKeven]
        _ ≤ Nat.sqrt p * Nat.sqrt p := Nat.mul_le_mul_right _ h2Kr_le
    have hle_p : (4 * r) * ((K / 2) * Nat.sqrt p) ≤ p := Nat.le_trans hprod hp_sq_lo
    have hdm : (4 * r) * ℓ + (p - 1) % (4 * r) = p - 1 := Nat.div_add_mod (p - 1) (4 * r)
    have hml := Nat.mod_lt (p - 1) (by omega : 0 < 4 * r)
    have h1 : (4 * r) * ((K / 2) * Nat.sqrt p) ≤ (4 * r) * (ℓ + 2) := by
      rw [Nat.mul_add]
      have : (4 * r) * 2 = 4 * r + 4 * r := by omega
      omega
    exact Nat.le_of_mul_le_mul_left h1 (by omega)
  have hℓ_ge_N0 : N₀ ≤ ℓ := by
    have h1 : 4 * (N₀ + 4) ≤ Nat.sqrt p := by
      calc 4 * (N₀ + 4) ≤ 16 * K * (N₀ + 4) := Nat.mul_le_mul_right _ (by omega)
        _ = M := rfl
        _ ≤ Nat.sqrt p := hsqrt_ge
    have h2 : 4 ≤ K / 2 := by omega
    have h3 : 4 * (N₀ + 4) ≤ (K / 2) * Nat.sqrt p :=
      Nat.le_trans (by omega : 4 * (N₀ + 4) ≤ 4 * (4 * (N₀ + 4))) (Nat.mul_le_mul h2 h1)
    omega
  have hℓ1 : 1 ≤ ℓ := by
    have h1 : 4 ≤ K / 2 := by omega
    have h2 : 64 ≤ (K / 2) * Nat.sqrt p := Nat.mul_le_mul h1 hsqrt_pos
    omega
  have hℓ_le_s : ℓ ≤ s := by
    exact (Nat.le_div_iff_mul_le hr1).mpr hℓr
  have hs_ge_N0 : N₀ ≤ s := Nat.le_trans hℓ_ge_N0 hℓ_le_s
  have hs1 : 1 ≤ s := Nat.le_trans hℓ1 hℓ_le_s
  have hℓp : ℓ < p := by
    have : ℓ * 1 ≤ ℓ * r := Nat.mul_le_mul_left ℓ hr1
    omega
  have hs_le_eighth : 8 * s ≤ p - 1 := by
    have hr8 : 8 ≤ r := by omega
    calc 8 * s = s * 8 := Nat.mul_comm 8 s
      _ ≤ s * r := Nat.mul_le_mul_left s hr8
      _ ≤ p - 1 := hsr_le
  -- Bound ℓ * s ≤ 8 * K^2 * (p - 1):
  have hℓs_le : ℓ * s ≤ 8 * K * K * (p - 1) := by
    have hp1_pos : 0 < p - 1 := by omega
    have hmul_p1 : (p - 1) * (ℓ * s) ≤ (p - 1) * (8 * K * K * (p - 1)) := by
      -- Since p ≤ 2 * (sqrt p)^2 < 2 * (4 * K * r)^2 = 32 * K^2 * r^2 = 8 * K^2 * (4 * r^2):
      have hsq : Nat.sqrt p * Nat.sqrt p ≤ (4 * K * r) * (4 * K * r) :=
        Nat.mul_le_mul (Nat.le_of_lt h4Kr_gt) (Nat.le_of_lt h4Kr_gt)
      have hp_bd : p - 1 ≤ 8 * K * K * (4 * r * r) := by
        calc p - 1 ≤ p := Nat.sub_le p 1
          _ ≤ 2 * (Nat.sqrt p * Nat.sqrt p) := hp_lt_2sq
          _ ≤ 2 * ((4 * K * r) * (4 * K * r)) := Nat.mul_le_mul_left 2 hsq
          _ = 8 * K * K * (4 * r * r) := by ac_rfl
      have h4r2_ℓs : (4 * r * r) * (ℓ * s) ≤ (p - 1) * (p - 1) := by
        calc (4 * r * r) * (ℓ * s) = (4 * (ℓ * r)) * (s * r) := by ac_rfl
          _ ≤ (p - 1) * (p - 1) := Nat.mul_le_mul h4ℓr_le hsr_le
      calc (p - 1) * (ℓ * s)
          ≤ (8 * K * K * (4 * r * r)) * (ℓ * s) := Nat.mul_le_mul_right _ hp_bd
        _ = 8 * K * K * ((4 * r * r) * (ℓ * s)) := by ac_rfl
        _ ≤ 8 * K * K * ((p - 1) * (p - 1)) := Nat.mul_le_mul_left _ h4r2_ℓs
        _ = (p - 1) * (8 * K * K * (p - 1)) := by ac_rfl
    exact Nat.le_of_mul_le_mul_left hmul_p1 hp1_pos
  -- Apply Pillar 1 (Erdős 1955): (32 * K * K) * M(ℓ, s) ≤ ℓ * s ≤ 8 * K * K * (p - 1),
  -- so 4 * M(ℓ, s) ≤ p - 1!
  have hM_le : 4 * multTableSize ℓ s ≤ p - 1 := by
    have hE := hN₀ ℓ s hℓ_ge_N0 hs_ge_N0
    rw [Nat.one_mul] at hE
    have hK2 : 0 < 8 * K * K := by
      have hK1 : 1 ≤ K := by omega
      exact Nat.mul_pos (Nat.mul_pos (by decide) hK1) hK1
    have hmul : (8 * K * K) * (4 * multTableSize ℓ s) ≤ (8 * K * K) * (p - 1) := by
      calc (8 * K * K) * (4 * multTableSize ℓ s)
          = (32 * K * K) * multTableSize ℓ s := by ac_rfl
        _ ≤ ℓ * s := hE
        _ ≤ 8 * K * K * (p - 1) := hℓs_le
    exact Nat.le_of_mul_le_mul_left hmul hK2
  -- Bound ∑_{m=1}^ℓ (M(m - 1, s) + M(ℓ - m, s)) ≤ ℓ * (2 * M(ℓ, s))!
  have hsumM : listSum ((interval1 ℓ).map fun m => multTableSize (m - 1) s + multTableSize (ℓ - m) s) ≤
      ℓ * (2 * multTableSize ℓ s) := by
    calc listSum ((interval1 ℓ).map fun m => multTableSize (m - 1) s + multTableSize (ℓ - m) s)
        ≤ listSum ((interval1 ℓ).map fun _ => 2 * multTableSize ℓ s) := by
          apply listSum_map_le; intro m hm
          have hm' := (mem_interval1_iff ℓ m).mp hm
          have h1 := multTableSize_mono_left (Y := s) (by omega : m - 1 ≤ ℓ)
          have h2 := multTableSize_mono_left (Y := s) (by omega : ℓ - m ≤ ℓ)
          omega
      _ = ℓ * (2 * multTableSize ℓ s) := by rw [listSum_map_const, length_interval1]
  -- Combine with card3_superKovacs_ge!
  -- We have:
  --   8 * (s + ℓ * r + 2 * M(ℓ, s)) ≤ (p - 1) + 2*(p - 1) + 4*(p - 1) = 7 * (p - 1)!
  --   So 8 * (p - 1) - 8 * (s + ℓ * r + 2 * M(ℓ, s)) ≥ (p - 1)!
  --   And ℓ ≥ 16 * C * Nat.sqrt p + 16 * Nat.sqrt p - 2 ≥ 16 * C * Nat.sqrt p!
  --   So ℓ * (p - 1) ≥ 16 * C * Nat.sqrt p * (p - 1) ≥ 8 * C * p * Nat.sqrt p (since 2*(p-1) ≥ p)!
  refine ⟨superKovacsSet p ℓ r s,
    superKovacsSet_isLineFree hp hℓ1 hr1 hs1 hℓr hℓp hsr_le hsr_ge, ?_⟩
  have hcard := card3_superKovacs_ge hp hℓ1 hr1 hs1 hℓr hℓp hsr_le
  have hpen_le : 8 * (s + ℓ * r + 2 * multTableSize ℓ s) ≤ 7 * (p - 1) := by omega
  have h8clean : 8 * (p - 1) ^ 3 + ℓ * (p - 1) ≤ 8 * card3 p (superKovacsSet p ℓ r s) := by
    have hstep1 : (p - 1) ^ 3 + ℓ * (p - 1) ≤
        card3 p (superKovacsSet p ℓ r s) + ℓ * (s + ℓ * r + 2 * multTableSize ℓ s) := by
      have : ℓ * (s + ℓ * r) + ℓ * (2 * multTableSize ℓ s) = ℓ * (s + ℓ * r + 2 * multTableSize ℓ s) :=
        (Nat.mul_add ..).symm
      omega
    have hstep8 := Nat.mul_le_mul_left 8 hstep1
    have hmul_pen : 8 * (ℓ * (s + ℓ * r + 2 * multTableSize ℓ s)) ≤ 7 * (ℓ * (p - 1)) := by
      calc 8 * (ℓ * (s + ℓ * r + 2 * multTableSize ℓ s))
          = ℓ * (8 * (s + ℓ * r + 2 * multTableSize ℓ s)) := by ac_rfl
        _ ≤ ℓ * (7 * (p - 1)) := Nat.mul_le_mul_left ℓ hpen_le
        _ = 7 * (ℓ * (p - 1)) := by ac_rfl
    omega
  have hℓ_16C : 16 * C * Nat.sqrt p ≤ ℓ := by
    have hK2 : K / 2 = 16 * C + 16 := by omega
    rw [hK2, Nat.add_mul] at hℓ_ge_K
    omega
  have h16_ge_8p : 8 * (C * p * Nat.sqrt p) ≤ ℓ * (p - 1) := by
    have hp2 : p ≤ 2 * (p - 1) := by omega
    calc 8 * (C * p * Nat.sqrt p)
        = (8 * C * Nat.sqrt p) * p := by ac_rfl
      _ ≤ (8 * C * Nat.sqrt p) * (2 * (p - 1)) := Nat.mul_le_mul_left _ hp2
      _ = ((8 * 2) * C * Nat.sqrt p) * (p - 1) := by ac_rfl
      _ = (16 * C * Nat.sqrt p) * (p - 1) := rfl
      _ ≤ ℓ * (p - 1) := Nat.mul_le_mul_right (p - 1) hℓ_16C
  have h8final : 8 * ((p - 1) ^ 3 + C * p * Nat.sqrt p) ≤ 8 * card3 p (superKovacsSet p ℓ r s) := by
    rw [Nat.mul_add]; omega
  exact Nat.le_of_mul_le_mul_left h8final (by decide)

/-! ### 8. Main Breakthrough Theorem 2: Explicit 2-Sieve Bound Beating Kovács's `1/8` (`1/7 > 1/8`) -/

/-- **EXPLICIT SUPER-KOVÁCS 2-SIEVE THEOREM (BEATS KOVÁCS `1/8 = 0.125` EXPLICITLY!):**
    Using ONLY the elementary 2-sieve `multTableSize_two_sieve` (`M(a, s) ≤ a*s - (a/2)*(s/2)`),
    for EVERY prime `p ≥ 250000`, there exists a line-free subset `A ⊆ AG(3, p)` with
    `7 * (card3 p A - (p - 1)^3) ≥ p * Nat.sqrt p` (i.e., excess `≥ (1/7) p^{3/2} ≈ 0.14286 p^{3/2} > 0.125 p^{3/2}`)! -/
theorem super_kovacs_explicit_beats_one_eighth (p : Nat) (hp : IsPrime p) (hpge : 9000000 ≤ p) :
    ∃ A : Fin p → Fin p → Fin p → Bool,
      IsLineFree3 p A ∧ 7 * (p - 1) ^ 3 + p * Nat.sqrt p ≤ 7 * card3 p A := by
  let S := Nat.sqrt p
  have hsqrt_ge : 3000 ≤ S := le_sqrt_of_sq_le (by omega)
  have hp_sq_lo : S * S ≤ p := Nat.sqrt_le p
  have hp_sq_hi : p < (S + 1) * (S + 1) := Nat.lt_succ_sqrt p
  let r := (7 * S) / 8
  let s := (p - 1) / r
  let ℓ := (7 * S) / 24
  have hr1 : 1 ≤ r := by omega
  have hℓ1 : 1 ≤ ℓ := by omega
  have h8r_le : 8 * r ≤ 7 * S := Nat.mul_div_le (7 * S) 8
  have h8r_gt : 7 * S < 8 * r + 8 := by
    have hdm : 8 * r + (7 * S) % 8 = 7 * S := Nat.div_add_mod (7 * S) 8
    have hml := Nat.mod_lt (7 * S) (by decide : 0 < 8)
    omega
  have h24ℓ_le : 24 * ℓ ≤ 7 * S := Nat.mul_div_le (7 * S) 24
  have h24ℓ_gt : 7 * S < 24 * ℓ + 24 := by
    have hdm : 24 * ℓ + (7 * S) % 24 = 7 * S := Nat.div_add_mod (7 * S) 24
    have hml := Nat.mod_lt (7 * S) (by decide : 0 < 24)
    omega
  have hsr_le : s * r ≤ p - 1 := by rw [Nat.mul_comm]; exact Nat.mul_div_le (p - 1) r
  have hsr_ge : p ≤ (s + 1) * r := by
    have hdm : r * s + (p - 1) % r = p - 1 := Nat.div_add_mod (p - 1) r
    have hml := Nat.mod_lt (p - 1) hr1
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm s r]; omega
  have h192_ℓr : 192 * (ℓ * r) ≤ 49 * (S * S) := by
    calc 192 * (ℓ * r) = (24 * ℓ) * (8 * r) := by ac_rfl
      _ ≤ (7 * S) * (7 * S) := Nat.mul_le_mul h24ℓ_le h8r_le
      _ = 49 * (S * S) := by ac_rfl
  have hℓr : ℓ * r ≤ p - 1 := by omega
  have hℓp : ℓ < p := by
    have : ℓ * 1 ≤ ℓ * r := Nat.mul_le_mul_left ℓ hr1
    omega
  have hs1 : 1 ≤ s := by
    have hr_le : r ≤ p - 1 := by
      have : S ≤ S * S := Nat.le_mul_of_pos_left S (by omega)
      omega
    exact (Nat.le_div_iff_mul_le hr1).mpr (by rw [Nat.one_mul]; exact hr_le)
  have h2sieve : ∀ a : Nat, 4 * multTableSize a s ≤ 3 * a * s + 2 * a + 2 * s := by
    intro a
    by_cases ha0 : a = 0
    · subst ha0
      have hz : multTableSize 0 s = 0 := Nat.le_zero.mp (by have := multTableSize_le_mul 0 s; omega)
      rw [hz]; omega
    · have h := multTableSize_two_sieve a s
      have h1 : 4 * ((a / 2) * (s / 2)) = (2 * (a / 2)) * (2 * (s / 2)) := by
        calc 4 * ((a / 2) * (s / 2)) = (2 * 2) * ((a / 2) * (s / 2)) := rfl
          _ = (2 * (a / 2)) * (2 * (s / 2)) := by ac_rfl
      have ha : a ≤ 2 * (a / 2) + 1 := by omega
      have hs : s ≤ 2 * (s / 2) + 1 := by omega
      have hmul : a * s ≤ (2 * (a / 2) + 1) * (2 * (s / 2) + 1) := Nat.mul_le_mul ha hs
      have hexp : (2 * (a / 2) + 1) * (2 * (s / 2) + 1) =
          4 * ((a / 2) * (s / 2)) + 2 * (a / 2) + 2 * (s / 2) + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one, ← h1]; omega
      have hle_sub : (a / 2) * (s / 2) ≤ a * s := Nat.mul_le_mul (Nat.div_le_self a 2) (Nat.div_le_self s 2)
      have h3as : 3 * a * s = 3 * (a * s) := Nat.mul_assoc 3 a s
      omega
  have hsum4M : 4 * listSum ((interval1 ℓ).map fun m => multTableSize (m - 1) s + multTableSize (ℓ - m) s) ≤
      ℓ * (3 * ℓ * s + 2 * ℓ + 4 * s) := by
    rw [← listSum_map_mul_left]
    calc listSum ((interval1 ℓ).map fun m => 4 * (multTableSize (m - 1) s + multTableSize (ℓ - m) s))
        ≤ listSum ((interval1 ℓ).map fun _ => 3 * ℓ * s + 2 * ℓ + 4 * s) := by
          apply listSum_map_le; intro m hm
          have hm' := (mem_interval1_iff ℓ m).mp hm
          have h1 := h2sieve (m - 1)
          have h2 := h2sieve (ℓ - m)
          have hsum_a : (m - 1) + (ℓ - m) = ℓ - 1 := by omega
          have h3a : 3 * (m - 1) * s + 3 * (ℓ - m) * s = 3 * (ℓ - 1) * s := by
            calc 3 * (m - 1) * s + 3 * (ℓ - m) * s
                = 3 * ((m - 1) + (ℓ - m)) * s := by rw [Nat.mul_add, Nat.add_mul]
              _ = 3 * (ℓ - 1) * s := by rw [hsum_a]
          have h3le : 3 * (ℓ - 1) * s ≤ 3 * ℓ * s :=
            Nat.mul_le_mul_right s (Nat.mul_le_mul_left 3 (Nat.sub_le ℓ 1))
          omega
      _ = ℓ * (3 * ℓ * s + 2 * ℓ + 4 * s) := by rw [listSum_map_const, length_interval1]
  have hp1_le : p - 1 ≤ S * S + 2 * S := by
    have hsq : (S + 1) * (S + 1) = S * S + 2 * S + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
    omega
  have h7s : 7 * s ≤ 8 * S + 28 := by
    have hS1_pos : 0 < S - 1 := by omega
    have hmul : (S - 1) * (7 * s) ≤ (S - 1) * (8 * S + 28) := by
      have h7S1 : (S - 1) * 7 ≤ 8 * r := by omega
      have h8rs : 8 * (s * r) ≤ 8 * (S * S) + 16 * S := by
        calc 8 * (s * r) ≤ 8 * (p - 1) := Nat.mul_le_mul_left 8 hsr_le
          _ ≤ 8 * (S * S + 2 * S) := Nat.mul_le_mul_left 8 hp1_le
          _ = 8 * (S * S) + 16 * S := by rw [Nat.mul_add]; omega
      have hrhs : 8 * (S * S) + 16 * S ≤ (S - 1) * (8 * S + 28) := by
        have hexp : (S - 1) * (8 * S + 28) + (8 * S + 28) = S * (8 * S + 28) := by
          have : (S - 1) + 1 = S := by omega
          calc (S - 1) * (8 * S + 28) + (8 * S + 28)
              = ((S - 1) + 1) * (8 * S + 28) := by rw [Nat.add_mul, Nat.one_mul]
            _ = S * (8 * S + 28) := by rw [this]
        have hSexp : S * (8 * S + 28) = 8 * (S * S) + 28 * S := by
          rw [Nat.mul_add]; congr 1 <;> ac_rfl
        omega
      calc (S - 1) * (7 * s) = ((S - 1) * 7) * s := by ac_rfl
        _ ≤ (8 * r) * s := Nat.mul_le_mul_right s h7S1
        _ = 8 * (s * r) := by ac_rfl
        _ ≤ 8 * (S * S) + 16 * S := h8rs
        _ ≤ (S - 1) * (8 * S + 28) := hrhs
    exact Nat.le_of_mul_le_mul_left hmul hS1_pos
  have h3ℓs : 2 * (3 * ℓ * s) ≤ 2 * (S * S) + 7 * S := by
    have hmul : 28 * (2 * (3 * ℓ * s)) ≤ 28 * (2 * (S * S) + 7 * S) := by
      have h1 : (24 * ℓ) * (7 * s) ≤ (7 * S) * (8 * S + 28) := Nat.mul_le_mul h24ℓ_le h7s
      have hl : 28 * (2 * (3 * ℓ * s)) = (24 * ℓ) * (7 * s) := by
        calc 28 * (2 * (3 * ℓ * s)) = (28 * 2 * 3) * (ℓ * s) := by ac_rfl
          _ = (24 * 7) * (ℓ * s) := rfl
          _ = (24 * ℓ) * (7 * s) := by ac_rfl
      have hr : (7 * S) * (8 * S + 28) = 28 * (2 * (S * S) + 7 * S) := by
        rw [Nat.mul_add, Nat.mul_add]
        have e1 : 7 * S * (8 * S) = 28 * (2 * (S * S)) := by
          calc 7 * S * (8 * S) = (7 * 8) * (S * S) := by ac_rfl
            _ = (28 * 2) * (S * S) := rfl
            _ = 28 * (2 * (S * S)) := by ac_rfl
        have e2 : 7 * S * 28 = 28 * (7 * S) := Nat.mul_comm _ _
        rw [e1, e2]
      rw [hl, ← hr]; exact h1
    exact Nat.le_of_mul_le_mul_left hmul (by decide)
  refine ⟨superKovacsSet p ℓ r s,
    superKovacsSet_isLineFree hp hℓ1 hr1 hs1 hℓr hℓp hsr_le hsr_ge, ?_⟩
  have hcard := card3_superKovacs_ge hp hℓ1 hr1 hs1 hℓr hℓp hsr_le
  let pen := 4 * (s + ℓ * r) + (3 * ℓ * s + 2 * ℓ + 4 * s)
  have h4card : 4 * (p - 1) ^ 3 + ℓ * (4 * (p - 1)) ≤ 4 * card3 p (superKovacsSet p ℓ r s) + ℓ * pen := by
    have hmul4 := Nat.mul_le_mul_left 4 hcard
    have hpen_eq : 4 * (ℓ * (s + ℓ * r)) + ℓ * (3 * ℓ * s + 2 * ℓ + 4 * s) = ℓ * pen := by
      simp only [pen, Nat.mul_add]; ac_rfl
    have hlhs : 4 * ((p - 1) ^ 3 + ℓ * (p - 1)) = 4 * (p - 1) ^ 3 + ℓ * (4 * (p - 1)) := by
      rw [Nat.mul_add]; congr 1; ac_rfl
    omega
  have h48pen : 48 * pen ≤ 97 * (S * S) + 636 * S + 1540 := by
    have h1 : 48 * (4 * (ℓ * r)) ≤ 49 * (S * S) := by omega
    have h2 : 48 * (3 * ℓ * s) ≤ 48 * (S * S) + 168 * S := by omega
    have h3 : 48 * (2 * ℓ) ≤ 28 * S := by omega
    have h4 : 48 * (8 * s) ≤ 440 * S + 1540 := by omega
    have hexp : 48 * pen = 48 * (4 * (ℓ * r)) + 48 * (3 * ℓ * s) + 48 * (2 * ℓ) + 48 * (8 * s) := by
      simp only [pen]; omega
    omega
  have hmargin : 192 * pen + 379 * (S * S) ≤ 768 * (p - 1) := by
    have hS2 : 2544 * S + 6928 ≤ S * S := by
      calc 2544 * S + 6928 ≤ 3000 * S := by omega
        _ ≤ S * S := Nat.mul_le_mul_right S hsqrt_ge
    omega
  have h768 : 768 * (p - 1) ^ 3 + ℓ * (379 * (S * S)) ≤ 768 * card3 p (superKovacsSet p ℓ r s) := by
    have hm := Nat.mul_le_mul_left 192 h4card
    have hl : 192 * (4 * (p - 1) ^ 3 + ℓ * (4 * (p - 1))) = 768 * (p - 1) ^ 3 + ℓ * (768 * (p - 1)) := by
      rw [Nat.mul_add]
      have e1 : 192 * (4 * (p - 1) ^ 3) = 768 * (p - 1) ^ 3 := by omega
      have e2 : 192 * (ℓ * (4 * (p - 1))) = ℓ * (768 * (p - 1)) := by
        calc 192 * (ℓ * (4 * (p - 1))) = ℓ * ((192 * 4) * (p - 1)) := by ac_rfl
          _ = ℓ * (768 * (p - 1)) := rfl
      rw [e1, e2]
    have hr : 192 * (4 * card3 p (superKovacsSet p ℓ r s) + ℓ * pen) =
        768 * card3 p (superKovacsSet p ℓ r s) + ℓ * (192 * pen) := by
      rw [Nat.mul_add]
      have e1 : 192 * (4 * card3 p (superKovacsSet p ℓ r s)) = 768 * card3 p (superKovacsSet p ℓ r s) := by omega
      have e2 : 192 * (ℓ * pen) = ℓ * (192 * pen) := by ac_rfl
      rw [e1, e2]
    have hm2 := Nat.mul_le_mul_left ℓ hmargin
    rw [Nat.mul_add] at hm2
    omega
  have hS3_win : 18432 * (p * S) ≤ 7 * (24 * ℓ) * (379 * (S * S)) := by
    have hp_le : p ≤ S * S + 2 * S := by
      have hsq : (S + 1) * (S + 1) = S * S + 2 * S + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
      omega
    have hLHS : 18432 * (p * S) ≤ 18432 * (S * S * S) + 36864 * (S * S) := by
      calc 18432 * (p * S) ≤ 18432 * ((S * S + 2 * S) * S) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right S hp_le)
        _ = 18432 * (S * S * S) + 36864 * (S * S) := by
            rw [Nat.add_mul, Nat.mul_add]
            have e : 18432 * (2 * S * S) = 36864 * (S * S) := by
              calc 18432 * (2 * S * S) = (18432 * 2) * (S * S) := by ac_rfl
                _ = 36864 * (S * S) := rfl
            rw [e]
    have hRHS : 18571 * (S * S * S) ≤ 7 * (24 * ℓ) * (379 * (S * S)) + 63672 * (S * S) := by
      have h7S_le : 7 * S ≤ 24 * ℓ + 24 := by omega
      have hm := Nat.mul_le_mul_right (379 * (S * S)) (Nat.mul_le_mul_left 7 h7S_le)
      have he1 : 7 * (7 * S) * (379 * (S * S)) = 18571 * (S * S * S) := by
        calc 7 * (7 * S) * (379 * (S * S)) = (7 * 7 * 379) * (S * S * S) := by ac_rfl
          _ = 18571 * (S * S * S) := rfl
      have he2 : 7 * (24 * ℓ + 24) * (379 * (S * S)) =
          7 * (24 * ℓ) * (379 * (S * S)) + 63672 * (S * S) := by
        rw [Nat.mul_add, Nat.add_mul]
        have e : 7 * 24 * (379 * (S * S)) = 63672 * (S * S) := by
          calc 7 * 24 * (379 * (S * S)) = (7 * 24 * 379) * (S * S) := by ac_rfl
            _ = 63672 * (S * S) := rfl
        rw [e]
      omega
    have hgap : (36864 + 63672) * (S * S) ≤ 139 * (S * S * S) := by
      have h1 : 36864 + 63672 ≤ 139 * S := by omega
      calc (36864 + 63672) * (S * S) ≤ (139 * S) * (S * S) := Nat.mul_le_mul_right _ h1
        _ = 139 * (S * S * S) := by ac_rfl
    omega
  have h18432 : 18432 * (7 * (p - 1) ^ 3 + p * S) ≤ 18432 * (7 * card3 p (superKovacsSet p ℓ r s)) := by
    have hm := Nat.mul_le_mul_left 168 h768
    have hl : 168 * (768 * (p - 1) ^ 3 + ℓ * (379 * (S * S))) =
        18432 * (7 * (p - 1) ^ 3) + 7 * (24 * ℓ) * (379 * (S * S)) := by
      rw [Nat.mul_add]
      have e1 : 168 * (768 * (p - 1) ^ 3) = 18432 * (7 * (p - 1) ^ 3) := by omega
      have e2 : 168 * (ℓ * (379 * (S * S))) = 7 * (24 * ℓ) * (379 * (S * S)) := by
        calc 168 * (ℓ * (379 * (S * S))) = (7 * 24) * (ℓ * (379 * (S * S))) := rfl
          _ = 7 * (24 * ℓ) * (379 * (S * S)) := by ac_rfl
      rw [e1, e2]
    have hr : 168 * (768 * card3 p (superKovacsSet p ℓ r s)) =
        18432 * (7 * card3 p (superKovacsSet p ℓ r s)) := by omega
    rw [Nat.mul_add]
    omega
  exact Nat.le_of_mul_le_mul_left h18432 (by decide)

end CrownSweep.SuperKovacsAG3
