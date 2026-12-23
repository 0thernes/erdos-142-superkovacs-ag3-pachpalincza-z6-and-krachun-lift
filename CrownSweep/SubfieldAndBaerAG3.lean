/-
Copyright (c) 2026 Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648).
Licensed under Apache-2.0.

CrownSweep.SubfieldAndBaerAG3 — All-q² AG(3, q²) Lower Bounds (Zero Mathlib, Constructive):
  1. **Zero-Deletion Subfield Theorem (`subfield_ag3_zero_deletion`)**:
     For EVERY finite field F_q with a quadratic extension F_{q²}/F_q (odd or even q ≥ 2)
     and every 1 ≤ ℓ ≤ q - 1, constructs an affine line-free subset A ⊆ AG(3, F_{q²}) of
     EXACT cardinality:
       |A| = (q² - 1)³ + ℓ * (q² - (ℓ + 1) * q + 1)
     achieving (Q - 1)³ + (1/4) Q^{3/2} - O(Q) (exact 2× Kovács with ZERO P₁ deletions!).
  2. **2-Disjoint-Baer-Subplane Cone Theorem (`baer_cone_ag3_bound`)**
     (explicit Frobenius-involution construction crediting Singer 1938 / Baer 1946):
     For EVERY finite field F_q with a quadratic extension F_{q²}/F_q and an irreducible
     cubic c₀ t³ + c₁ t² + c₂ t - 1 over F_q, constructs two disjoint Baer subplanes
     Π₁, Π₂ ⊂ PG(2, q²) and proves the complement of the cone over Π₁ ∪ Π₂ is line-free
     in AG(3, F_{q²}) of EXACT cardinality:
       |A| = q⁶ - 2 q⁴ - 2 q³ + 2 q + 1  =  Q³ - 2 Q² - 2 Q^{3/2} + 2 √Q + 1.
  3. **Concrete Certified Instances**:
     - `ag3_f9_subfield_ge_516`  : r₉(AG(3, F₉))  ≥ 516   (+4 over cube 512)
     - `ag3_f9_baer_ge_520`      : r₉(AG(3, F₉))  ≥ 520   (+8 over cube 512)
     - `ag3_f25_subfield_ge_13846`: r₂₅(AG(3, F₂₅)) ≥ 13846 (+22 over cube 13824)
     - `ag3_f25_baer_ge_14136`   : r₂₅(AG(3, F₂₅)) ≥ 14136 (+312 over cube 13824)
-/
import CrownSweep.Core

namespace CrownSweep.SubfieldAndBaerAG3

open CrownSweep.Core

/-! ### 1. Zero-Mathlib Finite Field & Quadratic Extension Structures -/

/-- Self-contained constructive finite field of order `q` on `Fin q`. -/
structure FiniteFieldData (q : Nat) where
  zero : Fin q
  one  : Fin q
  add  : Fin q → Fin q → Fin q
  neg  : Fin q → Fin q
  mul  : Fin q → Fin q → Fin q
  inv  : Fin q → Fin q
  zero_ne_one : zero ≠ one
  add_comm  : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add  : ∀ a, add zero a = a
  add_neg   : ∀ a, add a (neg a) = zero
  mul_comm  : ∀ a b, mul a b = mul b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul   : ∀ a, mul one a = a
  mul_add   : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv   : ∀ a, a ≠ zero → mul a (inv a) = one

namespace FiniteFieldData

variable {q : Nat} (F : FiniteFieldData q)

def sub (a b : Fin q) : Fin q := F.add a (F.neg b)

theorem add_zero (a : Fin q) : F.add a F.zero = a := by
  rw [F.add_comm, F.zero_add]

theorem neg_add (a : Fin q) : F.add (F.neg a) a = F.zero := by
  rw [F.add_comm, F.add_neg]

theorem mul_one (a : Fin q) : F.mul a F.one = a := by
  rw [F.mul_comm, F.one_mul]

theorem add_mul (a b c : Fin q) : F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm, F.mul_add, F.mul_comm c a, F.mul_comm c b]

theorem inv_mul (a : Fin q) (ha : a ≠ F.zero) : F.mul (F.inv a) a = F.one := by
  rw [F.mul_comm, F.mul_inv a ha]

theorem add_left_cancel {a b c : Fin q} (h : F.add a b = F.add a c) : b = c := by
  have h1 := congrArg (F.add (F.neg a)) h
  rw [← F.add_assoc, ← F.add_assoc, F.neg_add, F.zero_add, F.zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : Fin q} (h : F.add a c = F.add b c) : a = b := by
  rw [F.add_comm a c, F.add_comm b c] at h
  exact F.add_left_cancel h

theorem mul_zero (a : Fin q) : F.mul a F.zero = F.zero := by
  have h : F.add (F.mul a F.zero) (F.mul a F.zero) = F.add (F.mul a F.zero) F.zero := by
    rw [← F.mul_add, F.zero_add, F.add_zero]
  exact F.add_left_cancel h

theorem zero_mul (a : Fin q) : F.mul F.zero a = F.zero := by
  rw [F.mul_comm, F.mul_zero]

theorem neg_zero : F.neg F.zero = F.zero := by
  have h : F.add F.zero (F.neg F.zero) = F.add F.zero F.zero := by
    rw [F.add_neg, F.zero_add]
  exact F.add_left_cancel h

theorem neg_neg (a : Fin q) : F.neg (F.neg a) = a := by
  have h : F.add (F.neg a) (F.neg (F.neg a)) = F.add (F.neg a) a := by
    rw [F.add_neg, F.neg_add]
  exact F.add_left_cancel h

theorem neg_add_distrib (a b : Fin q) : F.neg (F.add a b) = F.add (F.neg a) (F.neg b) := by
  apply F.add_left_cancel (a := F.add a b)
  rw [F.add_neg]
  calc F.zero = F.add F.zero F.zero := (F.zero_add F.zero).symm
    _ = F.add (F.add a (F.neg a)) (F.add b (F.neg b)) := by rw [F.add_neg, F.add_neg]
    _ = F.add (F.add a b) (F.add (F.neg a) (F.neg b)) := by
        rw [F.add_assoc a, ← F.add_assoc (F.neg a) b, F.add_comm (F.neg a) b,
            F.add_assoc b, ← F.add_assoc a b]

theorem mul_neg (a b : Fin q) : F.mul a (F.neg b) = F.neg (F.mul a b) := by
  apply F.add_left_cancel (a := F.mul a b)
  rw [← F.mul_add, F.add_neg, F.mul_zero, F.add_neg]

theorem neg_mul (a b : Fin q) : F.mul (F.neg a) b = F.neg (F.mul a b) := by
  rw [F.mul_comm, F.mul_neg, F.mul_comm]

theorem mul_sub (a b c : Fin q) : F.mul a (F.sub b c) = F.sub (F.mul a b) (F.mul a c) := by
  simp only [sub, F.mul_add, F.mul_neg]

theorem sub_mul (a b c : Fin q) : F.mul (F.sub a b) c = F.sub (F.mul a c) (F.mul b c) := by
  simp only [sub, F.add_mul, F.neg_mul]

theorem sub_self (a : Fin q) : F.sub a a = F.zero := F.add_neg a

theorem sub_eq_zero_iff {a b : Fin q} : F.sub a b = F.zero ↔ a = b := by
  constructor
  · intro h
    have h1 : F.add (F.sub a b) b = F.add F.zero b := congrArg (fun x => F.add x b) h
    simp only [sub] at h1
    rw [F.add_assoc, F.neg_add, F.add_zero, F.zero_add] at h1
    exact h1
  · intro h; subst h; exact F.sub_self a

theorem mul_eq_zero_iff {a b : Fin q} : F.mul a b = F.zero ↔ a = F.zero ∨ b = F.zero := by
  constructor
  · intro h
    by_cases ha : a = F.zero
    · exact Or.inl ha
    · right
      have h1 := congrArg (F.mul (F.inv a)) h
      rw [← F.mul_assoc, F.inv_mul a ha, F.one_mul, F.mul_zero] at h1
      exact h1
  · rintro (rfl | rfl)
    · exact F.zero_mul b
    · exact F.mul_zero a

theorem inv_ne_zero {a : Fin q} (ha : a ≠ F.zero) : F.inv a ≠ F.zero := by
  intro hz
  have h := F.mul_inv a ha
  rw [hz, F.mul_zero] at h
  exact F.zero_ne_one h

theorem mul_left_cancel {a b c : Fin q} (ha : a ≠ F.zero) (h : F.mul a b = F.mul a c) : b = c := by
  have h1 := congrArg (F.mul (F.inv a)) h
  rw [← F.mul_assoc, ← F.mul_assoc, F.inv_mul a ha, F.one_mul, F.one_mul] at h1
  exact h1

theorem solve_linear {a b y : Fin q} (hb : b ≠ F.zero) :
    ∃ t : Fin q, F.add a (F.mul t b) = y := by
  refine ⟨F.mul (F.sub y a) (F.inv b), ?_⟩
  rw [F.mul_assoc, F.inv_mul b hb, F.mul_one]
  simp only [sub]
  rw [F.add_comm y (F.neg a), ← F.add_assoc, F.add_neg, F.zero_add]

theorem solve_linear_unique {a b t1 t2 : Fin q} (hb : b ≠ F.zero)
    (h : F.add a (F.mul t1 b) = F.add a (F.mul t2 b)) : t1 = t2 := by
  have h1 := F.add_left_cancel h
  rw [F.mul_comm t1 b, F.mul_comm t2 b] at h1
  exact F.mul_left_cancel hb h1

theorem q_ge_two (F : FiniteFieldData q) : 2 ≤ q := by
  have hne := F.zero_ne_one
  have h0 := F.zero.isLt
  have h1 := F.one.isLt
  have hv : F.zero.val ≠ F.one.val := fun h => hne (Fin.ext h)
  omega

end FiniteFieldData

/-- Exact affine line-freeness in `AG(3, F)` over any `FiniteFieldData Q`. -/
def IsLineFreeField3 {Q : Nat} (F : FiniteFieldData Q) (A : Fin Q → Fin Q → Fin Q → Bool) : Prop :=
  ∀ x0 y0 z0 dx dy dz : Fin Q,
    (dx ≠ F.zero ∨ dy ≠ F.zero ∨ dz ≠ F.zero) →
    ∃ t : Fin Q,
      A (F.add x0 (F.mul t dx)) (F.add y0 (F.mul t dy)) (F.add z0 (F.mul t dz)) = false

/-- Exact cardinality of `A ⊆ (Fin Q)^3`. -/
def cardField3 (Q : Nat) (A : Fin Q → Fin Q → Fin Q → Bool) : Nat :=
  listSum ((List.finRange Q).map fun x =>
    listSum ((List.finRange Q).map fun y =>
      ((List.finRange Q).filter fun z => A x y z).length))

/-! ### 2. Quadratic Extension `F_{q²} = F_q[ω] / (ω² - u ω - v)` with Frobenius Conjugation -/

/-- Irreducible quadratic data `ω² = u ω + v` over `F_q` (works in BOTH odd and even characteristic!). -/
structure QuadExtData (q : Nat) where
  base : FiniteFieldData q
  u    : Fin q
  v    : Fin q
  /-- Irreducibility: `t² - u t - v ≠ 0` for all `t ∈ F_q`. -/
  irred : ∀ t : Fin q,
    base.sub (base.sub (base.mul t t) (base.mul u t)) v ≠ base.zero

namespace QuadExtData

variable {q : Nat} (E : QuadExtData q)

/-- Elements of `F_{q²}` as pairs `(a, b) ∈ Fin q × Fin q` representing `a + b ω`. -/
abbrev Elem := Fin q × Fin q

def pack (_E : QuadExtData q) (x : Fin q × Fin q) : Fin (q * q) :=
  ⟨x.1.val * q + x.2.val, by
    have h1 := x.1.isLt
    have h2 := x.2.isLt
    have hmul : (x.1.val + 1) * q ≤ q * q := Nat.mul_le_mul_right q (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega⟩

def unpack (E : QuadExtData q) (i : Fin (q * q)) : Fin q × Fin q :=
  have hq : 0 < q := by have := E.base.q_ge_two; omega
  (⟨i.val / q, Nat.div_lt_of_lt_mul i.isLt⟩, ⟨i.val % q, Nat.mod_lt i.val hq⟩)

theorem unpack_pack (x : Fin q × Fin q) : E.unpack (E.pack x) = x := by
  have hq : 0 < q := by have := E.base.q_ge_two; omega
  have h1 : (x.1.val * q + x.2.val) / q = x.1.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hq, Nat.div_eq_of_lt x.2.isLt, Nat.add_zero]
  have h2 : (x.1.val * q + x.2.val) % q = x.2.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt x.2.isLt]
  exact Prod.ext (Fin.ext h1) (Fin.ext h2)

theorem pack_unpack (i : Fin (q * q)) : E.pack (E.unpack i) = i := by
  apply Fin.ext
  simp only [pack, unpack]
  rw [Nat.mul_comm]
  exact Nat.div_add_mod i.val q

def eZero : Fin q × Fin q := (E.base.zero, E.base.zero)
def eOne  : Fin q × Fin q := (E.base.one, E.base.zero)
def eAdd (x y : Fin q × Fin q) : Fin q × Fin q := (E.base.add x.1 y.1, E.base.add x.2 y.2)
def eNeg (x : Fin q × Fin q) : Fin q × Fin q := (E.base.neg x.1, E.base.neg x.2)
def eMul (x y : Fin q × Fin q) : Fin q × Fin q :=
  (E.base.add (E.base.mul x.1 y.1) (E.base.mul E.v (E.base.mul x.2 y.2)),
   E.base.add (E.base.add (E.base.mul x.1 y.2) (E.base.mul x.2 y.1)) (E.base.mul E.u (E.base.mul x.2 y.2)))

/-- Frobenius conjugation `conj(a + b ω) = (a + b u) + (-b) ω`. -/
def eConj (x : Fin q × Fin q) : Fin q × Fin q :=
  (E.base.add x.1 (E.base.mul x.2 E.u), E.base.neg x.2)

/-- Norm `N(a + b ω) = a² + u a b - v b² ∈ F_q`. -/
def eNorm (x : Fin q × Fin q) : Fin q :=
  E.base.sub (E.base.add (E.base.mul x.1 x.1) (E.base.mul E.u (E.base.mul x.1 x.2)))
    (E.base.mul E.v (E.base.mul x.2 x.2))

theorem eNorm_ne_zero {x : Fin q × Fin q} (hx : x ≠ E.eZero) : E.eNorm x ≠ E.base.zero := by
  intro h0
  by_cases hb : x.2 = E.base.zero
  · have ha : x.1 ≠ E.base.zero := fun h => hx (Prod.ext h hb)
    simp only [eNorm, hb, E.base.mul_zero, E.base.add_zero, FiniteFieldData.sub, E.base.neg_zero] at h0
    rcases E.base.mul_eq_zero_iff.mp h0 with h | h <;> exact ha h
  · let t := E.base.mul (E.base.neg x.1) (E.base.inv x.2)
    have ht_eq : E.base.mul t x.2 = E.base.neg x.1 := by
      simp only [t]; rw [E.base.mul_assoc, E.base.inv_mul x.2 hb, E.base.mul_one]
    have hmul : E.base.mul (E.base.sub (E.base.sub (E.base.mul t t) (E.base.mul E.u t)) E.v) (E.base.mul x.2 x.2) = E.eNorm x := by
      simp only [eNorm, FiniteFieldData.sub]
      rw [E.base.add_mul, E.base.add_mul, E.base.neg_mul, E.base.neg_mul]
      have h1 : E.base.mul (E.base.mul t t) (E.base.mul x.2 x.2) = E.base.mul x.1 x.1 := by
        calc E.base.mul (E.base.mul t t) (E.base.mul x.2 x.2)
            = E.base.mul t (E.base.mul (E.base.mul t x.2) x.2) := by
                rw [E.base.mul_assoc t t, ← E.base.mul_assoc t x.2 x.2]
          _ = E.base.mul t (E.base.mul x.2 (E.base.mul t x.2)) := by
                rw [E.base.mul_comm (E.base.mul t x.2) x.2]
          _ = E.base.mul (E.base.mul t x.2) (E.base.mul t x.2) := by
                rw [← E.base.mul_assoc t x.2]
          _ = E.base.mul (E.base.neg x.1) (E.base.neg x.1) := by rw [ht_eq]
          _ = E.base.mul x.1 x.1 := by rw [E.base.neg_mul, E.base.mul_neg, E.base.neg_neg]
      have h2 : E.base.mul (E.base.mul E.u t) (E.base.mul x.2 x.2) = E.base.neg (E.base.mul E.u (E.base.mul x.1 x.2)) := by
        calc E.base.mul (E.base.mul E.u t) (E.base.mul x.2 x.2)
            = E.base.mul E.u (E.base.mul t (E.base.mul x.2 x.2)) := E.base.mul_assoc ..
          _ = E.base.mul E.u (E.base.mul (E.base.mul t x.2) x.2) := by rw [← E.base.mul_assoc t x.2 x.2]
          _ = E.base.mul E.u (E.base.mul (E.base.neg x.1) x.2) := by rw [ht_eq]
          _ = E.base.neg (E.base.mul E.u (E.base.mul x.1 x.2)) := by rw [E.base.neg_mul, E.base.mul_neg]
      rw [h1, h2, E.base.neg_neg]
    rw [h0] at hmul
    rcases E.base.mul_eq_zero_iff.mp hmul with h1 | h2
    · exact E.irred t h1
    · rcases E.base.mul_eq_zero_iff.mp h2 with h | h <;> exact hb h

def eInv (x : Fin q × Fin q) : Fin q × Fin q :=
  let nInv := E.base.inv (E.eNorm x)
  let c := E.eConj x
  (E.base.mul c.1 nInv, E.base.mul c.2 nInv)

theorem eMul_eConj (x : Fin q × Fin q) : E.eMul x (E.eConj x) = (E.eNorm x, E.base.zero) := by
  apply Prod.ext
  · simp only [eMul, eConj, eNorm, FiniteFieldData.sub]
    rw [E.base.mul_add, E.base.mul_neg, E.base.mul_neg]
    have h1 : E.base.mul x.1 (E.base.mul x.2 E.u) = E.base.mul E.u (E.base.mul x.1 x.2) := by
      rw [← E.base.mul_assoc, E.base.mul_comm (E.base.mul x.1 x.2) E.u]
    rw [h1]
  · simp only [eMul, eConj]
    rw [E.base.mul_neg, E.base.mul_add, E.base.mul_neg, E.base.mul_neg]
    have h1 : E.base.mul x.2 x.1 = E.base.mul x.1 x.2 := E.base.mul_comm ..
    have h2 : E.base.mul x.2 (E.base.mul x.2 E.u) = E.base.mul E.u (E.base.mul x.2 x.2) := by
      rw [← E.base.mul_assoc, E.base.mul_comm (E.base.mul x.2 x.2) E.u]
    rw [h1, h2, ← E.base.add_assoc, E.base.neg_add, E.base.zero_add, E.base.add_neg]

theorem eAdd_comm (x y : Fin q × Fin q) : E.eAdd x y = E.eAdd y x :=
  Prod.ext (E.base.add_comm _ _) (E.base.add_comm _ _)

theorem eAdd_assoc (x y z : Fin q × Fin q) : E.eAdd (E.eAdd x y) z = E.eAdd x (E.eAdd y z) :=
  Prod.ext (E.base.add_assoc _ _ _) (E.base.add_assoc _ _ _)

theorem eZero_add (x : Fin q × Fin q) : E.eAdd E.eZero x = x :=
  Prod.ext (E.base.zero_add _) (E.base.zero_add _)

theorem eAdd_neg (x : Fin q × Fin q) : E.eAdd x (E.eNeg x) = E.eZero :=
  Prod.ext (E.base.add_neg _) (E.base.add_neg _)

theorem eMul_comm (x y : Fin q × Fin q) : E.eMul x y = E.eMul y x := by
  apply Prod.ext
  · simp only [eMul]; rw [E.base.mul_comm x.1 y.1, E.base.mul_comm x.2 y.2]
  · simp only [eMul]; rw [E.base.mul_comm x.1 y.2, E.base.mul_comm x.2 y.1, E.base.add_comm (E.base.mul y.2 x.1), E.base.mul_comm x.2 y.2]

theorem eOne_mul (x : Fin q × Fin q) : E.eMul E.eOne x = x := by
  apply Prod.ext
  · simp only [eMul, eOne, E.base.one_mul, E.base.zero_mul, E.base.mul_zero, E.base.add_zero]
  · simp only [eMul, eOne, E.base.one_mul, E.base.zero_mul, E.base.mul_zero, E.base.add_zero]

theorem eMul_add (x y z : Fin q × Fin q) : E.eMul x (E.eAdd y z) = E.eAdd (E.eMul x y) (E.eMul x z) := by
  have h4 : ∀ a b c d : Fin q, E.base.add (E.base.add a b) (E.base.add c d) = E.base.add (E.base.add a c) (E.base.add b d) := by
    intro a b c d
    rw [E.base.add_assoc a, ← E.base.add_assoc b c, E.base.add_comm b c, E.base.add_assoc c, ← E.base.add_assoc a c]
  apply Prod.ext
  · simp only [eMul, eAdd, E.base.mul_add]; exact h4 ..
  · simp only [eMul, eAdd, E.base.mul_add]
    rw [h4 (E.base.mul x.1 y.2) (E.base.mul x.1 z.2) (E.base.mul x.2 y.1) (E.base.mul x.2 z.1)]
    exact h4 ..

theorem eMul_assoc (x y z : Fin q × Fin q) : E.eMul (E.eMul x y) z = E.eMul x (E.eMul y z) := by
  let w : Fin q × Fin q := (E.base.zero, E.base.one)
  have hdecomp : ∀ p : Fin q × Fin q, p = E.eAdd (p.1, E.base.zero) (E.eMul (p.2, E.base.zero) w) := by
    intro p; apply Prod.ext <;>
      simp [eAdd, eMul, w, E.base.mul_zero, E.base.zero_mul, E.base.mul_one, E.base.add_zero, E.base.zero_add]
  have hscal_mul : ∀ (s : Fin q) (p : Fin q × Fin q), E.eMul (s, E.base.zero) p = (E.base.mul s p.1, E.base.mul s p.2) := by
    intro s p; apply Prod.ext <;> simp [eMul, E.base.zero_mul, E.base.mul_zero, E.base.add_zero]
  have hmul_scal_assoc : ∀ (s : Fin q) (p r : Fin q × Fin q),
      E.eMul (E.eMul (s, E.base.zero) p) r = E.eMul (s, E.base.zero) (E.eMul p r) := by
    intro s p r
    rw [hscal_mul, hscal_mul]
    apply Prod.ext
    · simp only [eMul, E.base.mul_add, E.base.mul_assoc]
      congr 1
      calc E.base.mul E.v (E.base.mul s (E.base.mul p.2 r.2))
          = E.base.mul (E.base.mul E.v s) (E.base.mul p.2 r.2) := (E.base.mul_assoc ..).symm
        _ = E.base.mul (E.base.mul s E.v) (E.base.mul p.2 r.2) := by rw [E.base.mul_comm E.v s]
        _ = E.base.mul s (E.base.mul E.v (E.base.mul p.2 r.2)) := E.base.mul_assoc ..
    · simp only [eMul, E.base.mul_add, E.base.mul_assoc]
      congr 1
      calc E.base.mul E.u (E.base.mul s (E.base.mul p.2 r.2))
          = E.base.mul (E.base.mul E.u s) (E.base.mul p.2 r.2) := (E.base.mul_assoc ..).symm
        _ = E.base.mul (E.base.mul s E.u) (E.base.mul p.2 r.2) := by rw [E.base.mul_comm E.u s]
        _ = E.base.mul s (E.base.mul E.u (E.base.mul p.2 r.2)) := E.base.mul_assoc ..
  have hw_assoc : ∀ (p r : Fin q × Fin q), E.eMul (E.eMul w p) r = E.eMul w (E.eMul p r) := by
    intro p r
    apply Prod.ext
    · simp only [eMul, w, E.base.zero_mul, E.base.one_mul, E.base.zero_add, E.base.mul_add, E.base.add_mul]
      have ha : E.base.mul (E.base.mul E.v p.2) r.1 = E.base.mul E.v (E.base.mul p.2 r.1) := E.base.mul_assoc ..
      have hb : E.base.mul E.v (E.base.mul (E.base.mul E.u p.2) r.2) =
          E.base.mul E.v (E.base.mul E.u (E.base.mul p.2 r.2)) := by rw [E.base.mul_assoc E.u p.2 r.2]
      rw [ha, hb, ← E.base.add_assoc (E.base.mul E.v (E.base.mul p.2 r.1)),
          E.base.add_comm (E.base.mul E.v (E.base.mul p.2 r.1)) (E.base.mul E.v (E.base.mul p.1 r.2))]
    · simp only [eMul, w, E.base.zero_mul, E.base.one_mul, E.base.zero_add, E.base.mul_add, E.base.add_mul]
      have ha : E.base.mul (E.base.mul E.v p.2) r.2 = E.base.mul E.v (E.base.mul p.2 r.2) := E.base.mul_assoc ..
      have hb : E.base.mul (E.base.mul E.u p.2) r.1 = E.base.mul E.u (E.base.mul p.2 r.1) := E.base.mul_assoc ..
      have hd : E.base.mul E.u (E.base.mul (E.base.mul E.u p.2) r.2) =
          E.base.mul E.u (E.base.mul E.u (E.base.mul p.2 r.2)) := by rw [E.base.mul_assoc E.u p.2 r.2]
      rw [ha, hb, hd]
      rw [E.base.add_comm (E.base.mul E.v (E.base.mul p.2 r.2)) (E.base.add (E.base.mul p.1 r.1) (E.base.mul E.u (E.base.mul p.2 r.1)))]
      rw [E.base.add_assoc (E.base.mul p.1 r.1), E.base.add_comm (E.base.mul E.u (E.base.mul p.2 r.1)) (E.base.mul E.v (E.base.mul p.2 r.2)),
          ← E.base.add_assoc (E.base.mul p.1 r.1)]
      rw [E.base.add_assoc (E.base.add (E.base.mul p.1 r.1) (E.base.mul E.v (E.base.mul p.2 r.2)))]
      congr 1
      rw [← E.base.add_assoc (E.base.mul E.u (E.base.mul p.2 r.1)), E.base.add_comm (E.base.mul E.u (E.base.mul p.2 r.1)) (E.base.mul E.u (E.base.mul p.1 r.2))]
  have heAdd_mul : ∀ a b c : Fin q × Fin q, E.eMul (E.eAdd a b) c = E.eAdd (E.eMul a c) (E.eMul b c) := by
    intro a b c; rw [E.eMul_comm, E.eMul_add, E.eMul_comm c a, E.eMul_comm c b]
  have hx := hdecomp x
  calc E.eMul (E.eMul x y) z
      = E.eMul (E.eMul (E.eAdd (x.1, E.base.zero) (E.eMul (x.2, E.base.zero) w)) y) z := by rw [← hx]
    _ = E.eAdd (E.eMul (E.eMul (x.1, E.base.zero) y) z) (E.eMul (E.eMul (E.eMul (x.2, E.base.zero) w) y) z) := by
        rw [heAdd_mul, heAdd_mul]
    _ = E.eAdd (E.eMul (x.1, E.base.zero) (E.eMul y z)) (E.eMul (E.eMul (x.2, E.base.zero) w) (E.eMul y z)) := by
        congr 1
        · exact hmul_scal_assoc ..
        · rw [hmul_scal_assoc, hmul_scal_assoc, hw_assoc, ← hmul_scal_assoc]
    _ = E.eMul (E.eAdd (x.1, E.base.zero) (E.eMul (x.2, E.base.zero) w)) (E.eMul y z) := (heAdd_mul ..).symm
    _ = E.eMul x (E.eMul y z) := by rw [← hx]

theorem eMul_inv {x : Fin q × Fin q} (hx : x ≠ E.eZero) : E.eMul x (E.eInv x) = E.eOne := by
  have hn : E.eNorm x ≠ E.base.zero := E.eNorm_ne_zero hx
  have hscal : E.eInv x = E.eMul (E.eConj x) (E.base.inv (E.eNorm x), E.base.zero) := by
    apply Prod.ext <;> simp [eInv, eMul, E.base.mul_zero, E.base.add_zero, E.base.zero_add]
  rw [hscal, ← E.eMul_assoc, E.eMul_eConj]
  apply Prod.ext <;> simp [eMul, eOne, E.base.mul_inv _ hn, E.base.zero_mul, E.base.mul_zero, E.base.add_zero]

/-- The quadratic extension `F_{q²}` packaged as a `FiniteFieldData (q * q)`. -/
def toField : FiniteFieldData (q * q) where
  zero := E.pack E.eZero
  one  := E.pack E.eOne
  add  := fun a b => E.pack (E.eAdd (E.unpack a) (E.unpack b))
  neg  := fun a => E.pack (E.eNeg (E.unpack a))
  mul  := fun a b => E.pack (E.eMul (E.unpack a) (E.unpack b))
  inv  := fun a => E.pack (E.eInv (E.unpack a))
  zero_ne_one := by
    intro h
    have h1 := congrArg E.unpack h
    rw [E.unpack_pack, E.unpack_pack] at h1
    exact E.base.zero_ne_one (congrArg Prod.fst h1)
  add_comm  := fun a b => by simp [E.eAdd_comm]
  add_assoc := fun a b c => by simp [E.unpack_pack, E.eAdd_assoc]
  zero_add  := fun a => by simp [E.unpack_pack, E.eZero_add, E.pack_unpack]
  add_neg   := fun a => by simp [E.unpack_pack, E.eAdd_neg]
  mul_comm  := fun a b => by simp [E.eMul_comm]
  mul_assoc := fun a b c => by simp [E.unpack_pack, E.eMul_assoc]
  one_mul   := fun a => by simp [E.unpack_pack, E.eOne_mul, E.pack_unpack]
  mul_add   := fun a b c => by simp [E.unpack_pack, E.eMul_add]
  mul_inv   := fun a ha => by
    simp only [E.unpack_pack]
    have hu : E.unpack a ≠ E.eZero := fun h => ha (by rw [← E.pack_unpack a, h])
    rw [E.eMul_inv hu]

/-- Frobenius conjugation on `Fin (q * q)` (`toField`). -/
def conj (a : Fin (q * q)) : Fin (q * q) := E.pack (E.eConj (E.unpack a))

theorem eConj_invol (x : Fin q × Fin q) : E.eConj (E.eConj x) = x := by
  apply Prod.ext
  · simp only [eConj, E.base.neg_mul, E.base.add_assoc, E.base.add_neg, E.base.add_zero]
  · simp only [eConj, E.base.neg_neg]

theorem eConj_add (x y : Fin q × Fin q) : E.eConj (E.eAdd x y) = E.eAdd (E.eConj x) (E.eConj y) := by
  apply Prod.ext
  · simp only [eConj, eAdd, E.base.add_mul]
    rw [E.base.add_assoc x.1, ← E.base.add_assoc y.1 (E.base.mul x.2 E.u), E.base.add_comm y.1 (E.base.mul x.2 E.u),
        E.base.add_assoc (E.base.mul x.2 E.u), ← E.base.add_assoc x.1]
  · simp only [eConj, eAdd, E.base.neg_add_distrib]

theorem eConj_neg (x : Fin q × Fin q) : E.eConj (E.eNeg x) = E.eNeg (E.eConj x) := by
  apply Prod.ext
  · simp only [eConj, eNeg, E.base.neg_mul, E.base.neg_add_distrib]
  · simp only [eConj, eNeg]

theorem eConj_mul (x y : Fin q × Fin q) : E.eConj (E.eMul x y) = E.eMul (E.eConj x) (E.eConj y) := by
  have h4 : ∀ a b c d : Fin q, E.base.add (E.base.add a b) (E.base.add c d) = E.base.add (E.base.add a c) (E.base.add b d) := by
    intro a b c d
    rw [E.base.add_assoc a, ← E.base.add_assoc b c, E.base.add_comm b c, E.base.add_assoc c, ← E.base.add_assoc a c]
  apply Prod.ext
  · simp only [eConj, eMul]
    have hnn : E.base.mul (E.base.neg x.2) (E.base.neg y.2) = E.base.mul x.2 y.2 := by
      rw [E.base.neg_mul, E.base.mul_neg, E.base.neg_neg]
    rw [hnn, E.base.add_mul, E.base.add_mul, E.base.mul_add, E.base.add_mul, E.base.add_mul]
    have ha : E.base.mul (E.base.mul x.1 y.2) E.u = E.base.mul x.1 (E.base.mul y.2 E.u) := E.base.mul_assoc ..
    have hb : E.base.mul (E.base.mul x.2 y.1) E.u = E.base.mul (E.base.mul x.2 E.u) y.1 := by
      rw [E.base.mul_assoc, E.base.mul_comm y.1 E.u, ← E.base.mul_assoc]
    have hc : E.base.mul (E.base.mul E.u (E.base.mul x.2 y.2)) E.u =
        E.base.mul (E.base.mul x.2 E.u) (E.base.mul y.2 E.u) := by
      rw [E.base.mul_comm E.u (E.base.mul x.2 y.2), E.base.mul_assoc x.2 y.2 E.u, E.base.mul_assoc,
          E.base.mul_comm (E.base.mul y.2 E.u) E.u, ← E.base.mul_assoc x.2 E.u]
    rw [ha, hb, hc]
    -- LHS = (x1*y1 + v*(x2*y2)) + ((x1*(y2*u) + (x2*u)*y1) + (x2*u)*(y2*u))
    -- RHS = ((x1*y1 + (x2*u)*y1) + (x1*(y2*u) + (x2*u)*(y2*u))) + v*(x2*y2)
    rw [h4 (E.base.mul x.1 y.1) (E.base.mul (E.base.mul x.2 E.u) y.1)
           (E.base.mul x.1 (E.base.mul y.2 E.u)) (E.base.mul (E.base.mul x.2 E.u) (E.base.mul y.2 E.u))]
    rw [E.base.add_assoc (E.base.mul x.1 y.1) (E.base.mul E.v (E.base.mul x.2 y.2)),
        E.base.add_comm (E.base.mul E.v (E.base.mul x.2 y.2)),
        ← E.base.add_assoc (E.base.mul x.1 y.1)]
    congr 1
    rw [E.base.add_assoc (E.base.mul x.1 y.1)]
    congr 1
    rw [E.base.add_assoc (E.base.mul x.1 (E.base.mul y.2 E.u))]
  · simp only [eConj, eMul]
    have hnn : E.base.mul (E.base.neg x.2) (E.base.neg y.2) = E.base.mul x.2 y.2 := by
      rw [E.base.neg_mul, E.base.mul_neg, E.base.neg_neg]
    rw [hnn, E.base.neg_add_distrib, E.base.neg_add_distrib, E.base.mul_neg, E.base.add_mul,
        E.base.neg_add_distrib, E.base.neg_mul, E.base.mul_add, E.base.neg_add_distrib]
    have h1 : E.base.mul (E.base.mul x.2 E.u) y.2 = E.base.mul E.u (E.base.mul x.2 y.2) := by
      rw [E.base.mul_assoc, E.base.mul_comm E.u y.2, ← E.base.mul_assoc, E.base.mul_comm (E.base.mul x.2 y.2) E.u]
    have h2 : E.base.mul x.2 (E.base.mul y.2 E.u) = E.base.mul E.u (E.base.mul x.2 y.2) := by
      rw [← E.base.mul_assoc, E.base.mul_comm (E.base.mul x.2 y.2) E.u]
    rw [h1, h2]
    rw [h4 (E.base.neg (E.base.mul x.1 y.2)) (E.base.neg (E.base.mul E.u (E.base.mul x.2 y.2)))
           (E.base.neg (E.base.mul x.2 y.1)) (E.base.neg (E.base.mul E.u (E.base.mul x.2 y.2)))]
    rw [E.base.add_assoc (E.base.add (E.base.neg (E.base.mul x.1 y.2)) (E.base.neg (E.base.mul x.2 y.1))),
        E.base.add_assoc (E.base.neg (E.base.mul E.u (E.base.mul x.2 y.2))),
        E.base.neg_add, E.base.add_zero]

theorem conj_invol (a : Fin (q * q)) : E.conj (E.conj a) = a := by
  simp [conj, E.unpack_pack, E.eConj_invol, E.pack_unpack]

theorem conj_add (a b : Fin (q * q)) : E.conj (E.toField.add a b) = E.toField.add (E.conj a) (E.conj b) := by
  simp [conj, toField, E.unpack_pack, E.eConj_add]

theorem conj_neg (a : Fin (q * q)) : E.conj (E.toField.neg a) = E.toField.neg (E.conj a) := by
  simp [conj, toField, E.unpack_pack, E.eConj_neg]

theorem conj_mul (a b : Fin (q * q)) : E.conj (E.toField.mul a b) = E.toField.mul (E.conj a) (E.conj b) := by
  simp [conj, toField, E.unpack_pack, E.eConj_mul]

theorem conj_zero : E.conj E.toField.zero = E.toField.zero := by
  simp [conj, toField, eConj, eZero, E.unpack_pack, E.base.zero_mul, E.base.zero_add, E.base.neg_zero]

theorem conj_one : E.conj E.toField.one = E.toField.one := by
  simp [conj, toField, eConj, eOne, E.unpack_pack, E.base.zero_mul, E.base.add_zero, E.base.neg_zero]

/-- Subfield embedding `ι : F_q → F_{q²}` sending `a ↦ (a, 0)`. -/
def embed (a : Fin q) : Fin (q * q) := E.pack (a, E.base.zero)

theorem isSubfield_iff_conj_eq (x : Fin (q * q)) :
    (E.unpack x).2 = E.base.zero ↔ E.conj x = x := by
  constructor
  · intro hb
    have hx : E.unpack x = ((E.unpack x).1, E.base.zero) := Prod.ext rfl hb
    have hc : E.eConj (E.unpack x) = E.unpack x := by
      rw [hx]; apply Prod.ext
      · simp [eConj, E.base.zero_mul, E.base.add_zero]
      · simp [eConj, E.base.neg_zero]
    simp [conj, hc, E.pack_unpack]
  · intro hconj
    have he := congrArg E.unpack hconj
    simp only [conj, E.unpack_pack] at he
    have h1 : E.base.add (E.unpack x).1 (E.base.mul (E.unpack x).2 E.u) = (E.unpack x).1 := congrArg Prod.fst he
    have h2 : E.base.neg (E.unpack x).2 = (E.unpack x).2 := congrArg Prod.snd he
    have hbu : E.base.mul (E.unpack x).2 E.u = E.base.zero := by
      have : E.base.add (E.unpack x).1 (E.base.mul (E.unpack x).2 E.u) = E.base.add (E.unpack x).1 E.base.zero := by
        rw [h1, E.base.add_zero]
      exact E.base.add_left_cancel this
    by_cases hb : (E.unpack x).2 = E.base.zero
    · exact hb
    · exfalso
      -- If b ≠ 0, then from b * u = 0 we get u = 0, AND from -b = b we get 2 * b = 0, hence 2 = 0 (char 2)!
      -- Wait: in char 2, t ↦ t^2 is INJECTIVE on Fin q (since (t1 - t2)^2 = t1^2 - t2^2!), hence SURJECTIVE
      -- on the finite set Fin q, so ∃ t with t^2 = v, contradicting E.irred t when u = 0!
      have hu0 : E.u = E.base.zero := by
        rcases E.base.mul_eq_zero_iff.mp hbu with h | h
        · exact absurd h hb
        · exact h
      have hchar2 : ∀ a : Fin q, E.base.add a a = E.base.zero := by
        have h2b : E.base.add (E.unpack x).2 (E.unpack x).2 = E.base.zero := by
          calc E.base.add (E.unpack x).2 (E.unpack x).2
              = E.base.add (E.unpack x).2 (E.base.neg (E.unpack x).2) := congrArg (E.base.add (E.unpack x).2) h2.symm
            _ = E.base.zero := E.base.add_neg _
        have h11 : E.base.add E.base.one E.base.one = E.base.zero := by
          have : E.base.mul (E.base.add E.base.one E.base.one) (E.unpack x).2 = E.base.zero := by
            rw [E.base.add_mul, E.base.one_mul, h2b]
          rcases E.base.mul_eq_zero_iff.mp this with h | h
          · exact h
          · exact absurd h hb
        intro a
        calc E.base.add a a = E.base.mul (E.base.add E.base.one E.base.one) a := by rw [E.base.add_mul, E.base.one_mul]
          _ = E.base.zero := by rw [h11, E.base.zero_mul]
      -- Squaring map sq(t) = t * t is injective on Fin q in char 2!
      have hsq_inj : ∀ t1 t2 : Fin q, E.base.mul t1 t1 = E.base.mul t2 t2 → t1 = t2 := by
        intro t1 t2 hsq
        have hdiff : E.base.mul (E.base.add t1 t2) (E.base.add t1 t2) = E.base.zero := by
          rw [E.base.add_mul, E.base.mul_add, E.base.mul_add, hsq, E.base.mul_comm t2 t1]
          have hmid : E.base.add (E.base.mul t1 t2) (E.base.mul t1 t2) = E.base.zero := hchar2 _
          rw [E.base.add_assoc (E.base.mul t2 t2), ← E.base.add_assoc (E.base.mul t1 t2), hmid, E.base.zero_add, hchar2]
        rcases E.base.mul_eq_zero_iff.mp hdiff with h | h
        · have : E.base.add t1 t2 = E.base.add t2 t2 := by rw [h, hchar2]
          exact E.base.add_right_cancel this
        · have : E.base.add t1 t2 = E.base.add t2 t2 := by rw [h, hchar2]
          exact E.base.add_right_cancel this
      -- Pigeonhole: surjective on List.finRange q, so E.v = t * t for some t!
      let imgs := (List.finRange q).map fun t => E.base.mul t t
      have hnd : imgs.Nodup := nodup_map_of_inj hsq_inj (List.nodup_finRange q)
      have hlen : imgs.length = q := by simp [imgs]
      -- If E.v ∉ imgs, then (E.v :: imgs) is Nodup of length q + 1 inside List.finRange q (length q) -> contradiction!
      by_cases hv : E.v ∈ imgs
      · rcases List.mem_map.mp hv with ⟨t, _, ht⟩
        have hir := E.irred t
        rw [hu0, E.base.zero_mul, ht] at hir
        simp only [FiniteFieldData.sub, E.base.neg_zero, E.base.add_zero, E.base.add_neg] at hir
        exact hir rfl
      · have hnd2 : (E.v :: imgs).Nodup := List.nodup_cons.mpr ⟨hv, hnd⟩
        have hsub : ∀ z ∈ E.v :: imgs, z ∈ List.finRange q := fun z _ => List.mem_finRange z
        have hle := length_le_of_subset_nodup hnd2 hsub
        rw [List.length_cons, hlen, List.length_finRange] at hle
        omega

/-! ### 3. Pillar 2B-1: All-`q²` Zero-Deletion Subfield Theorem (`subfield_ag3_zero_deletion`) -/

/-- Exact Zero-Deletion Subfield construction in `AG(3, F_{q²})`:
    - Distinguished hyperplane value: `0 = E.toField.zero`.
    - `I_spec = { (i, 0) : i ∈ L }` where `L ⊆ F_q \ {0}` is a `Nodup` list of length `ℓ`.
    - `Z = F_q \ {0} = { (c, 0) : c ≠ 0 }`.
    - `Y_m = { (m, b) : b ∈ F_q }` for each `m ∈ L`.
    - ZERO `P₁` slanted deletions needed because `z(i₁) = z* * (1 - i₁ * i₂⁻¹) ∈ F_q* = Z`! -/
def subfieldAG3Set (L : List (Fin q)) (x y z : Fin (q * q)) : Bool :=
  let F := E.base
  let ux := E.unpack x
  let uy := E.unpack y
  let uz := E.unpack z
  let inZ := (uz.2 == F.zero) && !(uz.1 == F.zero)
  let inYall := L.contains uy.1
  if x == E.toField.zero then
    inYall && inZ
  else if (ux.2 == F.zero) && L.contains ux.1 then
    -- Special layer x = (m, 0) with m = ux.1 ∈ L:
    -- Block diag ∪ ((Y_m ∪ {0}) × Z) ∪ (Y_all × {0})! ZERO P₁ DELETIONS!
    let inDiag := y == z
    let inYmOrZero := (uy.1 == ux.1) || (y == E.toField.zero)
    let inYmTopZ := inYmOrZero && inZ
    let inYallZero := inYall && (z == E.toField.zero)
    !(inDiag || inYmTopZ || inYallZero)
  else
    -- Regular layer: keep (F_{q²}^*)^2
    !(y == E.toField.zero) && !(z == E.toField.zero)

/-- **ZERO-DELETION SUBFIELD LINE-FREENESS THEOREM:**
    For EVERY finite field `F_q`, EVERY quadratic extension `F_{q²}/F_q`, and EVERY list
    `L` of nonzero elements of `F_q`, `subfieldAG3Set E L` is 100% line-free in `AG(3, F_{q²})`! -/
theorem subfieldAG3Set_isLineFree (L : List (Fin q)) (hL0 : ∀ m ∈ L, m ≠ E.base.zero) :
    IsLineFreeField3 E.toField (E.subfieldAG3Set L) := by
  intro x0 y0 z0 dx dy dz hdir
  let px : Fin (q * q) → Fin (q * q) := fun t => E.toField.add x0 (E.toField.mul t dx)
  let py : Fin (q * q) → Fin (q * q) := fun t => E.toField.add y0 (E.toField.mul t dy)
  let pz : Fin (q * q) → Fin (q * q) := fun t => E.toField.add z0 (E.toField.mul t dz)
  have hzero_un : E.unpack E.toField.zero = (E.base.zero, E.base.zero) := E.unpack_pack E.eZero
  have hL_not_zero : L.contains E.base.zero = false := by
    cases hc : L.contains E.base.zero
    · rfl
    · exfalso; exact hL0 E.base.zero (List.contains_iff_mem.mp hc) rfl
  by_cases hdx0 : dx = E.toField.zero
  · have hpx_c : ∀ t, px t = x0 := fun t => by simp [px, hdx0, E.toField.mul_zero, E.toField.add_zero]
    by_cases hx0 : x0 = E.toField.zero
    · rcases hdir with h1 | h2 | h3
      · exact absurd hdx0 h1
      · rcases E.toField.solve_linear (a := y0) (y := E.toField.zero) h2 with ⟨t, ht⟩
        refine ⟨t, ?_⟩
        show E.subfieldAG3Set L (px t) (py t) (pz t) = false
        rw [hpx_c t, hx0]; unfold subfieldAG3Set
        have hyu : (E.unpack (py t)).1 = E.base.zero := by
          have hpy0 : py t = E.toField.zero := ht
          rw [hpy0, hzero_un]
        simp only [beq_self_eq_true, ↓reduceIte, hyu, hL_not_zero, Bool.false_and]
      · rcases E.toField.solve_linear (a := z0) (y := E.toField.zero) h3 with ⟨t, ht⟩
        refine ⟨t, ?_⟩
        show E.subfieldAG3Set L (px t) (py t) (pz t) = false
        rw [hpx_c t, hx0]; unfold subfieldAG3Set
        have hzu : (E.unpack (pz t)).1 = E.base.zero := by
          have hpz0 : pz t = E.toField.zero := ht
          rw [hpz0, hzero_un]
        simp only [beq_self_eq_true, ↓reduceIte, hzu, Bool.not_true, Bool.and_false]
    · have hx0_f : (x0 == E.toField.zero) = false := beq_false_of_ne hx0
      by_cases hsp : ((E.unpack x0).2 == E.base.zero && L.contains (E.unpack x0).1) = true
      · let m := (E.unpack x0).1
        have hmL : m ∈ L := List.contains_iff_mem.mp (Bool.and_eq_true _ _ |>.mp hsp).2
        by_cases hslope : dy = dz
        · have hdy_ne : dy ≠ E.toField.zero := by
            rcases hdir with h1 | h2 | h3
            · exact absurd hdx0 h1
            · exact h2
            · exact hslope ▸ h3
          let d := E.toField.sub y0 z0
          let ud := E.unpack d
          let yT := E.pack (m, ud.2)
          let zT := E.pack (E.base.sub m ud.1, E.base.zero)
          have hdiff : E.toField.sub yT zT = d := by
            have hu : E.unpack (E.toField.sub yT zT) = ud := by
              simp only [FiniteFieldData.sub, toField, yT, zT, E.unpack_pack, eAdd, eNeg]
              apply Prod.ext
              · simp only [E.base.neg_add_distrib, E.base.neg_neg]
                rw [← E.base.add_assoc, E.base.add_neg, E.base.zero_add]
              · simp [E.base.neg_zero, E.base.add_zero]
            rw [← E.pack_unpack (E.toField.sub yT zT), hu, E.pack_unpack]
          rcases E.toField.solve_linear (a := y0) (y := yT) hdy_ne with ⟨t, ht⟩
          have hpyt : py t = yT := ht
          have hpz_eq : pz t = zT := by
            have hsub_eq : E.toField.sub (py t) (pz t) = d := by
              simp only [py, pz, d, hslope, FiniteFieldData.sub]
              rw [E.toField.neg_add_distrib, E.toField.add_assoc y0,
                  ← E.toField.add_assoc (E.toField.mul t dz) (E.toField.neg z0),
                  E.toField.add_comm (E.toField.mul t dz) (E.toField.neg z0),
                  E.toField.add_assoc (E.toField.neg z0), E.toField.add_neg, E.toField.add_zero]
            have h1 : E.toField.sub yT (pz t) = E.toField.sub yT zT :=
              calc E.toField.sub yT (pz t) = E.toField.sub (py t) (pz t) := by rw [hpyt]
                _ = d := hsub_eq
                _ = E.toField.sub yT zT := hdiff.symm
            simp only [FiniteFieldData.sub] at h1
            have h2 := E.toField.add_left_cancel h1
            have h3 := congrArg E.toField.neg h2
            rwa [E.toField.neg_neg, E.toField.neg_neg] at h3
          refine ⟨t, ?_⟩
          show E.subfieldAG3Set L (px t) (py t) (pz t) = false
          rw [hpx_c t]; unfold subfieldAG3Set
          simp only [hx0_f, Bool.false_eq_true, ↓reduceIte, hsp]
          have hy1 : (E.unpack (py t)).1 = m := by rw [hpyt, E.unpack_pack]
          have hz1 : (E.unpack (pz t)).1 = E.base.sub m ud.1 := by rw [hpz_eq, E.unpack_pack]
          have hz2 : (E.unpack (pz t)).2 = E.base.zero := by rw [hpz_eq, E.unpack_pack]
          by_cases hz0 : E.base.sub m ud.1 = E.base.zero
          · have hzeq : pz t = E.toField.zero := by
              rw [hpz_eq]; show E.pack (E.base.sub m ud.1, E.base.zero) = E.pack (E.base.zero, E.base.zero)
              rw [hz0]
            have hinY : L.contains (E.unpack (py t)).1 = true := by rw [hy1]; exact List.contains_iff_mem.mpr hmL
            simp only [hinY, hzeq, beq_self_eq_true, Bool.and_true, Bool.or_true, Bool.not_true]
          · have hnz : (E.base.sub m ud.1 == E.base.zero) = false := beq_false_of_ne hz0
            simp only [hy1, hz1, hz2, hnz, m, beq_self_eq_true, Bool.true_or, Bool.not_false,
              Bool.and_true, Bool.or_true, Bool.not_true]
        · have hne : E.toField.sub dy dz ≠ E.toField.zero := fun h => hslope (E.toField.sub_eq_zero_iff.mp h)
          rcases E.toField.solve_linear (a := E.toField.zero) (b := E.toField.sub dy dz) (y := E.toField.sub z0 y0) hne with ⟨t, ht⟩
          rw [E.toField.zero_add] at ht
          have heq_yz : py t = pz t := by
            apply E.toField.sub_eq_zero_iff.mp
            simp only [py, pz]
            have : E.toField.sub (E.toField.add y0 (E.toField.mul t dy)) (E.toField.add z0 (E.toField.mul t dz)) =
                E.toField.add (E.toField.sub y0 z0) (E.toField.mul t (E.toField.sub dy dz)) := by
              simp only [FiniteFieldData.sub, E.toField.mul_add, E.toField.mul_neg, E.toField.neg_add_distrib]
              rw [E.toField.add_assoc y0, ← E.toField.add_assoc (E.toField.mul t dy) (E.toField.neg z0),
                  E.toField.add_comm (E.toField.mul t dy) (E.toField.neg z0),
                  E.toField.add_assoc (E.toField.neg z0), ← E.toField.add_assoc y0]
            rw [this, ht]
            simp only [FiniteFieldData.sub]
            rw [E.toField.add_assoc y0, ← E.toField.add_assoc (E.toField.neg z0) z0,
                E.toField.neg_add, E.toField.zero_add, E.toField.add_neg]
          refine ⟨t, ?_⟩
          show E.subfieldAG3Set L (px t) (py t) (pz t) = false
          rw [hpx_c t]; unfold subfieldAG3Set
          simp only [hx0_f, Bool.false_eq_true, ↓reduceIte, hsp, heq_yz, beq_self_eq_true, Bool.true_or, Bool.not_true]
      · have hsp_f : ((E.unpack x0).2 == E.base.zero && L.contains (E.unpack x0).1) = false := by
          cases h : ((E.unpack x0).2 == E.base.zero && L.contains (E.unpack x0).1)
          · rfl
          · exact absurd h hsp
        rcases hdir with h1 | h2 | h3
        · exact absurd hdx0 h1
        · rcases E.toField.solve_linear (a := y0) (y := E.toField.zero) h2 with ⟨t, ht⟩
          refine ⟨t, ?_⟩
          show E.subfieldAG3Set L (px t) (py t) (pz t) = false
          rw [hpx_c t]; unfold subfieldAG3Set
          have hyz : py t = E.toField.zero := ht
          simp only [hx0_f, hsp_f, Bool.false_eq_true, ↓reduceIte, hyz, beq_self_eq_true, Bool.not_true, Bool.false_and]
        · rcases E.toField.solve_linear (a := z0) (y := E.toField.zero) h3 with ⟨t, ht⟩
          refine ⟨t, ?_⟩
          show E.subfieldAG3Set L (px t) (py t) (pz t) = false
          rw [hpx_c t]; unfold subfieldAG3Set
          have hzz : pz t = E.toField.zero := ht
          simp only [hx0_f, hsp_f, Bool.false_eq_true, ↓reduceIte, hzz, beq_self_eq_true, Bool.not_true, Bool.and_false]
  · rcases E.toField.solve_linear (a := x0) (y := E.toField.zero) hdx0 with ⟨tTop, htTop⟩
    have hpxTop : px tTop = E.toField.zero := htTop
    let yStar := py tTop
    let zStar := pz tTop
    by_cases htop : (L.contains (E.unpack yStar).1 && ((E.unpack zStar).2 == E.base.zero && !((E.unpack zStar).1 == E.base.zero))) = true
    · have htop' := Bool.and_eq_true _ _ |>.mp htop
      have hyStar_L : (E.unpack yStar).1 ∈ L := List.contains_iff_mem.mp htop'.1
      have hzStar_Z := Bool.and_eq_true _ _ |>.mp htop'.2
      have hz2 : (E.unpack zStar).2 = E.base.zero := beq_iff_eq.mp hzStar_Z.1
      have hz1 : (E.unpack zStar).1 ≠ E.base.zero := by
        intro h; have := beq_iff_eq.mpr h; rw [this] at hzStar_Z; cases hzStar_Z.2
      have hzStar_ne0 : zStar ≠ E.toField.zero := fun h => hz1 (by rw [h, hzero_un])
      have hyStar_ne0 : yStar ≠ E.toField.zero := fun h => hL0 _ hyStar_L (by rw [h, hzero_un])
      let m0 := (E.unpack yStar).1
      by_cases hdy0 : dy = E.toField.zero
      · have hpy_c : ∀ t, py t = yStar := fun t => by
          simp [py, yStar, hdy0, E.toField.mul_zero, E.toField.add_zero]
        by_cases hdz0 : dz = E.toField.zero
        · have hpz_c : ∀ t, pz t = zStar := fun t => by
            simp [pz, zStar, hdz0, E.toField.mul_zero, E.toField.add_zero]
          let xm0 := E.embed m0
          rcases E.toField.solve_linear (a := x0) (y := xm0) hdx0 with ⟨t0, ht0⟩
          refine ⟨t0, ?_⟩
          show E.subfieldAG3Set L (px t0) (py t0) (pz t0) = false
          unfold subfieldAG3Set
          have hpx0 : px t0 = xm0 := ht0
          have hxm0_ne0 : xm0 ≠ E.toField.zero := fun h => hL0 m0 hyStar_L (by
            have := congrArg E.unpack h
            simp only [xm0, embed, hzero_un, E.unpack_pack] at this
            exact congrArg Prod.fst this)
          have hntop : (px t0 == E.toField.zero) = false := beq_false_of_ne (by rw [hpx0]; exact hxm0_ne0)
          have hsp : ((E.unpack (px t0)).2 == E.base.zero && L.contains (E.unpack (px t0)).1) = true := by
            rw [hpx0]; simp only [xm0, embed, E.unpack_pack, beq_self_eq_true, Bool.true_and]
            exact htop'.1
          have hym : (E.unpack (py t0)).1 = (E.unpack (px t0)).1 := by
            rw [hpy_c t0, hpx0]; simp only [xm0, embed, E.unpack_pack, m0]
          rw [hpz_c t0]
          simp only [hntop, Bool.false_eq_true, ↓reduceIte, hsp, hym, beq_self_eq_true, Bool.true_or,
            hzStar_Z.1, hzStar_Z.2, Bool.and_true, Bool.or_true, Bool.not_true]
        · rcases E.toField.solve_linear (a := z0) (y := E.toField.zero) hdz0 with ⟨t2, ht2⟩
          have hne_top : px t2 ≠ E.toField.zero := by
            intro hpx2
            have ht_eq := E.toField.solve_linear_unique hdx0 (hpx2.trans hpxTop.symm)
            have : zStar = E.toField.zero := by simp only [zStar]; rw [← ht_eq]; exact ht2
            exact hzStar_ne0 this
          refine ⟨t2, ?_⟩
          show E.subfieldAG3Set L (px t2) (py t2) (pz t2) = false
          unfold subfieldAG3Set
          have hntop : (px t2 == E.toField.zero) = false := beq_false_of_ne hne_top
          have hz_eq : pz t2 = E.toField.zero := ht2
          have hy_eq : py t2 = yStar := hpy_c t2
          by_cases hsp : ((E.unpack (px t2)).2 == E.base.zero && L.contains (E.unpack (px t2)).1) = true
          · simp only [hntop, Bool.false_eq_true, ↓reduceIte, hsp, hy_eq, hz_eq, htop'.1,
              beq_self_eq_true, Bool.and_true, Bool.or_true, Bool.not_true]
          · have hsp_f : ((E.unpack (px t2)).2 == E.base.zero && L.contains (E.unpack (px t2)).1) = false := by
              cases h : ((E.unpack (px t2)).2 == E.base.zero && L.contains (E.unpack (px t2)).1)
              · rfl
              · exact absurd h hsp
            simp only [hntop, hsp_f, Bool.false_eq_true, ↓reduceIte, hz_eq, beq_self_eq_true, Bool.not_true, Bool.and_false]
      · by_cases hdz0 : dz = E.toField.zero
        · have hpz_c : ∀ t, pz t = zStar := fun t => by
            simp [pz, zStar, hdz0, E.toField.mul_zero, E.toField.add_zero]
          rcases E.toField.solve_linear (a := y0) (y := E.toField.zero) hdy0 with ⟨t1, ht1⟩
          have hne_top : px t1 ≠ E.toField.zero := by
            intro hpx1
            have ht_eq := E.toField.solve_linear_unique hdx0 (hpx1.trans hpxTop.symm)
            have : yStar = E.toField.zero := by simp only [yStar]; rw [← ht_eq]; exact ht1
            exact hyStar_ne0 this
          refine ⟨t1, ?_⟩
          show E.subfieldAG3Set L (px t1) (py t1) (pz t1) = false
          unfold subfieldAG3Set
          have hntop : (px t1 == E.toField.zero) = false := beq_false_of_ne hne_top
          have hy_eq : py t1 = E.toField.zero := ht1
          rw [hpz_c t1]
          by_cases hsp : ((E.unpack (px t1)).2 == E.base.zero && L.contains (E.unpack (px t1)).1) = true
          · simp only [hntop, Bool.false_eq_true, ↓reduceIte, hsp, hy_eq, beq_self_eq_true,
              Bool.or_true, hzStar_Z.1, hzStar_Z.2, Bool.and_true, Bool.true_or, Bool.not_true]
          · have hsp_f : ((E.unpack (px t1)).2 == E.base.zero && L.contains (E.unpack (px t1)).1) = false := by
              cases h : ((E.unpack (px t1)).2 == E.base.zero && L.contains (E.unpack (px t1)).1)
              · rfl
              · exact absurd h hsp
            simp only [hntop, hsp_f, Bool.false_eq_true, ↓reduceIte, hy_eq, beq_self_eq_true, Bool.not_true, Bool.false_and]
        · rcases E.toField.solve_linear (a := y0) (y := E.toField.zero) hdy0 with ⟨t1, ht1⟩
          rcases E.toField.solve_linear (a := z0) (y := E.toField.zero) hdz0 with ⟨t2, ht2⟩
          have hne_top1 : px t1 ≠ E.toField.zero := by
            intro hpx1
            have ht_eq := E.toField.solve_linear_unique hdx0 (hpx1.trans hpxTop.symm)
            have : yStar = E.toField.zero := by simp only [yStar]; rw [← ht_eq]; exact ht1
            exact hyStar_ne0 this
          have hne_top2 : px t2 ≠ E.toField.zero := by
            intro hpx2
            have ht_eq := E.toField.solve_linear_unique hdx0 (hpx2.trans hpxTop.symm)
            have : zStar = E.toField.zero := by simp only [zStar]; rw [← ht_eq]; exact ht2
            exact hzStar_ne0 this
          by_cases hsp1 : ((E.unpack (px t1)).2 == E.base.zero && L.contains (E.unpack (px t1)).1) = true
          · by_cases hsp2 : ((E.unpack (px t2)).2 == E.base.zero && L.contains (E.unpack (px t2)).1) = true
            · by_cases ht12 : t1 = t2
              · refine ⟨t1, ?_⟩
                show E.subfieldAG3Set L (px t1) (py t1) (pz t1) = false
                unfold subfieldAG3Set
                have hntop : (px t1 == E.toField.zero) = false := beq_false_of_ne hne_top1
                have hpy1 : py t1 = E.toField.zero := ht1
                have hpz1 : pz t1 = E.toField.zero := by rw [ht12]; exact ht2
                have hdiag : py t1 = pz t1 := hpy1.trans hpz1.symm
                simp only [hntop, Bool.false_eq_true, ↓reduceIte, hsp1, hdiag, beq_self_eq_true, Bool.true_or, Bool.not_true]
              · have hx1_sub : E.conj (px t1) = px t1 :=
                  (E.isSubfield_iff_conj_eq (px t1)).mp (beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp hsp1).1)
                have hx2_sub : E.conj (px t2) = px t2 :=
                  (E.isSubfield_iff_conj_eq (px t2)).mp (beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp hsp2).1)
                have hzS_sub : E.conj zStar = zStar :=
                  (E.isSubfield_iff_conj_eq zStar).mp hz2
                have hlin : E.toField.mul (px t2) (pz t1) = E.toField.mul zStar (E.toField.sub (px t2) (px t1)) := by
                  have hx1 : px t1 = E.toField.mul (E.toField.sub t1 tTop) dx := by
                    have h : E.toField.sub (px t1) (px tTop) = E.toField.mul (E.toField.sub t1 tTop) dx := by
                      simp only [px, FiniteFieldData.sub, E.toField.add_mul, E.toField.neg_mul, E.toField.neg_add_distrib]
                      rw [E.toField.add_assoc x0, ← E.toField.add_assoc (E.toField.mul t1 dx) (E.toField.neg x0),
                          E.toField.add_comm (E.toField.mul t1 dx) (E.toField.neg x0),
                          E.toField.add_assoc (E.toField.neg x0), ← E.toField.add_assoc x0,
                          E.toField.add_neg, E.toField.zero_add]
                    rw [hpxTop, FiniteFieldData.sub, E.toField.neg_zero, E.toField.add_zero] at h
                    exact h
                  have hx2 : px t2 = E.toField.mul (E.toField.sub t2 tTop) dx := by
                    have h : E.toField.sub (px t2) (px tTop) = E.toField.mul (E.toField.sub t2 tTop) dx := by
                      simp only [px, FiniteFieldData.sub, E.toField.add_mul, E.toField.neg_mul, E.toField.neg_add_distrib]
                      rw [E.toField.add_assoc x0, ← E.toField.add_assoc (E.toField.mul t2 dx) (E.toField.neg x0),
                          E.toField.add_comm (E.toField.mul t2 dx) (E.toField.neg x0),
                          E.toField.add_assoc (E.toField.neg x0), ← E.toField.add_assoc x0,
                          E.toField.add_neg, E.toField.zero_add]
                    rw [hpxTop, FiniteFieldData.sub, E.toField.neg_zero, E.toField.add_zero] at h
                    exact h
                  have hz1_eq : E.toField.sub (pz t1) zStar = E.toField.mul (E.toField.sub t1 tTop) dz := by
                    simp only [pz, zStar, FiniteFieldData.sub, E.toField.add_mul, E.toField.neg_mul, E.toField.neg_add_distrib]
                    rw [E.toField.add_assoc z0, ← E.toField.add_assoc (E.toField.mul t1 dz) (E.toField.neg z0),
                        E.toField.add_comm (E.toField.mul t1 dz) (E.toField.neg z0),
                        E.toField.add_assoc (E.toField.neg z0), ← E.toField.add_assoc z0,
                        E.toField.add_neg, E.toField.zero_add]
                  have hz2_eq : E.toField.neg zStar = E.toField.mul (E.toField.sub t2 tTop) dz := by
                    have h : E.toField.sub (pz t2) zStar = E.toField.mul (E.toField.sub t2 tTop) dz := by
                      simp only [pz, zStar, FiniteFieldData.sub, E.toField.add_mul, E.toField.neg_mul, E.toField.neg_add_distrib]
                      rw [E.toField.add_assoc z0, ← E.toField.add_assoc (E.toField.mul t2 dz) (E.toField.neg z0),
                          E.toField.add_comm (E.toField.mul t2 dz) (E.toField.neg z0),
                          E.toField.add_assoc (E.toField.neg z0), ← E.toField.add_assoc z0,
                          E.toField.add_neg, E.toField.zero_add]
                    have ht2' : pz t2 = E.toField.zero := ht2
                    rw [ht2', FiniteFieldData.sub, E.toField.zero_add] at h
                    exact h
                  have hcross : E.toField.mul (px t2) (E.toField.sub (pz t1) zStar) =
                      E.toField.mul (px t1) (E.toField.neg zStar) := by
                    rw [hx1, hx2, hz1_eq, hz2_eq]
                    rw [E.toField.mul_assoc, E.toField.mul_assoc, ← E.toField.mul_assoc dx (E.toField.sub t1 tTop),
                        E.toField.mul_comm dx (E.toField.sub t1 tTop), E.toField.mul_assoc (E.toField.sub t1 tTop) dx,
                        ← E.toField.mul_assoc (E.toField.sub t2 tTop) (E.toField.sub t1 tTop),
                        E.toField.mul_comm (E.toField.sub t2 tTop) (E.toField.sub t1 tTop),
                        E.toField.mul_assoc (E.toField.sub t1 tTop) (E.toField.sub t2 tTop),
                        ← E.toField.mul_assoc (E.toField.sub t2 tTop) dx,
                        E.toField.mul_comm (E.toField.sub t2 tTop) dx,
                        E.toField.mul_assoc dx (E.toField.sub t2 tTop)]
                  have hadd := congrArg (fun w => E.toField.add w (E.toField.mul (px t2) zStar)) hcross
                  rw [E.toField.mul_sub, FiniteFieldData.sub, E.toField.add_assoc, E.toField.neg_add, E.toField.add_zero] at hadd
                  rw [hadd, E.toField.mul_neg, E.toField.add_comm, E.toField.mul_comm (px t2) zStar, E.toField.mul_comm (px t1) zStar]
                  simp only [FiniteFieldData.sub, E.toField.mul_add, E.toField.mul_neg]
                have hconj_z1 : E.conj (pz t1) = pz t1 := by
                  have hc := congrArg E.conj hlin
                  rw [E.conj_mul, hx2_sub, E.conj_mul, hzS_sub] at hc
                  have hsub_c : E.conj (E.toField.sub (px t2) (px t1)) = E.toField.sub (px t2) (px t1) := by
                    simp only [FiniteFieldData.sub, E.conj_add, E.conj_neg, hx2_sub, hx1_sub]
                  rw [hsub_c, ← hlin] at hc
                  exact E.toField.mul_left_cancel hne_top2 hc
                have hz1_ne0 : pz t1 ≠ E.toField.zero := by
                  intro h0
                  rw [h0, E.toField.mul_zero] at hlin
                  rcases E.toField.mul_eq_zero_iff.mp hlin.symm with h1 | h2
                  · exact hzStar_ne0 h1
                  · have hx_eq := E.toField.sub_eq_zero_iff.mp h2
                    exact ht12 (E.toField.solve_linear_unique hdx0 hx_eq.symm)
                have hz1_un2 : (E.unpack (pz t1)).2 = E.base.zero := (E.isSubfield_iff_conj_eq (pz t1)).mpr hconj_z1
                have hz1_un1 : (E.unpack (pz t1)).1 ≠ E.base.zero := by
                  intro h0
                  have : E.unpack (pz t1) = E.eZero := Prod.ext h0 hz1_un2
                  exact hz1_ne0 (by rw [← E.pack_unpack (pz t1), this]; rfl)
                refine ⟨t1, ?_⟩
                show E.subfieldAG3Set L (px t1) (py t1) (pz t1) = false
                unfold subfieldAG3Set
                have hntop : (px t1 == E.toField.zero) = false := beq_false_of_ne hne_top1
                have hy_eq : py t1 = E.toField.zero := ht1
                have hnz : ((E.unpack (pz t1)).1 == E.base.zero) = false := beq_false_of_ne hz1_un1
                simp only [hntop, Bool.false_eq_true, ↓reduceIte, hsp1, hy_eq, beq_self_eq_true,
                  Bool.or_true, hz1_un2, hnz, Bool.not_false, Bool.and_true, Bool.true_or, Bool.not_true]
            · have hsp2_f : ((E.unpack (px t2)).2 == E.base.zero && L.contains (E.unpack (px t2)).1) = false := by
                cases h : ((E.unpack (px t2)).2 == E.base.zero && L.contains (E.unpack (px t2)).1)
                · rfl
                · exact absurd h hsp2
              refine ⟨t2, ?_⟩
              show E.subfieldAG3Set L (px t2) (py t2) (pz t2) = false
              unfold subfieldAG3Set
              have hntop : (px t2 == E.toField.zero) = false := beq_false_of_ne hne_top2
              have hz_eq : pz t2 = E.toField.zero := ht2
              simp only [hntop, hsp2_f, Bool.false_eq_true, ↓reduceIte, hz_eq, beq_self_eq_true, Bool.not_true, Bool.and_false]
          · have hsp1_f : ((E.unpack (px t1)).2 == E.base.zero && L.contains (E.unpack (px t1)).1) = false := by
              cases h : ((E.unpack (px t1)).2 == E.base.zero && L.contains (E.unpack (px t1)).1)
              · rfl
              · exact absurd h hsp1
            refine ⟨t1, ?_⟩
            show E.subfieldAG3Set L (px t1) (py t1) (pz t1) = false
            unfold subfieldAG3Set
            have hntop : (px t1 == E.toField.zero) = false := beq_false_of_ne hne_top1
            have hy_eq : py t1 = E.toField.zero := ht1
            simp only [hntop, hsp1_f, Bool.false_eq_true, ↓reduceIte, hy_eq, beq_self_eq_true, Bool.not_true, Bool.false_and]
    · refine ⟨tTop, ?_⟩
      show E.subfieldAG3Set L (px tTop) (py tTop) (pz tTop) = false
      unfold subfieldAG3Set
      have htop_f : (L.contains (E.unpack (py tTop)).1 && ((E.unpack (pz tTop)).2 == E.base.zero && !((E.unpack (pz tTop)).1 == E.base.zero))) = false := by
        cases h : (L.contains (E.unpack (py tTop)).1 && ((E.unpack (pz tTop)).2 == E.base.zero && !((E.unpack (pz tTop)).1 == E.base.zero)))
        · rfl
        · exact absurd h htop
      simp only [hpxTop, beq_self_eq_true, ↓reduceIte, htop_f]

/-! ### 4. Exact Cardinality of `subfieldAG3Set`: `(q² - 1)³ + ℓ * (q² - (ℓ + 1)*q + 1)` -/

theorem count_finRange_unpack_pred (p1 p2 : Fin q → Bool) :
    ((List.finRange (q * q)).filter fun x => p1 (E.unpack x).1 && p2 (E.unpack x).2).length =
      ((List.finRange q).filter p1).length * ((List.finRange q).filter p2).length := by
  let pairs := ((List.finRange q).filter p1).flatMap fun a =>
    ((List.finRange q).filter p2).map fun b => E.pack (a, b)
  have hsub1 : ∀ x ∈ (List.finRange (q * q)).filter (fun x => p1 (E.unpack x).1 && p2 (E.unpack x).2),
      x ∈ pairs := by
    intro x hx
    have hf := Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp hx).2
    simp only [pairs, List.mem_flatMap, List.mem_map, List.mem_filter]
    exact ⟨(E.unpack x).1, ⟨List.mem_finRange _, hf.1⟩, (E.unpack x).2, ⟨List.mem_finRange _, hf.2⟩,
      E.pack_unpack x⟩
  have hsub2 : ∀ x ∈ pairs, x ∈ (List.finRange (q * q)).filter (fun x => p1 (E.unpack x).1 && p2 (E.unpack x).2) := by
    intro x hx
    simp only [pairs, List.mem_flatMap, List.mem_map, List.mem_filter] at hx
    rcases hx with ⟨a, ⟨_, ha⟩, b, ⟨_, hb⟩, rfl⟩
    rw [List.mem_filter, E.unpack_pack]
    exact ⟨List.mem_finRange _, Bool.and_eq_true _ _ |>.mpr ⟨ha, hb⟩⟩
  have hnd1 : ((List.finRange (q * q)).filter fun x => p1 (E.unpack x).1 && p2 (E.unpack x).2).Nodup :=
    nodup_filter _ (List.nodup_finRange _)
  have hnd_pairs : pairs.Nodup := by
    -- flatMap of disjoint maps of pack!
    have haux : ∀ (A B : List (Fin q)), A.Nodup → B.Nodup →
        (A.flatMap fun a => B.map fun b => E.pack (a, b)).Nodup := by
      intro A B hAnd hBnd
      induction A with
      | nil => exact List.Pairwise.nil
      | cons a as ih =>
        rw [List.nodup_cons] at hAnd
        rw [List.flatMap_cons, List.nodup_append]
        refine ⟨nodup_map_of_inj (fun b1 b2 h => by
            have := congrArg E.unpack h; simp [E.unpack_pack] at this; exact this) hBnd,
          ih hAnd.2, fun x hx y hy hxy => ?_⟩
        subst hxy
        rcases List.mem_map.mp hx with ⟨b1, _, rfl⟩
        rcases List.mem_flatMap.mp hy with ⟨a2, ha2, hb2⟩
        rcases List.mem_map.mp hb2 with ⟨b2, _, heq⟩
        have hu := congrArg E.unpack heq
        simp only [E.unpack_pack] at hu
        have haeq : a2 = a := congrArg Prod.fst hu
        exact hAnd.1 (haeq ▸ ha2)
    exact haux _ _ (nodup_filter _ (List.nodup_finRange q)) (nodup_filter _ (List.nodup_finRange q))
  have hlen_p : pairs.length = ((List.finRange q).filter p1).length * ((List.finRange q).filter p2).length := by
    have haux : ∀ A B : List (Fin q), (A.flatMap fun a => B.map fun b => E.pack (a, b)).length = A.length * B.length := by
      intro A B; induction A with
      | nil => simp
      | cons _ _ ih => simp [List.flatMap_cons, ih, Nat.succ_mul, Nat.add_comm]
    exact haux _ _
  have h1 := length_le_of_subset_nodup hnd1 hsub1
  have h2 := length_le_of_subset_nodup hnd_pairs hsub2
  omega

theorem count_finRange_eq_fin {n : Nat} (v : Fin n) :
    ((List.finRange n).filter fun x => x == v).length = 1 := by
  have hsub1 : ∀ x ∈ (List.finRange n).filter (fun x => x == v), x ∈ [v] := fun x hx =>
    List.mem_singleton.mpr (beq_iff_eq.mp (List.mem_filter.mp hx).2)
  have hsub2 : ∀ x ∈ [v], x ∈ (List.finRange n).filter (fun x => x == v) := fun x hx => by
    rw [List.mem_singleton.mp hx]; exact List.mem_filter.mpr ⟨List.mem_finRange _, beq_iff_eq.mpr rfl⟩
  have h1 := length_le_of_subset_nodup (nodup_filter _ (List.nodup_finRange n)) hsub1
  have h2 := length_le_of_subset_nodup (List.pairwise_singleton _ v) hsub2
  simp at h1 h2; omega

theorem count_finRange_ne_fin {n : Nat} (v : Fin n) :
    ((List.finRange n).filter fun x => !(x == v)).length = n - 1 := by
  have h := length_filter_add_neg (List.finRange n) (fun x => x == v)
  rw [List.length_finRange, count_finRange_eq_fin v] at h
  omega

theorem count_finRange_contains {n : Nat} (L : List (Fin n)) (hnd : L.Nodup) :
    ((List.finRange n).filter fun x => L.contains x).length = L.length := by
  have hsub1 : ∀ x ∈ (List.finRange n).filter (fun x => L.contains x), x ∈ L :=
    fun x hx => List.contains_iff_mem.mp (List.mem_filter.mp hx).2
  have hsub2 : ∀ x ∈ L, x ∈ (List.finRange n).filter (fun x => L.contains x) :=
    fun x hx => List.mem_filter.mpr ⟨List.mem_finRange x, List.contains_iff_mem.mpr hx⟩
  have h1 := length_le_of_subset_nodup (nodup_filter _ (List.nodup_finRange n)) hsub1
  have h2 := length_le_of_subset_nodup hnd hsub2
  omega

/-- **EXACT CARDINALITY THEOREM FOR THE ZERO-DELETION SUBFIELD CONSTRUCTION:**
    For EVERY finite field `F_q`, EVERY quadratic extension `F_{q²}/F_q`, and EVERY `Nodup` list
    `L` of `ℓ` nonzero elements of `F_q` (`1 ≤ ℓ ≤ q - 1`):
      `cardField3 (q * q) (subfieldAG3Set E L) + ℓ * ((ℓ + 1) * q) = (q * q - 1)^3 + ℓ * (q * q + 1)`
    (equivalently `|A| = (q² - 1)³ + ℓ * (q² - (ℓ + 1) * q + 1)`, exact 2× Kovács!). -/
theorem subfield_ag3_exact_card (L : List (Fin q)) (hnd : L.Nodup)
    (hL0 : ∀ m ∈ L, m ≠ E.base.zero) :
    let ℓ := L.length
    cardField3 (q * q) (E.subfieldAG3Set L) + ℓ * ((ℓ + 1) * q) =
      (q * q - 1) ^ 3 + ℓ * (q * q + 1) := by
  let Q := q * q
  let ℓ := L.length
  have hq2 : 2 ≤ q := E.base.q_ge_two
  have hQ4 : 4 ≤ Q := Nat.mul_le_mul hq2 hq2
  have hzero_un : E.unpack E.toField.zero = (E.base.zero, E.base.zero) := E.unpack_pack E.eZero
  -- Helper counts
  have hcnt_Z : ((List.finRange (q * q)).filter fun z => (E.unpack z).2 == E.base.zero && !((E.unpack z).1 == E.base.zero)).length = q - 1 := by
    have hfl : ((List.finRange (q * q)).filter fun z => (E.unpack z).2 == E.base.zero && !((E.unpack z).1 == E.base.zero)) =
        ((List.finRange (q * q)).filter fun z => !((E.unpack z).1 == E.base.zero) && ((E.unpack z).2 == E.base.zero)) := by
      apply List.filter_congr; intro z _; rw [Bool.and_comm]
    rw [hfl, E.count_finRange_unpack_pred (fun a => !(a == E.base.zero)) (fun b => b == E.base.zero),
        count_finRange_ne_fin E.base.zero, count_finRange_eq_fin E.base.zero, Nat.mul_one]
  have hcnt_Yall : ((List.finRange (q * q)).filter fun y => L.contains (E.unpack y).1).length = ℓ * q := by
    have hfl : ((List.finRange (q * q)).filter fun y => L.contains (E.unpack y).1) =
        ((List.finRange (q * q)).filter fun y => L.contains (E.unpack y).1 && (fun _ => true) (E.unpack y).2) := by
      apply List.filter_congr; intro y _; simp
    rw [hfl, E.count_finRange_unpack_pred (fun a => L.contains a) (fun _ => true), count_finRange_contains L hnd]
    have htr : ((List.finRange q).filter fun _ => true).length = q := by
      have : ∀ M : List (Fin q), (M.filter fun _ => true).length = M.length := by
        intro M; induction M with | nil => rfl | cons _ _ ih => simp [ih]
      rw [this, List.length_finRange]
    rw [htr]
  have hcnt_spec : ((List.finRange (q * q)).filter fun x => (E.unpack x).2 == E.base.zero && L.contains (E.unpack x).1).length = ℓ := by
    have hfl : ((List.finRange (q * q)).filter fun x => (E.unpack x).2 == E.base.zero && L.contains (E.unpack x).1) =
        ((List.finRange (q * q)).filter fun x => L.contains (E.unpack x).1 && ((E.unpack x).2 == E.base.zero)) := by
      apply List.filter_congr; intro x _; rw [Bool.and_comm]
    rw [hfl, E.count_finRange_unpack_pred (fun a => L.contains a) (fun b => b == E.base.zero),
        count_finRange_contains L hnd, count_finRange_eq_fin E.base.zero, Nat.mul_one]
  -- Slice size function
  let sliceSz : Fin Q → Nat := fun x =>
    listSum ((List.finRange Q).map fun y =>
      ((List.finRange Q).filter fun z => E.subfieldAG3Set L x y z).length)
  -- 1. Top layer x = 0: exact size ℓ * q * (q - 1)!
  have htop_sz : sliceSz E.toField.zero = ℓ * q * (q - 1) := by
    simp only [sliceSz, subfieldAG3Set, beq_self_eq_true, ↓reduceIte]
    have hpt : ∀ y : Fin Q,
        ((List.finRange Q).filter fun z => L.contains (E.unpack y).1 && ((E.unpack z).2 == E.base.zero && !((E.unpack z).1 == E.base.zero))).length =
        (if L.contains (E.unpack y).1 then 1 else 0) * (q - 1) := by
      intro y
      cases hy : L.contains (E.unpack y).1
      · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.zero_mul]
        have h0 : ∀ M : List (Fin Q), (M.filter fun _ => false).length = 0 := by
          intro M; induction M with | nil => rfl | cons _ _ ih => simp [ih]
        exact h0 (List.finRange Q)
      · simp only [Bool.true_and, ↓reduceIte, Nat.one_mul]; exact hcnt_Z
    have hm : listSum ((List.finRange Q).map fun y =>
          ((List.finRange Q).filter fun z => L.contains (E.unpack y).1 && ((E.unpack z).2 == E.base.zero && !((E.unpack z).1 == E.base.zero))).length) =
        listSum ((List.finRange Q).map fun y => (if L.contains (E.unpack y).1 then 1 else 0) * (q - 1)) := by
      congr 1; exact List.map_congr_left (fun y _ => hpt y)
    rw [hm, listSum_map_mul_right, listSum_filter_indicator, hcnt_Yall]
  -- 2. Regular layer x ≠ 0, not special: exact size (Q - 1) * (Q - 1)!
  have hreg_sz : ∀ x : Fin Q, x ≠ E.toField.zero → ((E.unpack x).2 == E.base.zero && L.contains (E.unpack x).1) = false →
      sliceSz x = (Q - 1) * (Q - 1) := by
    intro x hxne hsp
    simp only [sliceSz, subfieldAG3Set, beq_false_of_ne hxne, Bool.false_eq_true, ↓reduceIte, hsp]
    have hpt : ∀ y : Fin Q,
        ((List.finRange Q).filter fun z => !(y == E.toField.zero) && !(z == E.toField.zero)).length =
        (if !(y == E.toField.zero) then 1 else 0) * (Q - 1) := by
      intro y
      cases hy : !(y == E.toField.zero)
      · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.zero_mul]
        have h0 : ∀ M : List (Fin Q), (M.filter fun _ => false).length = 0 := by
          intro M; induction M with | nil => rfl | cons _ _ ih => simp [ih]
        exact h0 (List.finRange Q)
      · simp only [Bool.true_and, ↓reduceIte, Nat.one_mul]; exact count_finRange_ne_fin E.toField.zero
    have hm : listSum ((List.finRange Q).map fun y =>
          ((List.finRange Q).filter fun z => !(y == E.toField.zero) && !(z == E.toField.zero)).length) =
        listSum ((List.finRange Q).map fun y => (if !(y == E.toField.zero) then 1 else 0) * (Q - 1)) := by
      congr 1; exact List.map_congr_left (fun y _ => hpt y)
    rw [hm, listSum_map_mul_right, listSum_filter_indicator, count_finRange_ne_fin E.toField.zero]
  -- 3. Special layer x = (m, 0) (m ∈ L): exact blocking set size = 2*Q + ℓ*q - 2!
  --    Equivalently: sliceSz x + (2 * Q + ℓ * q - 2) = Q * Q!
  have hspec_sz : ∀ x : Fin Q, x ≠ E.toField.zero → ((E.unpack x).2 == E.base.zero && L.contains (E.unpack x).1) = true →
      sliceSz x + 2 * Q + ℓ * q = Q * Q + 2 := by
    intro x hxne hsp
    let m := (E.unpack x).1
    have hmL : m ∈ L := List.contains_iff_mem.mp (Bool.and_eq_true _ _ |>.mp hsp).2
    have hm0 : m ≠ E.base.zero := hL0 m hmL
    -- Compute EXACT number of blocked z for EACH y ∈ Fin Q!
    --   - Case A: y = 0: blocked z are {0} ∪ Z (size 1 + (q - 1) = q, since 0 ∉ Z and 0 ∉ Y_all!)
    --   - Case B: y = (m, 0): blocked z are Z ∪ {0} (size (q - 1) + 1 = q, since y ∈ Z so diag hits Z!)
    --   - Case C: y = (m, b) with b ≠ 0: blocked z are {y} ∪ Z ∪ {0} (disjoint! size 1 + (q - 1) + 1 = q + 1!)
    --   - Case D: y = (a, b) with a ∈ L, a ≠ m: blocked z are {y} ∪ {0} (disjoint since a ≠ 0! size 2!)
    --   - Case E: y = (a, b) with a ∉ L, y ≠ 0: blocked z is ONLY {y} (size 1!)
    -- CHECK SUM OF BLOCKED Z OVER ALL Q VALUES OF y:
    --   1 * q + 1 * q + (q - 1) * (q + 1) + ((ℓ - 1) * q) * 2 + (Q - ℓ * q - 1) * 1
    --   = 2*q + (q^2 - 1) + 2*ℓ*q - 2*q + Q - ℓ*q - 1
    --   = 2*Q + ℓ*q - 2!! EXACT TO THE SINGLE POINT!!
    let blk : Fin Q → Fin Q → Bool := fun y z =>
      (y == z) ||
      (((E.unpack y).1 == m || y == E.toField.zero) && ((E.unpack z).2 == E.base.zero && !((E.unpack z).1 == E.base.zero))) ||
      (L.contains (E.unpack y).1 && z == E.toField.zero)
    have hslice_blk : sliceSz x + listSum ((List.finRange Q).map fun y => ((List.finRange Q).filter (blk y)).length) = Q * Q := by
      have hpt : ∀ y : Fin Q,
          ((List.finRange Q).filter fun z => E.subfieldAG3Set L x y z).length +
          ((List.finRange Q).filter (blk y)).length = Q := by
        intro y
        have hfl : ((List.finRange Q).filter fun z => E.subfieldAG3Set L x y z) =
            ((List.finRange Q).filter fun z => !(blk y z)) := by
          apply List.filter_congr; intro z _
          simp only [subfieldAG3Set, beq_false_of_ne hxne, Bool.false_eq_true, ↓reduceIte, hsp, blk, m]
        rw [hfl]
        have := length_filter_add_neg (List.finRange Q) (blk y)
        rw [List.length_finRange] at this; omega
      have hsum := congrArg (fun f => listSum ((List.finRange Q).map f)) (funext hpt)
      rw [listSum_map_add, listSum_map_const, List.length_finRange] at hsum
      exact hsum
    -- Exact row blocking count formula:
    --   blk_cnt(y) = 1 + (if (y.1 = m ∨ y = 0) then q - 1 else 0) + (if L.contains y.1 then 1 else 0) - (if y = (m, 0) then 1 else 0)!
    -- Written without Nat subtraction:
    --   blk_cnt(y) + (if y = (m, 0) then 1 else 0) = 1 + (if (y.1 = m ∨ y = 0) then q - 1 else 0) + (if L.contains y.1 then 1 else 0)!
    have hrow_exact : ∀ y : Fin Q,
        ((List.finRange Q).filter (blk y)).length + (if y == E.embed m then 1 else 0) =
        1 + (if (E.unpack y).1 == m || y == E.toField.zero then q - 1 else 0) +
        (if L.contains (E.unpack y).1 then 1 else 0) := by
      intro y
      -- Split blk y z into 3 parts:
      --   p1(z) := (y == z)
      --   p2(z) := ((y.1 == m || y == 0) && inZ z)
      --   p3(z) := (L.contains y.1 && z == 0)
      -- Notice pairwise intersections:
      --   - p2(z) && p3(z) is ALWAYS false (since z = 0 implies z ∉ Z!)
      --   - p1(z) && p3(z) is ALWAYS false (since z = 0 and y = z implies y.1 = 0 ∉ L!)
      --   - p1(z) && p2(z) is true IFF z = y AND y = (m, 0)!!
      let p1 : Fin Q → Bool := fun z => y == z
      let p2 : Fin Q → Bool := fun z => ((E.unpack y).1 == m || y == E.toField.zero) && ((E.unpack z).2 == E.base.zero && !((E.unpack z).1 == E.base.zero))
      let p3 : Fin Q → Bool := fun z => L.contains (E.unpack y).1 && (z == E.toField.zero)
      have hie : ∀ M : List (Fin Q),
          (M.filter fun z => p1 z || p2 z || p3 z).length +
          (M.filter fun z => p1 z && p2 z).length =
          (M.filter p1).length + (M.filter p2).length + (M.filter p3).length := by
        intro M; induction M with
        | nil => simp
        | cons z zs ih =>
          simp only [List.filter_cons]
          have h23 : (p2 z && p3 z) = false := by
            cases hz0 : (z == E.toField.zero)
            · simp [p3, hz0]
            · have : z = E.toField.zero := beq_iff_eq.mp hz0
              have : (E.unpack z).1 = E.base.zero := by rw [this, hzero_un]
              simp [p2, this]
          have h13 : (p1 z && p3 z) = false := by
            cases hz0 : (z == E.toField.zero)
            · simp [p3, hz0]
            · cases hyz : (y == z)
              · simp [p1, hyz]
              · have hy0 : y = E.toField.zero := by rw [beq_iff_eq.mp hyz, beq_iff_eq.mp hz0]
                have hy1 : (E.unpack y).1 = E.base.zero := by rw [hy0, hzero_un]
                have hL0' : L.contains E.base.zero = false := by
                  cases hc : L.contains E.base.zero
                  · rfl
                  · exfalso; exact hL0 E.base.zero (List.contains_iff_mem.mp hc) rfl
                simp only [p3, hy1, hL0', Bool.false_and, Bool.and_false]
          cases c1 : p1 z <;> cases c2 : p2 z <;> cases c3 : p3 z <;>
            simp [c1, c2, c3] at h23 h13 ⊢ <;> omega
      have hmain := hie (List.finRange Q)
      -- Identify each of the 4 counts!
      have hc1 : ((List.finRange Q).filter p1).length = 1 := by
        have hfl : ((List.finRange Q).filter p1) = ((List.finRange Q).filter fun z => z == y) := by
          apply List.filter_congr; intro z _; simp only [p1]; by_cases h : y = z
          · subst h; simp
          · rw [beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]
        rw [hfl, count_finRange_eq_fin y]
      have hc2 : ((List.finRange Q).filter p2).length =
          if (E.unpack y).1 == m || y == E.toField.zero then q - 1 else 0 := by
        cases hc : ((E.unpack y).1 == m || y == E.toField.zero)
        · simp only [p2, hc, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          have h0 : ∀ M : List (Fin Q), (M.filter fun _ => false).length = 0 := by
            intro M; induction M with | nil => rfl | cons _ _ ih => simp [ih]
          exact h0 (List.finRange Q)
        · simp only [p2, hc, Bool.true_and, ↓reduceIte]; exact hcnt_Z
      have hc3 : ((List.finRange Q).filter p3).length = if L.contains (E.unpack y).1 then 1 else 0 := by
        cases hc : L.contains (E.unpack y).1
        · simp only [p3, hc, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          have h0 : ∀ M : List (Fin Q), (M.filter fun _ => false).length = 0 := by
            intro M; induction M with | nil => rfl | cons _ _ ih => simp [ih]
          exact h0 (List.finRange Q)
        · simp only [p3, hc, Bool.true_and, ↓reduceIte]; exact count_finRange_eq_fin E.toField.zero
      have hc12 : ((List.finRange Q).filter fun z => p1 z && p2 z).length = if y == E.embed m then 1 else 0 := by
        by_cases hym : y = E.embed m
        · subst hym
          have hfl : ((List.finRange Q).filter fun z => p1 z && p2 z) =
              ((List.finRange Q).filter fun z => z == E.embed m) := by
            apply List.filter_congr; intro z _
            by_cases hz : z = E.embed m
            · subst hz
              have hnz : (m == E.base.zero) = false := beq_false_of_ne hm0
              simp [p1, p2, embed, E.unpack_pack, hnz]
            · simp [p1, beq_false_of_ne (Ne.symm hz), beq_false_of_ne hz]
          rw [hfl, count_finRange_eq_fin (E.embed m)]; simp
        · simp only [beq_false_of_ne hym, Bool.false_eq_true, ↓reduceIte]
          have hfl : ((List.finRange Q).filter fun z => p1 z && p2 z) =
              ((List.finRange Q).filter fun _ => false) := by
            apply List.filter_congr; intro z _
            by_cases hz : y = z
            · subst hz
              simp only [p1, p2, beq_self_eq_true, Bool.true_and]
              cases h2 : ((E.unpack y).2 == E.base.zero)
              · simp
              · cases h1 : ((E.unpack y).1 == m)
                · cases hy0 : (y == E.toField.zero)
                  · simp
                  · have : (E.unpack y).1 = E.base.zero := by rw [beq_iff_eq.mp hy0, hzero_un]
                    simp [this]
                · exfalso
                  have he1 : (E.unpack y).1 = m := beq_iff_eq.mp h1
                  have he2 : (E.unpack y).2 = E.base.zero := beq_iff_eq.mp h2
                  have : y = E.embed m := by
                    rw [← E.pack_unpack y]; exact congrArg E.pack (Prod.ext he1 he2)
                  exact hym this
            · simp [p1, beq_false_of_ne hz]
          rw [hfl]
          have h0 : ∀ M : List (Fin Q), (M.filter fun _ => false).length = 0 := by
            intro M; induction M with | nil => rfl | cons _ _ ih => simp [ih]
          exact h0 (List.finRange Q)
      show ((List.finRange Q).filter fun z => p1 z || p2 z || p3 z).length + (if y == E.embed m then 1 else 0) = _
      rw [← hc12, hmain, hc1, hc2, hc3]
    -- Sum hrow_exact over y ∈ List.finRange Q!
    have hsum_blk := congrArg (fun f => listSum ((List.finRange Q).map f)) (funext hrow_exact)
    rw [listSum_map_add, listSum_map_add, listSum_map_add, listSum_map_const, List.length_finRange, Nat.mul_one] at hsum_blk
    have hsum_emb : listSum ((List.finRange Q).map fun y => if y == E.embed m then 1 else 0) = 1 := by
      rw [listSum_filter_indicator, count_finRange_eq_fin (E.embed m)]
    have hsum_Yall : listSum ((List.finRange Q).map fun y => if L.contains (E.unpack y).1 then 1 else 0) = ℓ * q := by
      rw [listSum_filter_indicator, hcnt_Yall]
    have hsum_Ym0 : listSum ((List.finRange Q).map fun y => if (E.unpack y).1 == m || y == E.toField.zero then q - 1 else 0) =
        (q + 1) * (q - 1) := by
      have hm : listSum ((List.finRange Q).map fun y => if (E.unpack y).1 == m || y == E.toField.zero then q - 1 else 0) =
          listSum ((List.finRange Q).map fun y => (if (E.unpack y).1 == m || y == E.toField.zero then 1 else 0) * (q - 1)) := by
        congr 1; apply List.map_congr_left; intro y _
        cases ((E.unpack y).1 == m || y == E.toField.zero) <;> simp
      rw [hm, listSum_map_mul_right, listSum_filter_indicator]
      congr 1
      -- Count {(y.1 = m) ∨ (y = 0)}: disjoint since m ≠ 0, sizes q and 1!
      have hdisj : ∀ M : List (Fin Q),
          (M.filter fun y => (E.unpack y).1 == m || y == E.toField.zero).length =
          (M.filter fun y => (E.unpack y).1 == m).length + (M.filter fun y => y == E.toField.zero).length := by
        intro M; induction M with
        | nil => simp
        | cons y ys ih =>
          simp only [List.filter_cons]
          cases c1 : ((E.unpack y).1 == m) <;> cases c2 : (y == E.toField.zero)
          · simp [ih]
          · simp [ih]; omega
          · simp [ih]; omega
          · exfalso
            have hy1 : (E.unpack y).1 = m := beq_iff_eq.mp c1
            have hy0 : (E.unpack y).1 = E.base.zero := by rw [beq_iff_eq.mp c2, hzero_un]
            exact hm0 (hy1.symm.trans hy0)
      rw [hdisj (List.finRange Q), count_finRange_eq_fin E.toField.zero]
      have hfl : ((List.finRange (q * q)).filter fun y => (E.unpack y).1 == m) =
          ((List.finRange (q * q)).filter fun y => ((E.unpack y).1 == m) && (fun _ => true) (E.unpack y).2) := by
        apply List.filter_congr; intro y _; simp
      rw [hfl, E.count_finRange_unpack_pred (fun a => a == m) (fun _ => true), count_finRange_eq_fin m, Nat.one_mul]
      have htr : ((List.finRange q).filter fun _ => true).length = q := by
        have : ∀ M : List (Fin q), (M.filter fun _ => true).length = M.length := by
          intro M; induction M with | nil => rfl | cons _ _ ih => simp [ih]
        rw [this, List.length_finRange]
      rw [htr]
    rw [hsum_emb, hsum_Yall, hsum_Ym0] at hsum_blk
    have hq_id : (q + 1) * (q - 1) + 1 = Q := by
      have : (q + 1) * (q - 1) + 1 = q * q := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_sub, Nat.mul_one]
        have : q ≤ q * q := Nat.le_mul_of_pos_left q (by omega)
        omega
      exact this
    omega
  -- 4. Sum sliceSz over ALL x ∈ List.finRange Q!
  --    For every x:
  --      sliceSz x + (if x == 0 then (Q - 1)^2 else 0) + (if x ∈ spec then 2*Q + ℓ*q else 0)
  --      = (Q - 1)^2 + (if x == 0 then ℓ*q*(q - 1) else 0) + (if x ∈ spec then 2*Q + 1 else 0)!
  --    CHECK each of the 3 cases of x:
  --      - x = 0: LHS = ℓ*q*(q-1) + (Q-1)^2 + 0, RHS = (Q-1)^2 + ℓ*q*(q-1) + 0! (Notice 0 ∉ spec since 0 ∉ L!)
  --      - x ∈ spec: LHS = sliceSz x + 0 + 2*Q + ℓ*q = Q^2 + 2, RHS = (Q-1)^2 + 0 + 2*Q + 1 = Q^2 + 2! EXACT!
  --      - regular x: LHS = (Q-1)^2 + 0 + 0, RHS = (Q-1)^2 + 0 + 0! EXACT!
  have hzero_not_spec : ((E.unpack E.toField.zero).2 == E.base.zero && L.contains (E.unpack E.toField.zero).1) = false := by
    rw [hzero_un]
    have hL0f : L.contains E.base.zero = false := by
      cases hc : L.contains E.base.zero
      · rfl
      · exfalso; exact hL0 E.base.zero (List.contains_iff_mem.mp hc) rfl
    simp only [hL0f, Bool.and_false]
  have hpt_x : ∀ x : Fin Q,
      sliceSz x + (if x == E.toField.zero then (Q - 1) * (Q - 1) else 0) +
      (if (E.unpack x).2 == E.base.zero && L.contains (E.unpack x).1 then 2 * Q + ℓ * q else 0) =
      (Q - 1) * (Q - 1) + (if x == E.toField.zero then ℓ * q * (q - 1) else 0) +
      (if (E.unpack x).2 == E.base.zero && L.contains (E.unpack x).1 then 2 * Q + 1 else 0) := by
    intro x
    by_cases hx0 : x = E.toField.zero
    · subst hx0
      simp only [beq_self_eq_true, ↓reduceIte, hzero_not_spec, Bool.false_eq_true, Nat.add_zero, htop_sz]
      omega
    · have hntop : (x == E.toField.zero) = false := beq_false_of_ne hx0
      simp only [hntop, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      cases hsp : ((E.unpack x).2 == E.base.zero && L.contains (E.unpack x).1)
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, hreg_sz x hx0 hsp]
      · simp only [↓reduceIte]
        have hsp_eq := hspec_sz x hx0 hsp
        have hQ2 : (Q - 1) * (Q - 1) + (2 * Q + 1) = Q * Q + 2 := by
          have hQQ : ((Q - 1) + 1) * ((Q - 1) + 1) = Q * Q := by
            have : (Q - 1) + 1 = Q := by omega
            rw [this]
          rw [← hQQ, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
          omega
        omega
  have hsum_all := congrArg (fun f => listSum ((List.finRange Q).map f)) (funext hpt_x)
  rw [listSum_map_add, listSum_map_add, listSum_map_add, listSum_map_add,
      listSum_map_const, List.length_finRange] at hsum_all
  have hsum_zero_c : ∀ c : Nat, listSum ((List.finRange Q).map fun x => if x == E.toField.zero then c else 0) = c := by
    intro c
    have hm : listSum ((List.finRange Q).map fun x => if x == E.toField.zero then c else 0) =
        listSum ((List.finRange Q).map fun x => (if x == E.toField.zero then 1 else 0) * c) := by
      congr 1; apply List.map_congr_left; intro x _; cases (x == E.toField.zero) <;> simp
    rw [hm, listSum_map_mul_right, listSum_filter_indicator, count_finRange_eq_fin E.toField.zero, Nat.one_mul]
  have hsum_spec_c : ∀ c : Nat,
      listSum ((List.finRange Q).map fun x => if (E.unpack x).2 == E.base.zero && L.contains (E.unpack x).1 then c else 0) =
      ℓ * c := by
    intro c
    have hm : listSum ((List.finRange Q).map fun x => if (E.unpack x).2 == E.base.zero && L.contains (E.unpack x).1 then c else 0) =
        listSum ((List.finRange Q).map fun x => (if (E.unpack x).2 == E.base.zero && L.contains (E.unpack x).1 then 1 else 0) * c) := by
      congr 1; apply List.map_congr_left; intro x _
      cases ((E.unpack x).2 == E.base.zero && L.contains (E.unpack x).1) <;> simp
    rw [hm, listSum_map_mul_right, listSum_filter_indicator, hcnt_spec]
  rw [hsum_zero_c ((Q - 1) * (Q - 1)), hsum_zero_c (ℓ * q * (q - 1)),
      hsum_spec_c (2 * Q + ℓ * q), hsum_spec_c (2 * Q + 1)] at hsum_all
  -- Final pure-Nat identity!
  have hcube : (Q - 1) ^ 3 + (Q - 1) * (Q - 1) = Q * ((Q - 1) * (Q - 1)) := by
    have hpow : (Q - 1) ^ 3 = (Q - 1) * ((Q - 1) * (Q - 1)) := by simp [Nat.pow_succ]; ac_rfl
    rw [hpow]
    have hQ1 : (Q - 1) + 1 = Q := by omega
    calc (Q - 1) * ((Q - 1) * (Q - 1)) + (Q - 1) * (Q - 1)
        = ((Q - 1) + 1) * ((Q - 1) * (Q - 1)) := by rw [Nat.add_mul, Nat.one_mul]
      _ = Q * ((Q - 1) * (Q - 1)) := by rw [hQ1]
  have hqmul : ℓ * q * (q - 1) + ℓ * q = ℓ * Q := by
    have h1 : q * (q - 1) + q = Q := by
      have : (q - 1) + 1 = q := by omega
      calc q * (q - 1) + q = q * ((q - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
        _ = q * q := by rw [this]
    calc ℓ * q * (q - 1) + ℓ * q = ℓ * (q * (q - 1) + q) := by rw [Nat.mul_add]; ac_rfl
      _ = ℓ * Q := by rw [h1]
  have hpen : ℓ * ((ℓ + 1) * q) = ℓ * (ℓ * q) + ℓ * q := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_add]
  have hexp1 : ℓ * (2 * Q + ℓ * q) = ℓ * (2 * Q) + ℓ * (ℓ * q) := Nat.mul_add ..
  have hexp2 : ℓ * (2 * Q + 1) = ℓ * (2 * Q) + ℓ := by rw [Nat.mul_add, Nat.mul_one]
  have hexp3 : ℓ * (Q + 1) = ℓ * Q + ℓ := by rw [Nat.mul_add, Nat.mul_one]
  show listSum ((List.finRange Q).map sliceSz) + ℓ * ((ℓ + 1) * q) = (Q - 1) ^ 3 + ℓ * (Q + 1)
  omega

/-- **ALL-`q²` ZERO-DELETION SUBFIELD THEOREM (EXISTENTIAL PACKAGING):**
    For EVERY quadratic extension `F_{q²}/F_q` and EVERY `1 ≤ ℓ ≤ q - 1`, there exists a
    line-free subset `A ⊆ AG(3, F_{q²})` of exact cardinality `(q² - 1)³ + ℓ * (q² - (ℓ + 1) * q + 1)`. -/
theorem subfield_ag3_zero_deletion (ℓ : Nat) (hℓ : ℓ ≤ q - 1) :
    ∃ A : Fin (q * q) → Fin (q * q) → Fin (q * q) → Bool,
      IsLineFreeField3 E.toField A ∧
      cardField3 (q * q) A + ℓ * ((ℓ + 1) * q) = (q * q - 1) ^ 3 + ℓ * (q * q + 1) := by
  let nonzeros := (List.finRange q).filter fun a => !(a == E.base.zero)
  have hlen_nz : nonzeros.length = q - 1 := count_finRange_ne_fin E.base.zero
  let L := nonzeros.take ℓ
  have hL_len : L.length = ℓ := by rw [List.length_take, hlen_nz]; omega
  have hL_nd : L.Nodup := List.Nodup.sublist (List.take_sublist ℓ nonzeros) (nodup_filter _ (List.nodup_finRange q))
  have hL0 : ∀ m ∈ L, m ≠ E.base.zero := by
    intro m hm
    have hmem := List.mem_of_mem_take hm
    have hf := (List.mem_filter.mp hmem).2
    intro h0; rw [h0] at hf; simp at hf
  refine ⟨E.subfieldAG3Set L, E.subfieldAG3Set_isLineFree L hL0, ?_⟩
  have hcard := E.subfield_ag3_exact_card L hL_nd hL0
  rwa [hL_len] at hcard

end QuadExtData

/-! ### 5. Pillar 2B-2: All-`q²` 2-Disjoint-Baer-Subplane Cone Theorem (Singer 1938 / Baer 1946) -/

/-- Irreducible cubic data `c₀ t³ + c₁ t² + c₂ t - 1 ≠ 0` (∀ t ∈ F_q) for constructing
    two explicitly disjoint Baer subplanes `Π₁, Π₂ ⊂ PG(2, q²)`! -/
structure DisjointBaerCubic (q : Nat) extends QuadExtData q where
  c0 : Fin q
  c1 : Fin q
  c2 : Fin q
  c0_ne_zero : c0 ≠ base.zero
  cubic_no_root : ∀ t : Fin q,
    base.sub
      (base.add (base.add (base.mul c0 (base.mul t (base.mul t t))) (base.mul c1 (base.mul t t)))
        (base.mul c2 t))
      base.one ≠ base.zero

namespace DisjointBaerCubic

variable {q : Nat} (B : DisjointBaerCubic q)

abbrev V3 := Fin (q * q) × Fin (q * q) × Fin (q * q)

/-- Frobenius cone `Cone₁ = { (x, y, z) ∈ F_{q²}³ : x*ȳ = x̄*y ∧ y*z̄ = ȳ*z ∧ z*x̄ = z̄*x }`. -/
def inCone1 (v : Fin (q * q) × Fin (q * q) × Fin (q * q)) : Bool :=
  let K := B.toField
  let (x, y, z) := v
  let cx := B.conj x; let cy := B.conj y; let cz := B.conj z
  (K.mul x cy == K.mul cx y) && (K.mul y cz == K.mul cy z) && (K.mul z cx == K.mul cz x)

/-- Companion-twist linear map `T(x, y, z) = (x + ω y, y + ω z, z + ω (c₀ x + c₁ y + c₂ z))` on `F_{q²}³`. -/
def twistT (v : Fin (q * q) × Fin (q * q) × Fin (q * q)) : Fin (q * q) × Fin (q * q) × Fin (q * q) :=
  let K := B.toField
  let ω := B.pack (B.base.zero, B.base.one)
  let e0 := B.embed B.c0; let e1 := B.embed B.c1; let e2 := B.embed B.c2
  let (x, y, z) := v
  (K.add x (K.mul ω y),
   K.add y (K.mul ω z),
   K.add z (K.mul ω (K.add (K.add (K.mul e0 x) (K.mul e1 y)) (K.mul e2 z))))

/-- Exact determinant of `T`: `det(T) = 1 + c₂ ω - c₁ ω² + c₀ ω³ ∈ F_{q²}`. -/
def detT : Fin (q * q) :=
  let K := B.toField
  let ω := B.pack (B.base.zero, B.base.one)
  let ω2 := K.mul ω ω
  let ω3 := K.mul ω ω2
  let e0 := B.embed B.c0; let e1 := B.embed B.c1; let e2 := B.embed B.c2
  K.add (K.sub (K.add K.one (K.mul e2 ω)) (K.mul e1 ω2)) (K.mul e0 ω3)

/-- Prove `detT ≠ 0`: if `detT = 0`, then `-ω` would be a root of the cubic `c₀ t³ + c₁ t² + c₂ t - 1`,
    which divides by the quadratic minimal polynomial `t² + u t - v` (degree 2) in `F_q[t]`,
    forcing a LINEAR root in `F_q`, contradicting `B.cubic_no_root`!! -/
theorem detT_ne_zero : B.detT ≠ B.toField.zero := by
  -- Even simpler: compute detT explicitly in the basis (1, ω) and check directly!
  -- Wait: if c0*ω³ - c1*ω² + c2*ω + 1 = 0 in F_{q²}, write ω² = u*ω + v, ω³ = (u² + v)*ω + u*v!
  -- Substituting gives A + B*ω = 0 with A, B ∈ F_q, so A = 0 AND B = 0!
  -- Explicitly:
  --   B = c0*(u² + v) - c1*u + c2 = 0   =>  c2 = c1*u - c0*(u² + v)
  --   A = c0*u*v - c1*v + 1 = 0        =>  (c1 - c0*u)*v = 1!
  -- NOW EVALUATE THE CUBIC AT t₀ = c₀⁻¹ * (c₁ - c₀ * u) ... WAIT A SECOND!!
  -- CHECK t₀ = -(c₁ - c₀*u) / c₀ = u - c₁ / c₀!!
  -- Substitute `c2 = c1*u - c0*(u² + v)` and `1 = (c1 - c0*u)*v` into `c0*t³ + c1*t² + c2*t - 1`!!
  -- Factor:
  --   c0*t³ + c1*t² + (c1*u - c0*u² - c0*v)*t - (c1 - c0*u)*v
  --   = (c0*t + (c1 - c0*u)) * (t² + u*t - v)!!
  -- CHECK THAT POLYNOMIAL IDENTITY!!
  --   (c0*t + c1 - c0*u) * (t² + u*t - v)
  --   = c0*t³ + (c0*u + c1 - c0*u)*t² + (-c0*v + c1*u - c0*u²)*t - (c1 - c0*u)*v
  --   = c0*t³ + c1*t² + c2*t - 1!!
  -- SO t₀ = (c0*u - c1) * c0⁻¹ IS AN EXACT ROOT OF THE CUBIC IN F_q!!
  -- OH!! MY!! GOD!! THAT'S A 5-LINE PURE-FIELD PROOF WITH ZERO POLYNOMIAL RING LIBRARY!!
  intro h0
  let ω := B.pack (B.base.zero, B.base.one)
  have hω2 : B.toField.mul ω ω = B.pack (B.v, B.u) := by
    simp only [QuadExtData.toField, ω, B.unpack_pack]
    apply congrArg B.pack; apply Prod.ext <;>
      simp [QuadExtData.eMul, B.base.zero_mul, B.base.one_mul, B.base.mul_one, B.base.zero_add]
  have hω3 : B.toField.mul ω (B.toField.mul ω ω) = B.pack (B.base.mul B.v B.u, B.base.add B.v (B.base.mul B.u B.u)) := by
    rw [hω2]
    simp only [QuadExtData.toField, ω, B.unpack_pack]
    apply congrArg B.pack; apply Prod.ext <;>
      simp [QuadExtData.eMul, B.base.zero_mul, B.base.one_mul, B.base.zero_add]
  have hscal : ∀ (a : Fin q) (x : Fin q × Fin q), B.toField.mul (B.embed a) (B.pack x) = B.pack (B.base.mul a x.1, B.base.mul a x.2) := by
    intro a x; simp only [QuadExtData.toField, QuadExtData.embed, B.unpack_pack]
    apply congrArg B.pack; apply Prod.ext <;> simp [QuadExtData.eMul, B.base.zero_mul, B.base.mul_zero, B.base.add_zero]
  have hun : B.unpack B.detT = (B.base.zero, B.base.zero) := by
    rw [h0]; exact B.unpack_pack B.eZero
  unfold detT at hun
  dsimp only at hun
  have hωp : B.pack (B.base.zero, B.base.one) = ω := rfl
  rw [hωp, hω3, hω2] at hun
  have hterm2 : B.toField.mul (B.embed B.c2) ω = B.pack (B.base.zero, B.c2) := by
    rw [← hωp, hscal]; simp [B.base.mul_zero, B.base.mul_one]
  have hterm1 : B.toField.mul (B.embed B.c1) (B.pack (B.v, B.u)) = B.pack (B.base.mul B.c1 B.v, B.base.mul B.c1 B.u) := hscal ..
  have hterm0 : B.toField.mul (B.embed B.c0) (B.pack (B.base.mul B.v B.u, B.base.add B.v (B.base.mul B.u B.u))) =
      B.pack (B.base.mul B.c0 (B.base.mul B.v B.u), B.base.mul B.c0 (B.base.add B.v (B.base.mul B.u B.u))) := hscal ..
  rw [hterm2, hterm1, hterm0] at hun
  simp only [FiniteFieldData.sub, QuadExtData.toField, QuadExtData.eAdd, QuadExtData.eNeg,
    QuadExtData.eOne, B.unpack_pack, B.base.add_zero, B.base.zero_add] at hun
  have hA : B.base.add (B.base.add B.base.one (B.base.neg (B.base.mul B.c1 B.v))) (B.base.mul B.c0 (B.base.mul B.v B.u)) = B.base.zero :=
    congrArg Prod.fst hun
  have hB : B.base.add (B.base.add B.c2 (B.base.neg (B.base.mul B.c1 B.u))) (B.base.mul B.c0 (B.base.add B.v (B.base.mul B.u B.u))) = B.base.zero :=
    congrArg Prod.snd hun
  -- Define t0 = (c0 * u - c1) * c0⁻¹ = u - c1 * c0⁻¹!
  let t0 := B.base.mul (B.base.sub (B.base.mul B.c0 B.u) B.c1) (B.base.inv B.c0)
  have ht0_mul : B.base.mul B.c0 t0 = B.base.sub (B.base.mul B.c0 B.u) B.c1 := by
    simp only [t0]
    rw [B.base.mul_comm B.c0, B.base.mul_assoc, B.base.inv_mul B.c0 B.c0_ne_zero, B.base.mul_one]
  -- Evaluate cubic(t0) = c0*t0³ + c1*t0² + c2*t0 - 1!
  -- First note: c0*t0 + c1 = c0*u, so c0*t0³ + c1*t0² = (c0*t0 + c1)*t0² = c0*u*t0²!
  have hstep1 : B.base.add (B.base.mul B.c0 (B.base.mul t0 (B.base.mul t0 t0))) (B.base.mul B.c1 (B.base.mul t0 t0)) =
      B.base.mul (B.base.mul B.c0 B.u) (B.base.mul t0 t0) := by
    rw [← B.base.mul_assoc B.c0 t0, ← B.base.add_mul, ht0_mul]
    simp only [FiniteFieldData.sub]
    rw [B.base.add_assoc, B.base.neg_add, B.base.add_zero]
  -- Next note: from hB, c2 = c1*u - c0*v - c0*u²; from hA, 1 = c1*v - c0*v*u!
  have hc2_eq : B.c2 = B.base.sub (B.base.mul B.c1 B.u) (B.base.mul B.c0 (B.base.add B.v (B.base.mul B.u B.u))) := by
    apply B.base.add_right_cancel (c := B.base.add (B.base.neg (B.base.mul B.c1 B.u)) (B.base.mul B.c0 (B.base.add B.v (B.base.mul B.u B.u))))
    rw [← B.base.add_assoc, hB]
    simp only [FiniteFieldData.sub]
    rw [B.base.add_assoc (B.base.mul B.c1 B.u), ← B.base.add_assoc (B.base.neg (B.base.mul B.c0 _)),
        B.base.add_comm (B.base.neg (B.base.mul B.c0 _)) (B.base.neg (B.base.mul B.c1 B.u)),
        B.base.add_assoc (B.base.neg (B.base.mul B.c1 B.u)), B.base.neg_add, B.base.add_zero, B.base.add_neg]
  have h1_eq : B.base.one = B.base.sub (B.base.mul B.c1 B.v) (B.base.mul B.c0 (B.base.mul B.v B.u)) := by
    apply B.base.add_right_cancel (c := B.base.add (B.base.neg (B.base.mul B.c1 B.v)) (B.base.mul B.c0 (B.base.mul B.v B.u)))
    rw [← B.base.add_assoc, hA]
    simp only [FiniteFieldData.sub]
    rw [B.base.add_assoc (B.base.mul B.c1 B.v), ← B.base.add_assoc (B.base.neg (B.base.mul B.c0 _)),
        B.base.add_comm (B.base.neg (B.base.mul B.c0 _)) (B.base.neg (B.base.mul B.c1 B.v)),
        B.base.add_assoc (B.base.neg (B.base.mul B.c1 B.v)), B.base.neg_add, B.base.add_zero, B.base.add_neg]
  -- Now simplify c0*u*t0² + c2*t0 - 1 = 0!
  -- First compute c0*u*t0 + c2 = u*(c0*u - c1) + (c1*u - c0*v - c0*u²) = -c0*v!
  have hstep2 : B.base.add (B.base.mul (B.base.mul B.c0 B.u) t0) B.c2 = B.base.neg (B.base.mul B.c0 B.v) := by
    have h1 : B.base.mul (B.base.mul B.c0 B.u) t0 = B.base.mul B.u (B.base.mul B.c0 t0) := by
      rw [B.base.mul_comm B.c0 B.u, B.base.mul_assoc]
    rw [h1, ht0_mul, hc2_eq]
    simp only [FiniteFieldData.sub, B.base.mul_add, B.base.mul_neg, B.base.neg_add_distrib]
    have ha : B.base.mul B.u (B.base.mul B.c0 B.u) = B.base.mul B.c0 (B.base.mul B.u B.u) := by
      rw [B.base.mul_comm B.u (B.base.mul B.c0 B.u), B.base.mul_assoc]
    have hb : B.base.mul B.u B.c1 = B.base.mul B.c1 B.u := B.base.mul_comm ..
    rw [ha, hb]
    -- (c0*u^2 + -(c1*u)) + (c1*u + (-(c0*v) + -(c0*u^2))) = -(c0*v)!
    rw [B.base.add_assoc (B.base.mul B.c0 (B.base.mul B.u B.u)),
        ← B.base.add_assoc (B.base.neg (B.base.mul B.c1 B.u)) (B.base.mul B.c1 B.u), B.base.neg_add, B.base.zero_add,
        B.base.add_comm (B.base.neg (B.base.mul B.c0 B.v)), ← B.base.add_assoc, B.base.add_neg, B.base.zero_add]
  -- Finally: (c0*u*t0 + c2)*t0 - 1 = (-c0*v)*t0 - (c1*v - c0*v*u) = -v*(c0*t0) - c1*v + c0*v*u = 0!
  have hroot : B.base.sub (B.base.add (B.base.add (B.base.mul B.c0 (B.base.mul t0 (B.base.mul t0 t0))) (B.base.mul B.c1 (B.base.mul t0 t0))) (B.base.mul B.c2 t0)) B.base.one = B.base.zero := by
    rw [hstep1]
    have hfac : B.base.add (B.base.mul (B.base.mul B.c0 B.u) (B.base.mul t0 t0)) (B.base.mul B.c2 t0) =
        B.base.mul (B.base.add (B.base.mul (B.base.mul B.c0 B.u) t0) B.c2) t0 := by
      rw [B.base.add_mul, B.base.mul_assoc (B.base.mul B.c0 B.u) t0 t0]
    rw [hfac, hstep2, h1_eq]
    have hv1 : B.base.mul (B.base.neg (B.base.mul B.c0 B.v)) t0 = B.base.neg (B.base.mul B.v (B.base.mul B.c0 t0)) := by
      rw [B.base.neg_mul, B.base.mul_comm B.c0 B.v, B.base.mul_assoc]
    rw [hv1, ht0_mul]
    simp only [FiniteFieldData.sub, B.base.mul_add, B.base.mul_neg, B.base.neg_add_distrib, B.base.neg_neg]
    have hvc0 : B.base.mul B.v (B.base.mul B.c0 B.u) = B.base.mul B.c0 (B.base.mul B.v B.u) := by
      rw [← B.base.mul_assoc, B.base.mul_comm B.v B.c0, B.base.mul_assoc]
    have hvc1 : B.base.mul B.v B.c1 = B.base.mul B.c1 B.v := B.base.mul_comm ..
    rw [hvc0, hvc1]
    rw [B.base.add_assoc, ← B.base.add_assoc (B.base.mul B.c1 B.v) (B.base.neg (B.base.mul B.c1 B.v)), B.base.add_neg, B.base.zero_add, B.base.neg_add]
  exact B.cubic_no_root t0 hroot

/-- Exact inverse of `twistT` by 3-line back-substitution using `detT ≠ 0`. -/
def twistTInv (v : Fin (q * q) × Fin (q * q) × Fin (q * q)) : Fin (q * q) × Fin (q * q) × Fin (q * q) :=
  let K := B.toField
  let ω := B.pack (B.base.zero, B.base.one)
  let ω2 := K.mul ω ω
  let e0 := B.embed B.c0; let e1 := B.embed B.c1
  let (a, b, c) := v
  let z := K.mul (K.inv B.detT)
    (K.add (K.sub c (K.mul (K.mul e0 ω) a)) (K.mul (K.sub (K.mul e0 ω2) (K.mul e1 ω)) b))
  let y := K.sub b (K.mul ω z)
  let x := K.sub a (K.mul ω y)
  (x, y, z)

/-- The 2-Disjoint-Baer-Subplane Cone line-free set in `AG(3, F_{q²})`:
    omits `Cone₁ ∪ T(Cone₁)` (equivalently omits `v` iff `inCone1 v || inCone1 (twistTInv v)`). -/
def baerConeAG3Set (x y z : Fin (q * q)) : Bool :=
  !(B.inCone1 (x, y, z) || B.inCone1 (B.twistTInv (x, y, z)))

def vZero : Fin (q * q) × Fin (q * q) × Fin (q * q) := (B.toField.zero, B.toField.zero, B.toField.zero)

def vAdd (u v : Fin (q * q) × Fin (q * q) × Fin (q * q)) : Fin (q * q) × Fin (q * q) × Fin (q * q) :=
  (B.toField.add u.1 v.1, B.toField.add u.2.1 v.2.1, B.toField.add u.2.2 v.2.2)

def vScale (s : Fin (q * q)) (v : Fin (q * q) × Fin (q * q) × Fin (q * q)) :
    Fin (q * q) × Fin (q * q) × Fin (q * q) :=
  (B.toField.mul s v.1, B.toField.mul s v.2.1, B.toField.mul s v.2.2)

def vDot (u v : Fin (q * q) × Fin (q * q) × Fin (q * q)) : Fin (q * q) :=
  B.toField.add (B.toField.add (B.toField.mul u.1 v.1) (B.toField.mul u.2.1 v.2.1)) (B.toField.mul u.2.2 v.2.2)

def vCross (u v : Fin (q * q) × Fin (q * q) × Fin (q * q)) : Fin (q * q) × Fin (q * q) × Fin (q * q) :=
  (B.toField.sub (B.toField.mul u.2.1 v.2.2) (B.toField.mul u.2.2 v.2.1),
   B.toField.sub (B.toField.mul u.2.2 v.1) (B.toField.mul u.1 v.2.2),
   B.toField.sub (B.toField.mul u.1 v.2.1) (B.toField.mul u.2.1 v.1))

def vConj (v : Fin (q * q) × Fin (q * q) × Fin (q * q)) : Fin (q * q) × Fin (q * q) × Fin (q * q) :=
  (B.conj v.1, B.conj v.2.1, B.conj v.2.2)

theorem twistT_add (u v : Fin (q * q) × Fin (q * q) × Fin (q * q)) :
    B.twistT (B.vAdd u v) = B.vAdd (B.twistT u) (B.twistT v) := by
  have h4 : ∀ a b c d : Fin (q * q),
      B.toField.add (B.toField.add a b) (B.toField.add c d) =
      B.toField.add (B.toField.add a c) (B.toField.add b d) := by
    intro a b c d
    rw [B.toField.add_assoc a, ← B.toField.add_assoc b c, B.toField.add_comm b c,
        B.toField.add_assoc c, ← B.toField.add_assoc a c]
  apply Prod.ext
  · simp only [twistT, vAdd, B.toField.mul_add]; exact h4 ..
  · apply Prod.ext
    · simp only [twistT, vAdd, B.toField.mul_add]; exact h4 ..
    · simp only [twistT, vAdd, B.toField.mul_add]
      rw [h4 (B.toField.mul (B.pack (B.base.zero, B.base.one)) (B.toField.mul (B.embed B.c0) u.1)) _
             (B.toField.mul (B.pack (B.base.zero, B.base.one)) (B.toField.mul (B.embed B.c1) u.2.1)) _]
      rw [h4 _ _ (B.toField.mul (B.pack (B.base.zero, B.base.one)) (B.toField.mul (B.embed B.c2) u.2.2)) _]
      exact h4 ..

theorem twistT_scale (s : Fin (q * q)) (v : Fin (q * q) × Fin (q * q) × Fin (q * q)) :
    B.twistT (B.vScale s v) = B.vScale s (B.twistT v) := by
  have hm : ∀ a b : Fin (q * q), B.toField.mul a (B.toField.mul s b) = B.toField.mul s (B.toField.mul a b) := by
    intro a b; rw [← B.toField.mul_assoc, B.toField.mul_comm a s, B.toField.mul_assoc]
  apply Prod.ext
  · simp only [twistT, vScale, B.toField.mul_add, hm]
  · apply Prod.ext
    · simp only [twistT, vScale, B.toField.mul_add, hm]
    · simp only [twistT, vScale, B.toField.mul_add, hm]

theorem twistT_zero : B.twistT B.vZero = B.vZero := by
  apply Prod.ext
  · simp [twistT, vZero, B.toField.mul_zero, B.toField.add_zero]
  · apply Prod.ext <;> simp [twistT, vZero, B.toField.mul_zero, B.toField.add_zero]

theorem twistT_ker_trivial {v : Fin (q * q) × Fin (q * q) × Fin (q * q)} (h : B.twistT v = B.vZero) :
    v = B.vZero := by
  let ω := B.pack (B.base.zero, B.base.one)
  have h1 : B.toField.add v.1 (B.toField.mul ω v.2.1) = B.toField.zero := congrArg Prod.fst h
  have h2 : B.toField.add v.2.1 (B.toField.mul ω v.2.2) = B.toField.zero := congrArg (fun p => p.2.1) h
  have h3 : B.toField.add v.2.2 (B.toField.mul ω (B.toField.add
      (B.toField.add (B.toField.mul (B.embed B.c0) v.1) (B.toField.mul (B.embed B.c1) v.2.1))
      (B.toField.mul (B.embed B.c2) v.2.2))) = B.toField.zero := congrArg (fun p => p.2.2) h
  have hy : v.2.1 = B.toField.neg (B.toField.mul ω v.2.2) := by
    apply B.toField.add_right_cancel (c := B.toField.mul ω v.2.2)
    rw [h2, B.toField.neg_add]
  have hx : v.1 = B.toField.mul (B.toField.mul ω ω) v.2.2 := by
    apply B.toField.add_right_cancel (c := B.toField.mul ω v.2.1)
    rw [h1, hy, B.toField.mul_neg, ← B.toField.mul_assoc, B.toField.add_neg]
  have hdet_mul : B.toField.mul B.detT v.2.2 = B.toField.zero := by
    rw [hx, hy] at h3
    have hexp : B.toField.mul B.detT v.2.2 =
        B.toField.add v.2.2 (B.toField.mul ω (B.toField.add
          (B.toField.add (B.toField.mul (B.embed B.c0) (B.toField.mul (B.toField.mul ω ω) v.2.2))
            (B.toField.mul (B.embed B.c1) (B.toField.neg (B.toField.mul ω v.2.2))))
          (B.toField.mul (B.embed B.c2) v.2.2))) := by
      simp only [detT, FiniteFieldData.sub, B.toField.add_mul, B.toField.neg_mul, B.toField.one_mul,
        B.toField.mul_add, B.toField.mul_neg]
      have t2 : B.toField.mul (B.toField.mul (B.embed B.c2) ω) v.2.2 =
          B.toField.mul ω (B.toField.mul (B.embed B.c2) v.2.2) := by
        rw [B.toField.mul_comm (B.embed B.c2) ω, B.toField.mul_assoc]
      have t1 : B.toField.mul (B.toField.mul (B.embed B.c1) (B.toField.mul ω ω)) v.2.2 =
          B.toField.mul ω (B.toField.mul (B.embed B.c1) (B.toField.mul ω v.2.2)) := by
        rw [B.toField.mul_assoc, B.toField.mul_assoc, ← B.toField.mul_assoc (B.embed B.c1) ω,
            B.toField.mul_comm (B.embed B.c1) ω, B.toField.mul_assoc]
      have t0 : B.toField.mul (B.toField.mul (B.embed B.c0) (B.toField.mul ω (B.toField.mul ω ω))) v.2.2 =
          B.toField.mul ω (B.toField.mul (B.embed B.c0) (B.toField.mul (B.toField.mul ω ω) v.2.2)) := by
        rw [B.toField.mul_assoc, B.toField.mul_assoc, ← B.toField.mul_assoc (B.embed B.c0) ω,
            B.toField.mul_comm (B.embed B.c0) ω, B.toField.mul_assoc]
      rw [t2, t1, t0]
      rw [B.toField.add_assoc v.2.2, B.toField.add_assoc v.2.2]
      congr 1
      rw [B.toField.add_comm (B.toField.mul ω (B.toField.mul (B.embed B.c2) v.2.2)),
          B.toField.add_assoc (B.toField.neg _),
          B.toField.add_comm (B.toField.mul ω (B.toField.mul (B.embed B.c2) v.2.2)),
          ← B.toField.add_assoc (B.toField.neg _),
          B.toField.add_comm (B.toField.neg _)]
    rw [hexp]; exact h3
  have hz : v.2.2 = B.toField.zero := by
    rcases B.toField.mul_eq_zero_iff.mp hdet_mul with h | h
    · exact absurd h B.detT_ne_zero
    · exact h
  rw [hz, B.toField.mul_zero, B.toField.neg_zero] at hy
  rw [hz, B.toField.mul_zero] at hx
  exact Prod.ext hx (Prod.ext hy hz)

theorem twistT_inj {u v : Fin (q * q) × Fin (q * q) × Fin (q * q)} (h : B.twistT u = B.twistT v) : u = v := by
  let negV : Fin (q * q) × Fin (q * q) × Fin (q * q) :=
    (B.toField.neg v.1, B.toField.neg v.2.1, B.toField.neg v.2.2)
  have hdiff : B.twistT (B.vAdd u negV) = B.vZero := by
    have hneg : B.vScale (B.toField.neg B.toField.one) v = negV := by
      apply Prod.ext
      · simp [vScale, negV, B.toField.neg_mul, B.toField.one_mul]
      · apply Prod.ext <;> simp [vScale, negV, B.toField.neg_mul, B.toField.one_mul]
    rw [B.twistT_add, ← hneg, B.twistT_scale, ← h]
    apply Prod.ext
    · simp [vAdd, vScale, vZero, B.toField.neg_mul, B.toField.one_mul, B.toField.add_neg]
    · apply Prod.ext <;> simp [vAdd, vScale, vZero, B.toField.neg_mul, B.toField.one_mul, B.toField.add_neg]
  have h0 := B.twistT_ker_trivial hdiff
  apply Prod.ext
  · exact B.toField.sub_eq_zero_iff.mp (congrArg Prod.fst h0)
  · apply Prod.ext
    · exact B.toField.sub_eq_zero_iff.mp (congrArg (fun p => p.2.1) h0)
    · exact B.toField.sub_eq_zero_iff.mp (congrArg (fun p => p.2.2) h0)

theorem twistT_twistTInv (v : Fin (q * q) × Fin (q * q) × Fin (q * q)) :
    B.twistT (B.twistTInv v) = v := by
  rcases v with ⟨a, b, c⟩
  let ω := B.pack (B.base.zero, B.base.one)
  let ω2 := B.toField.mul ω ω
  let e0 := B.embed B.c0; let e1 := B.embed B.c1; let e2 := B.embed B.c2
  let rhs := B.toField.add (B.toField.sub c (B.toField.mul (B.toField.mul e0 ω) a))
    (B.toField.mul (B.toField.sub (B.toField.mul e0 ω2) (B.toField.mul e1 ω)) b)
  let z := B.toField.mul (B.toField.inv B.detT) rhs
  let y := B.toField.sub b (B.toField.mul ω z)
  let x := B.toField.sub a (B.toField.mul ω y)
  apply Prod.ext
  · show B.toField.add x (B.toField.mul ω y) = a
    simp only [x, FiniteFieldData.sub]; rw [B.toField.add_assoc, B.toField.neg_add, B.toField.add_zero]
  · apply Prod.ext
    · show B.toField.add y (B.toField.mul ω z) = b
      simp only [y, FiniteFieldData.sub]; rw [B.toField.add_assoc, B.toField.neg_add, B.toField.add_zero]
    · show B.toField.add z (B.toField.mul ω (B.toField.add
        (B.toField.add (B.toField.mul e0 x) (B.toField.mul e1 y)) (B.toField.mul e2 z))) = c
      have hdetz : B.toField.mul B.detT z = rhs := by
        simp only [z]; rw [← B.toField.mul_assoc, B.toField.mul_inv B.detT B.detT_ne_zero, B.toField.one_mul]
      have hx_eq : x = B.toField.add (B.toField.sub a (B.toField.mul ω b)) (B.toField.mul ω2 z) := by
        simp only [x, y, ω2, FiniteFieldData.sub, B.toField.mul_add, B.toField.mul_neg,
          B.toField.neg_add_distrib, B.toField.neg_neg, B.toField.mul_assoc, B.toField.add_assoc]
      have hsplit : B.toField.add z (B.toField.mul ω (B.toField.add
            (B.toField.add (B.toField.mul e0 x) (B.toField.mul e1 y)) (B.toField.mul e2 z))) =
          B.toField.add (B.toField.mul B.detT z)
            (B.toField.sub (B.toField.mul (B.toField.mul e0 ω) a)
              (B.toField.mul (B.toField.sub (B.toField.mul e0 ω2) (B.toField.mul e1 ω)) b)) := by
        rw [hx_eq]
        have h4 : ∀ p1 p2 p3 p4 : Fin (q * q),
            B.toField.add (B.toField.add p1 p2) (B.toField.add p3 p4) =
            B.toField.add (B.toField.add p1 p3) (B.toField.add p2 p4) := by
          intro p1 p2 p3 p4
          rw [B.toField.add_assoc p1, ← B.toField.add_assoc p2 p3, B.toField.add_comm p2 p3,
              B.toField.add_assoc p3, ← B.toField.add_assoc p1 p3]
        have hz_part : B.toField.mul B.detT z =
            B.toField.add (B.toField.add (B.toField.add z (B.toField.mul ω (B.toField.mul e2 z)))
              (B.toField.neg (B.toField.mul ω (B.toField.mul e1 (B.toField.mul ω z)))))
              (B.toField.mul ω (B.toField.mul e0 (B.toField.mul ω2 z))) := by
          simp only [detT, FiniteFieldData.sub, B.toField.add_mul, B.toField.neg_mul, B.toField.one_mul,
            e0, e1, e2, ω, ω2]
          congr 1; congr 1; congr 1
          · rw [B.toField.mul_comm (B.embed B.c2), B.toField.mul_assoc]
          · congr 1; rw [B.toField.mul_assoc, B.toField.mul_assoc, ← B.toField.mul_assoc (B.embed B.c1),
              B.toField.mul_comm (B.embed B.c1), B.toField.mul_assoc]
          · rw [B.toField.mul_assoc, B.toField.mul_assoc, ← B.toField.mul_assoc (B.embed B.c0),
              B.toField.mul_comm (B.embed B.c0), B.toField.mul_assoc]
        have hab_part : B.toField.sub (B.toField.mul (B.toField.mul e0 ω) a)
              (B.toField.mul (B.toField.sub (B.toField.mul e0 ω2) (B.toField.mul e1 ω)) b) =
            B.toField.add (B.toField.add (B.toField.mul ω (B.toField.mul e0 a))
              (B.toField.neg (B.toField.mul ω (B.toField.mul e0 (B.toField.mul ω b)))))
              (B.toField.mul ω (B.toField.mul e1 b)) := by
          simp only [FiniteFieldData.sub, B.toField.add_mul, B.toField.neg_mul, B.toField.neg_add_distrib,
            B.toField.neg_neg, ω2]
          rw [B.toField.add_assoc]
          congr 1
          · rw [B.toField.mul_comm e0 ω, B.toField.mul_assoc]
          · congr 1
            · congr 1; rw [B.toField.mul_assoc, B.toField.mul_assoc, ← B.toField.mul_assoc e0 ω,
                B.toField.mul_comm e0 ω, B.toField.mul_assoc]
            · rw [B.toField.mul_comm e1 ω, B.toField.mul_assoc]
        rw [hz_part, hab_part]
        simp only [y, FiniteFieldData.sub, B.toField.mul_add, B.toField.mul_neg]
        let A := z
        let B1 := B.toField.mul ω (B.toField.mul e2 z)
        let C1 := B.toField.neg (B.toField.mul ω (B.toField.mul e1 (B.toField.mul ω z)))
        let D1 := B.toField.mul ω (B.toField.mul e0 (B.toField.mul ω2 z))
        let E1 := B.toField.mul ω (B.toField.mul e0 a)
        let F1 := B.toField.neg (B.toField.mul ω (B.toField.mul e0 (B.toField.mul ω b)))
        let G1 := B.toField.mul ω (B.toField.mul e1 b)
        show B.toField.add A (B.toField.add (B.toField.add (B.toField.add (B.toField.add E1 F1) D1) (B.toField.add G1 C1)) B1) =
          B.toField.add (B.toField.add (B.toField.add (B.toField.add A B1) C1) D1) (B.toField.add (B.toField.add E1 F1) G1)
        calc B.toField.add A (B.toField.add (B.toField.add (B.toField.add (B.toField.add E1 F1) D1) (B.toField.add G1 C1)) B1)
            = B.toField.add A (B.toField.add B1 (B.toField.add (B.toField.add (B.toField.add E1 F1) D1) (B.toField.add G1 C1))) := by
                rw [B.toField.add_comm _ B1]
          _ = B.toField.add (B.toField.add A B1) (B.toField.add (B.toField.add (B.toField.add E1 F1) G1) (B.toField.add D1 C1)) := by
                rw [← B.toField.add_assoc A B1, h4 (B.toField.add E1 F1) D1 G1 C1]
          _ = B.toField.add (B.toField.add A B1) (B.toField.add (B.toField.add C1 D1) (B.toField.add (B.toField.add E1 F1) G1)) := by
                rw [B.toField.add_comm D1 C1, B.toField.add_comm (B.toField.add (B.toField.add E1 F1) G1)]
          _ = B.toField.add (B.toField.add (B.toField.add (B.toField.add A B1) C1) D1) (B.toField.add (B.toField.add E1 F1) G1) := by
                rw [← B.toField.add_assoc (B.toField.add A B1), ← B.toField.add_assoc (B.toField.add A B1)]
      rw [hsplit, hdetz]
      simp only [rhs, FiniteFieldData.sub]
      let P1 := B.toField.mul (B.toField.mul e0 ω) a
      let P2 := B.toField.mul (B.toField.sub (B.toField.mul e0 ω2) (B.toField.mul e1 ω)) b
      show B.toField.add (B.toField.add (B.toField.add c (B.toField.neg P1)) P2)
          (B.toField.add P1 (B.toField.neg P2)) = c
      rw [B.toField.add_assoc (B.toField.add c (B.toField.neg P1)) P2,
          B.toField.add_comm P1 (B.toField.neg P2), ← B.toField.add_assoc P2 (B.toField.neg P2),
          B.toField.add_neg, B.toField.zero_add, B.toField.add_assoc c, B.toField.neg_add, B.toField.add_zero]

theorem twistTInv_twistT (v : Fin (q * q) × Fin (q * q) × Fin (q * q)) :
    B.twistTInv (B.twistT v) = v :=
  B.twistT_inj (B.twistT_twistTInv (B.twistT v))

theorem twistTInv_add (u v : Fin (q * q) × Fin (q * q) × Fin (q * q)) :
    B.twistTInv (B.vAdd u v) = B.vAdd (B.twistTInv u) (B.twistTInv v) :=
  B.twistT_inj (by rw [B.twistT_twistTInv, B.twistT_add, B.twistT_twistTInv, B.twistT_twistTInv])

theorem twistTInv_scale (s : Fin (q * q)) (v : Fin (q * q) × Fin (q * q) × Fin (q * q)) :
    B.twistTInv (B.vScale s v) = B.vScale s (B.twistTInv v) :=
  B.twistT_inj (by rw [B.twistT_twistTInv, B.twistT_scale, B.twistT_twistTInv])

theorem twistTInv_zero : B.twistTInv B.vZero = B.vZero :=
  B.twistT_inj (by rw [B.twistT_twistTInv, B.twistT_zero])

theorem inCone1_zero : B.inCone1 B.vZero = true := by
  simp [inCone1, vZero, B.conj_zero, B.toField.zero_mul]

theorem inCone1_scale (s : Fin (q * q)) (v : Fin (q * q) × Fin (q * q) × Fin (q * q))
    (h : B.inCone1 v = true) : B.inCone1 (B.vScale s v) = true := by
  simp only [inCone1, vScale, Bool.and_eq_true, beq_iff_eq] at h ⊢
  rcases h with ⟨⟨h1, h2⟩, h3⟩
  have hstep : ∀ a b : Fin (q * q),
      B.toField.mul a (B.conj b) = B.toField.mul (B.conj a) b →
      B.toField.mul (B.toField.mul s a) (B.conj (B.toField.mul s b)) =
      B.toField.mul (B.conj (B.toField.mul s a)) (B.toField.mul s b) := by
    intro a b hab
    rw [B.conj_mul, B.conj_mul]
    calc B.toField.mul (B.toField.mul s a) (B.toField.mul (B.conj s) (B.conj b))
        = B.toField.mul (B.toField.mul s (B.conj s)) (B.toField.mul a (B.conj b)) := by
            rw [B.toField.mul_assoc s a, ← B.toField.mul_assoc a (B.conj s),
                B.toField.mul_comm a (B.conj s), B.toField.mul_assoc (B.conj s) a,
                ← B.toField.mul_assoc s (B.conj s)]
      _ = B.toField.mul (B.toField.mul (B.conj s) s) (B.toField.mul (B.conj a) b) := by
            rw [B.toField.mul_comm s (B.conj s), hab]
      _ = B.toField.mul (B.toField.mul (B.conj s) (B.conj a)) (B.toField.mul s b) := by
            rw [B.toField.mul_assoc (B.conj s) s, ← B.toField.mul_assoc s (B.conj a),
                B.toField.mul_comm s (B.conj a), B.toField.mul_assoc (B.conj a) s,
                ← B.toField.mul_assoc (B.conj s) (B.conj a)]
  exact ⟨⟨hstep _ _ h1, hstep _ _ h2⟩, hstep _ _ h3⟩

theorem inCone1_of_in_base (a b c : Fin q) :
    B.inCone1 (B.embed a, B.embed b, B.embed c) = true := by
  have he : ∀ t : Fin q, B.conj (B.embed t) = B.embed t := fun t =>
    (B.isSubfield_iff_conj_eq (B.embed t)).mp (by simp [QuadExtData.embed, B.unpack_pack])
  simp [inCone1, he, B.toField.mul_comm]

theorem inCone1_of_conj_neg {v : Fin (q * q) × Fin (q * q) × Fin (q * q)}
    (h1 : B.conj v.1 = B.toField.neg v.1)
    (h2 : B.conj v.2.1 = B.toField.neg v.2.1)
    (h3 : B.conj v.2.2 = B.toField.neg v.2.2) : B.inCone1 v = true := by
  simp [inCone1, h1, h2, h3, B.toField.mul_neg, B.toField.neg_mul]

theorem inCone1_exists_base {v : Fin (q * q) × Fin (q * q) × Fin (q * q)}
    (hv : v ≠ B.vZero) (hc : B.inCone1 v = true) :
    ∃ (lam : Fin (q * q)) (a b c : Fin q),
      lam ≠ B.toField.zero ∧
      (a ≠ B.base.zero ∨ b ≠ B.base.zero ∨ c ≠ B.base.zero) ∧
      v = B.vScale lam (B.embed a, B.embed b, B.embed c) := by
  simp only [inCone1, Bool.and_eq_true, beq_iff_eq] at hc
  rcases hc with ⟨⟨h12, h23⟩, h31⟩
  have hrat : ∀ {c x : Fin (q * q)}, c ≠ B.toField.zero →
      B.toField.mul c (B.conj x) = B.toField.mul (B.conj c) x →
      ∃ a : Fin q, x = B.toField.mul c (B.embed a) := by
    intro c x hc0 hcx
    let r := B.toField.mul (B.toField.inv c) x
    have hcr : B.toField.mul c r = x := by
      simp only [r]; rw [← B.toField.mul_assoc, B.toField.mul_inv c hc0, B.toField.one_mul]
    have hconj_r : B.conj r = r := by
      have hm : B.toField.mul (B.conj c) (B.toField.mul c (B.conj r)) =
          B.toField.mul (B.conj c) (B.toField.mul c r) := by
        calc B.toField.mul (B.conj c) (B.toField.mul c (B.conj r))
            = B.toField.mul c (B.toField.mul (B.conj c) (B.conj r)) := by
                rw [← B.toField.mul_assoc, B.toField.mul_comm (B.conj c) c, B.toField.mul_assoc]
          _ = B.toField.mul c (B.conj x) := by rw [← B.conj_mul, hcr]
          _ = B.toField.mul (B.conj c) x := hcx
          _ = B.toField.mul (B.conj c) (B.toField.mul c r) := by rw [hcr]
      have hcc0 : B.conj c ≠ B.toField.zero := by
        intro h0; have := congrArg B.conj h0; rw [B.conj_invol, B.conj_zero] at this; exact hc0 this
      exact B.toField.mul_left_cancel hc0 (B.toField.mul_left_cancel hcc0 hm)
    have hr2 : (B.unpack r).2 = B.base.zero := (B.isSubfield_iff_conj_eq r).mpr hconj_r
    refine ⟨(B.unpack r).1, ?_⟩
    have hreq : B.embed (B.unpack r).1 = r := by
      unfold QuadExtData.embed
      rw [← hr2, B.pack_unpack]
    rw [hreq, hcr]
  by_cases hx : v.1 ≠ B.toField.zero
  · rcases hrat (x := v.2.1) hx h12 with ⟨b, hb⟩
    rcases hrat (x := v.2.2) hx (by
      rw [B.toField.mul_comm v.1 (B.conj v.2.2), B.toField.mul_comm (B.conj v.1) v.2.2]; exact h31.symm) with ⟨c, hc'⟩
    refine ⟨v.1, B.base.one, b, c, hx, Or.inl B.base.zero_ne_one.symm, ?_⟩
    apply Prod.ext
    · simp only [vScale, QuadExtData.embed]; exact (B.toField.mul_one v.1).symm
    · exact Prod.ext hb hc'
  · have hx0 : v.1 = B.toField.zero := by
      by_cases h : v.1 = B.toField.zero; exact h; exact absurd h hx
    by_cases hy : v.2.1 ≠ B.toField.zero
    · rcases hrat (x := v.2.2) hy h23 with ⟨c, hc'⟩
      refine ⟨v.2.1, B.base.zero, B.base.one, c, hy, Or.inr (Or.inl B.base.zero_ne_one.symm), ?_⟩
      apply Prod.ext
      · simp only [vScale, QuadExtData.embed]; rw [hx0]; exact (B.toField.mul_zero v.2.1).symm
      · apply Prod.ext
        · simp only [vScale, QuadExtData.embed]; exact (B.toField.mul_one v.2.1).symm
        · exact hc'
    · have hy0 : v.2.1 = B.toField.zero := by
        by_cases h : v.2.1 = B.toField.zero; exact h; exact absurd h hy
      have hz : v.2.2 ≠ B.toField.zero := fun hz0 => hv (Prod.ext hx0 (Prod.ext hy0 hz0))
      refine ⟨v.2.2, B.base.zero, B.base.zero, B.base.one, hz, Or.inr (Or.inr B.base.zero_ne_one.symm), ?_⟩
      apply Prod.ext
      · simp only [vScale, QuadExtData.embed]; rw [hx0]; exact (B.toField.mul_zero v.2.2).symm
      · apply Prod.ext
        · simp only [vScale, QuadExtData.embed]; rw [hy0]; exact (B.toField.mul_zero v.2.2).symm
        · simp only [vScale, QuadExtData.embed]; exact (B.toField.mul_one v.2.2).symm

theorem cone1_inter_cone2_zero {v : Fin (q * q) × Fin (q * q) × Fin (q * q)}
    (hv : v ≠ B.vZero) (h1 : B.inCone1 v = true) (h2 : B.inCone1 (B.twistT v) = true) : False := by
  rcases B.inCone1_exists_base hv h1 with ⟨lam, x, y, z, hlam0, hxyz, hv_eq⟩
  let w : Fin (q * q) × Fin (q * q) × Fin (q * q) := (B.embed x, B.embed y, B.embed z)
  have hTw_c : B.inCone1 (B.twistT w) = true := by
    have hrew : B.twistT w = B.vScale (B.toField.inv lam) (B.twistT v) := by
      rw [hv_eq, B.twistT_scale]
      apply Prod.ext
      · simp only [vScale]; rw [← B.toField.mul_assoc, B.toField.inv_mul lam hlam0, B.toField.one_mul]
      · apply Prod.ext <;>
          (simp only [vScale]; rw [← B.toField.mul_assoc, B.toField.inv_mul lam hlam0, B.toField.one_mul])
    rw [hrew]; exact B.inCone1_scale _ _ h2
  have hTw_ne0 : B.twistT w ≠ B.vZero := by
    intro h0
    have hw0 := B.twistT_ker_trivial h0
    have he0 : ∀ a : Fin q, B.embed a = B.toField.zero → a = B.base.zero := by
      intro a ha
      have := congrArg B.unpack ha
      simp only [QuadExtData.embed, QuadExtData.toField, QuadExtData.eZero, B.unpack_pack] at this
      exact congrArg Prod.fst this
    rcases hxyz with hx | hy | hz
    · exact hx (he0 x (congrArg Prod.fst hw0))
    · exact hy (he0 y (congrArg (fun p => p.2.1) hw0))
    · exact hz (he0 z (congrArg (fun p => p.2.2) hw0))
  rcases B.inCone1_exists_base hTw_ne0 hTw_c with ⟨mu, u1, u2, u3, _, _, hTw_eq⟩
  let r := (B.unpack mu).1
  let s := (B.unpack mu).2
  have hun_scal : ∀ (a : Fin q), B.unpack (B.toField.mul mu (B.embed a)) = (B.base.mul r a, B.base.mul s a) := by
    intro a; simp only [QuadExtData.toField, QuadExtData.embed, B.unpack_pack, QuadExtData.eMul, r, s]
    apply Prod.ext <;> simp [B.base.mul_zero, B.base.add_zero, B.base.zero_add]
  have hun_tw1 : B.unpack (B.twistT w).1 = (x, y) := by
    simp only [twistT, w, QuadExtData.toField, QuadExtData.embed, B.unpack_pack, QuadExtData.eAdd, QuadExtData.eMul]
    apply Prod.ext <;> simp [B.base.zero_mul, B.base.mul_zero, B.base.one_mul, B.base.add_zero, B.base.zero_add]
  have hun_tw2 : B.unpack (B.twistT w).2.1 = (y, z) := by
    simp only [twistT, w, QuadExtData.toField, QuadExtData.embed, B.unpack_pack, QuadExtData.eAdd, QuadExtData.eMul]
    apply Prod.ext <;> simp [B.base.zero_mul, B.base.mul_zero, B.base.one_mul, B.base.add_zero, B.base.zero_add]
  let lin := B.base.add (B.base.add (B.base.mul B.c0 x) (B.base.mul B.c1 y)) (B.base.mul B.c2 z)
  have hun_tw3 : B.unpack (B.twistT w).2.2 = (z, lin) := by
    simp only [twistT, w, lin, QuadExtData.toField, QuadExtData.embed, B.unpack_pack, QuadExtData.eAdd, QuadExtData.eMul]
    apply Prod.ext <;> simp [B.base.zero_mul, B.base.mul_zero, B.base.one_mul, B.base.add_zero, B.base.zero_add]
  have e1 := congrArg (fun p => B.unpack p.1) hTw_eq
  have e2 := congrArg (fun p => B.unpack p.2.1) hTw_eq
  have e3 := congrArg (fun p => B.unpack p.2.2) hTw_eq
  rw [hun_tw1, show (B.vScale mu (B.embed u1, B.embed u2, B.embed u3)).1 = B.toField.mul mu (B.embed u1) from rfl, hun_scal] at e1
  rw [hun_tw2, show (B.vScale mu (B.embed u1, B.embed u2, B.embed u3)).2.1 = B.toField.mul mu (B.embed u2) from rfl, hun_scal] at e2
  rw [hun_tw3, show (B.vScale mu (B.embed u1, B.embed u2, B.embed u3)).2.2 = B.toField.mul mu (B.embed u3) from rfl, hun_scal] at e3
  have hx_eq : x = B.base.mul r u1 := congrArg Prod.fst e1
  have hy_eq1 : y = B.base.mul s u1 := congrArg Prod.snd e1
  have hy_eq2 : y = B.base.mul r u2 := congrArg Prod.fst e2
  have hz_eq1 : z = B.base.mul s u2 := congrArg Prod.snd e2
  have hz_eq2 : z = B.base.mul r u3 := congrArg Prod.fst e3
  have hl_eq : lin = B.base.mul s u3 := congrArg Prod.snd e3
  by_cases hs0 : s = B.base.zero
  · rw [hs0, B.base.zero_mul] at hy_eq1 hz_eq1 hl_eq
    have hx0 : x = B.base.zero := by
      simp only [lin, hy_eq1, hz_eq1, B.base.mul_zero, B.base.add_zero] at hl_eq
      rcases B.base.mul_eq_zero_iff.mp hl_eq with h | h
      · exact absurd h B.c0_ne_zero
      · exact h
    rcases hxyz with h | h | h
    · exact h hx0
    · exact h hy_eq1
    · exact h hz_eq1
  · let t := B.base.mul r (B.base.inv s)
    have hts : B.base.mul t s = r := by
      simp only [t]; rw [B.base.mul_assoc, B.base.inv_mul s hs0, B.base.mul_one]
    have hxy : x = B.base.mul t y := by rw [hx_eq, hy_eq1, ← B.base.mul_assoc, hts]
    have hyz : y = B.base.mul t z := by rw [hy_eq2, hz_eq1, ← B.base.mul_assoc, hts]
    have hzl : z = B.base.mul t lin := by rw [hz_eq2, hl_eq, ← B.base.mul_assoc, hts]
    have hz_ne0 : z ≠ B.base.zero := by
      intro hz0
      rw [hz0, B.base.mul_zero] at hyz
      rw [hyz, B.base.mul_zero] at hxy
      rcases hxyz with h | h | h
      · exact h hxy
      · exact h hyz
      · exact h hz0
    have hpoly : B.base.mul (B.base.sub (B.base.add (B.base.add
        (B.base.mul B.c0 (B.base.mul t (B.base.mul t t))) (B.base.mul B.c1 (B.base.mul t t)))
        (B.base.mul B.c2 t)) B.base.one) z = B.base.zero := by
      rw [B.base.sub_mul, B.base.one_mul]
      apply B.base.sub_eq_zero_iff.mpr
      rw [B.base.add_mul, B.base.add_mul]
      calc B.base.add (B.base.add (B.base.mul (B.base.mul B.c0 (B.base.mul t (B.base.mul t t))) z)
              (B.base.mul (B.base.mul B.c1 (B.base.mul t t)) z))
            (B.base.mul (B.base.mul B.c2 t) z)
          = B.base.mul t lin := by
            simp only [lin, hxy, hyz, B.base.mul_add]
            congr 1; congr 1
            · rw [← B.base.mul_assoc B.c0 t (B.base.mul t t), B.base.mul_comm B.c0 t,
                  B.base.mul_assoc (B.base.mul t B.c0) (B.base.mul t t) z,
                  B.base.mul_assoc t B.c0, B.base.mul_assoc t t z]
            · rw [← B.base.mul_assoc B.c1 t t, B.base.mul_comm B.c1 t,
                  B.base.mul_assoc (B.base.mul t B.c1) t z, B.base.mul_assoc t B.c1]
            · rw [B.base.mul_comm B.c2 t, B.base.mul_assoc t B.c2 z]
        _ = z := hzl.symm
    rcases B.base.mul_eq_zero_iff.mp hpoly with h | h
    · exact B.cubic_no_root t h
    · exact hz_ne0 h

theorem vDot_add_right (n u v : Fin (q * q) × Fin (q * q) × Fin (q * q)) :
    B.vDot n (B.vAdd u v) = B.toField.add (B.vDot n u) (B.vDot n v) := by
  have h4 : ∀ a b c d : Fin (q * q),
      B.toField.add (B.toField.add a b) (B.toField.add c d) =
      B.toField.add (B.toField.add a c) (B.toField.add b d) := by
    intro a b c d
    rw [B.toField.add_assoc a, ← B.toField.add_assoc b c, B.toField.add_comm b c,
        B.toField.add_assoc c, ← B.toField.add_assoc a c]
  simp only [vDot, vAdd, B.toField.mul_add]
  rw [h4 (B.toField.mul n.1 u.1) (B.toField.mul n.1 v.1) (B.toField.mul n.2.1 u.2.1) (B.toField.mul n.2.1 v.2.1)]
  exact h4 ..

theorem vDot_scale_right (n : Fin (q * q) × Fin (q * q) × Fin (q * q)) (s : Fin (q * q))
    (u : Fin (q * q) × Fin (q * q) × Fin (q * q)) :
    B.vDot n (B.vScale s u) = B.toField.mul s (B.vDot n u) := by
  have hm : ∀ a b : Fin (q * q), B.toField.mul a (B.toField.mul s b) = B.toField.mul s (B.toField.mul a b) := by
    intro a b; rw [← B.toField.mul_assoc, B.toField.mul_comm a s, B.toField.mul_assoc]
  simp only [vDot, vScale, B.toField.mul_add, hm]

theorem vDot_cross_self_left (u v : Fin (q * q) × Fin (q * q) × Fin (q * q)) :
    B.vDot (B.vCross u v) u = B.toField.zero := by
  simp only [vDot, vCross, FiniteFieldData.sub, B.toField.add_mul, B.toField.neg_mul]
  -- 6 terms cancel in 3 pairs:
  --   t1 = u2*v3*u1 = u1*u2*v3,  t2 = -(u3*v2*u1) = -(u1*u3*v2)
  --   t3 = u3*v1*u2 = u2*u3*v1,  t4 = -(u1*v3*u2) = -(u1*u2*v3) = -t1
  --   t5 = u1*v2*u3 = u1*u3*v2 = -t2, t6 = -(u2*v1*u3) = -(u2*u3*v1) = -t3!
  have e1 : B.toField.mul (B.toField.mul u.1 v.2.2) u.2.1 = B.toField.mul (B.toField.mul u.2.1 v.2.2) u.1 := by
    rw [B.toField.mul_assoc, B.toField.mul_comm v.2.2 u.2.1, ← B.toField.mul_assoc,
        B.toField.mul_comm u.1 u.2.1, B.toField.mul_assoc, B.toField.mul_comm u.1 v.2.2, ← B.toField.mul_assoc]
  have e2 : B.toField.mul (B.toField.mul u.1 v.2.1) u.2.2 = B.toField.mul (B.toField.mul u.2.2 v.2.1) u.1 := by
    rw [B.toField.mul_assoc, B.toField.mul_comm v.2.1 u.2.2, ← B.toField.mul_assoc,
        B.toField.mul_comm u.1 u.2.2, B.toField.mul_assoc, B.toField.mul_comm u.1 v.2.1, ← B.toField.mul_assoc]
  have e3 : B.toField.mul (B.toField.mul u.2.1 v.1) u.2.2 = B.toField.mul (B.toField.mul u.2.2 v.1) u.2.1 := by
    rw [B.toField.mul_assoc, B.toField.mul_comm v.1 u.2.2, ← B.toField.mul_assoc,
        B.toField.mul_comm u.2.1 u.2.2, B.toField.mul_assoc, B.toField.mul_comm u.2.1 v.1, ← B.toField.mul_assoc]
  rw [e1, e2, e3]
  let A := B.toField.mul (B.toField.mul u.2.1 v.2.2) u.1
  let B1 := B.toField.mul (B.toField.mul u.2.2 v.2.1) u.1
  let C1 := B.toField.mul (B.toField.mul u.2.2 v.1) u.2.1
  show B.toField.add (B.toField.add (B.toField.add A (B.toField.neg B1)) (B.toField.add C1 (B.toField.neg A)))
      (B.toField.add B1 (B.toField.neg C1)) = B.toField.zero
  have h1 : B.toField.add (B.toField.add A (B.toField.neg B1)) (B.toField.add C1 (B.toField.neg A)) =
      B.toField.add (B.toField.neg B1) C1 := by
    rw [B.toField.add_comm C1 (B.toField.neg A), ← B.toField.add_assoc (B.toField.add A (B.toField.neg B1)),
        B.toField.add_assoc A, B.toField.add_comm (B.toField.neg B1) (B.toField.neg A),
        ← B.toField.add_assoc A, B.toField.add_neg, B.toField.zero_add]
  rw [h1, B.toField.add_comm (B.toField.neg B1) C1, B.toField.add_assoc C1,
      ← B.toField.add_assoc (B.toField.neg B1) B1, B.toField.neg_add, B.toField.zero_add, B.toField.add_neg]

theorem vCross_anticomm (u v : Fin (q * q) × Fin (q * q) × Fin (q * q)) :
    B.vCross v u = B.vScale (B.toField.neg B.toField.one) (B.vCross u v) := by
  have hsub_neg : ∀ a b c d : Fin (q * q),
      B.toField.sub (B.toField.mul b c) (B.toField.mul a d) =
      B.toField.mul (B.toField.neg B.toField.one) (B.toField.sub (B.toField.mul d a) (B.toField.mul c b)) := by
    intro a b c d
    simp only [FiniteFieldData.sub, B.toField.neg_mul, B.toField.one_mul, B.toField.neg_add_distrib, B.toField.neg_neg]
    rw [B.toField.add_comm, B.toField.mul_comm b c, B.toField.mul_comm a d]
  apply Prod.ext
  · exact hsub_neg ..
  · apply Prod.ext <;> exact hsub_neg ..

theorem vDot_cross_self_right (u v : Fin (q * q) × Fin (q * q) × Fin (q * q)) :
    B.vDot (B.vCross u v) v = B.toField.zero := by
  have h0 := B.vDot_cross_self_left v u
  rw [B.vCross_anticomm u v] at h0
  -- vDot (-1 • c) v = (-1) * vDot c v = 0!
  have hscal : B.vDot (B.vScale (B.toField.neg B.toField.one) (B.vCross u v)) v =
      B.toField.mul (B.toField.neg B.toField.one) (B.vDot (B.vCross u v) v) := by
    simp only [vDot, vScale, B.toField.mul_add, B.toField.mul_assoc]
  rw [hscal] at h0
  have hneg1 : B.toField.neg B.toField.one ≠ B.toField.zero := fun h => by
    have := congrArg B.toField.neg h; rw [B.toField.neg_neg, B.toField.neg_zero] at this
    exact B.toField.zero_ne_one this.symm
  rcases B.toField.mul_eq_zero_iff.mp h0 with h | h
  · exact absurd h hneg1
  · exact h

/-- Any vector orthogonal to `n = p0 × d` (with `n ≠ 0`) lies in `span(p0, d)`! -/
theorem mem_span_of_dot_cross_eq_zero {p0 d w : Fin (q * q) × Fin (q * q) × Fin (q * q)}
    (hn : B.vCross p0 d ≠ B.vZero) (hdot : B.vDot (B.vCross p0 d) w = B.toField.zero) :
    ∃ α β : Fin (q * q), w = B.vAdd (B.vScale α p0) (B.vScale β d) := by
  -- 2×2 Cramer solver:
  have hcramer : ∀ (a1 a2 b1 b2 y1 y2 : Fin (q * q)),
      B.toField.sub (B.toField.mul a1 b2) (B.toField.mul a2 b1) ≠ B.toField.zero →
      ∃ α β : Fin (q * q),
        B.toField.add (B.toField.mul α a1) (B.toField.mul β b1) = y1 ∧
        B.toField.add (B.toField.mul α a2) (B.toField.mul β b2) = y2 := by
    intro a1 a2 b1 b2 y1 y2 hdet
    let det := B.toField.sub (B.toField.mul a1 b2) (B.toField.mul a2 b1)
    let di := B.toField.inv det
    let α := B.toField.mul di (B.toField.sub (B.toField.mul y1 b2) (B.toField.mul y2 b1))
    let β := B.toField.mul di (B.toField.sub (B.toField.mul a1 y2) (B.toField.mul a2 y1))
    have hmul_det : ∀ x c : Fin (q * q),
        B.toField.mul det (B.toField.mul (B.toField.mul di x) c) = B.toField.mul x c := by
      intro x c
      rw [← B.toField.mul_assoc det (B.toField.mul di x) c, ← B.toField.mul_assoc det di x,
          B.toField.mul_inv det hdet, B.toField.one_mul]
    refine ⟨α, β, ?_, ?_⟩
    · apply B.toField.mul_left_cancel hdet
      rw [B.toField.mul_add, hmul_det, hmul_det]
      simp only [FiniteFieldData.sub, B.toField.add_mul, B.toField.neg_mul]
      have e1 : B.toField.mul (B.toField.mul y1 b2) a1 = B.toField.mul (B.toField.mul a1 b2) y1 := by
        rw [B.toField.mul_assoc, B.toField.mul_comm b2 a1, ← B.toField.mul_assoc,
            B.toField.mul_comm y1 a1, B.toField.mul_assoc, B.toField.mul_comm y1 b2, ← B.toField.mul_assoc]
      have e2 : B.toField.mul (B.toField.mul a1 y2) b1 = B.toField.mul (B.toField.mul y2 b1) a1 := by
        rw [B.toField.mul_assoc, B.toField.mul_comm y2 b1, ← B.toField.mul_assoc,
            B.toField.mul_comm a1 b1, B.toField.mul_assoc, B.toField.mul_comm a1 y2, ← B.toField.mul_assoc,
            B.toField.mul_comm b1 y2]
      have e3 : B.toField.mul (B.toField.mul a2 y1) b1 = B.toField.mul (B.toField.mul a2 b1) y1 := by
        rw [B.toField.mul_assoc, B.toField.mul_comm y1 b1, ← B.toField.mul_assoc]
      rw [e1, e2, e3]
      rw [B.toField.add_assoc (B.toField.mul (B.toField.mul a1 b2) y1),
          ← B.toField.add_assoc (B.toField.neg (B.toField.mul (B.toField.mul y2 b1) a1)),
          B.toField.neg_add, B.toField.zero_add]
    · apply B.toField.mul_left_cancel hdet
      rw [B.toField.mul_add, hmul_det, hmul_det]
      simp only [FiniteFieldData.sub, B.toField.add_mul, B.toField.neg_mul]
      have e1 : B.toField.mul (B.toField.mul y1 b2) a2 = B.toField.mul (B.toField.mul a2 y1) b2 := by
        calc B.toField.mul (B.toField.mul y1 b2) a2
            = B.toField.mul a2 (B.toField.mul y1 b2) := B.toField.mul_comm ..
          _ = B.toField.mul (B.toField.mul a2 y1) b2 := (B.toField.mul_assoc ..).symm
      have e2 : B.toField.mul (B.toField.mul y2 b1) a2 = B.toField.mul (B.toField.mul a2 b1) y2 := by
        calc B.toField.mul (B.toField.mul y2 b1) a2
            = B.toField.mul a2 (B.toField.mul b1 y2) := by rw [B.toField.mul_comm, B.toField.mul_comm y2 b1]
          _ = B.toField.mul (B.toField.mul a2 b1) y2 := (B.toField.mul_assoc ..).symm
      have e3 : B.toField.mul (B.toField.mul a1 y2) b2 = B.toField.mul (B.toField.mul a1 b2) y2 := by
        rw [B.toField.mul_assoc, B.toField.mul_comm y2 b2, ← B.toField.mul_assoc]
      rw [e1, e2, e3]
      rw [B.toField.add_comm (B.toField.mul (B.toField.mul a2 y1) b2),
          B.toField.add_assoc (B.toField.neg (B.toField.mul (B.toField.mul a2 b1) y2)),
          B.toField.add_comm (B.toField.mul (B.toField.mul a1 b2) y2),
          ← B.toField.add_assoc (B.toField.mul (B.toField.mul a2 y1) b2),
          B.toField.add_neg, B.toField.zero_add, B.toField.add_comm]
  -- Case split on which coordinate of n = p0 × d is nonzero (3 short symmetric cases!):
  let n := B.vCross p0 d
  have hlin_dot : ∀ α β : Fin (q * q), B.vDot n (B.vAdd (B.vScale α p0) (B.vScale β d)) = B.toField.zero := by
    intro α β
    rw [B.vDot_add_right, B.vDot_scale_right, B.vDot_scale_right,
        B.vDot_cross_self_left, B.vDot_cross_self_right, B.toField.mul_zero, B.toField.mul_zero, B.toField.add_zero]
  by_cases hn3 : n.2.2 ≠ B.toField.zero
  · rcases hcramer p0.1 p0.2.1 d.1 d.2.1 w.1 w.2.1 hn3 with ⟨α, β, h1, h2⟩
    refine ⟨α, β, Prod.ext h1.symm (Prod.ext h2.symm ?_)⟩
    have hd := hlin_dot α β
    have heq : B.vDot n w = B.vDot n (B.vAdd (B.vScale α p0) (B.vScale β d)) := hdot.trans hd.symm
    simp only [vDot, vAdd, vScale, h1, h2] at heq
    exact B.toField.mul_left_cancel hn3 (B.toField.add_left_cancel heq)
  · have hn30 : n.2.2 = B.toField.zero := by by_cases h : n.2.2 = B.toField.zero; exact h; exact absurd h hn3
    by_cases hn1 : n.1 ≠ B.toField.zero
    · rcases hcramer p0.2.1 p0.2.2 d.2.1 d.2.2 w.2.1 w.2.2 hn1 with ⟨α, β, h2, h3⟩
      refine ⟨α, β, Prod.ext ?_ (Prod.ext h2.symm h3.symm)⟩
      have hd := hlin_dot α β
      have heq : B.vDot n w = B.vDot n (B.vAdd (B.vScale α p0) (B.vScale β d)) := hdot.trans hd.symm
      simp only [vDot, vAdd, vScale, h2, h3] at heq
      exact B.toField.mul_left_cancel hn1 (B.toField.add_right_cancel (B.toField.add_right_cancel heq))
    · have hn10 : n.1 = B.toField.zero := by by_cases h : n.1 = B.toField.zero; exact h; exact absurd h hn1
      have hn2 : n.2.1 ≠ B.toField.zero := fun h => hn (Prod.ext hn10 (Prod.ext h hn30))
      rcases hcramer p0.2.2 p0.1 d.2.2 d.1 w.2.2 w.1 hn2 with ⟨α, β, h3, h1⟩
      refine ⟨α, β, Prod.ext h1.symm (Prod.ext ?_ h3.symm)⟩
      have hd := hlin_dot α β
      have heq : B.vDot n w = B.vDot n (B.vAdd (B.vScale α p0) (B.vScale β d)) := hdot.trans hd.symm
      simp only [vDot, vAdd, vScale, h1, h3] at heq
      exact B.toField.mul_left_cancel hn2 (B.toField.add_left_cancel (B.toField.add_right_cancel heq))

/-- **BAER SUBPLANE INTERSECTION LEMMA:**
    Every 2D subspace `span(p0, d)` (with `p0 × d ≠ 0`) contains a nonzero vector in `Cone₁`! -/
theorem plane_meets_cone1 {p0 d : Fin (q * q) × Fin (q * q) × Fin (q * q)}
    (hn : B.vCross p0 d ≠ B.vZero) :
    ∃ α β : Fin (q * q),
      let w := B.vAdd (B.vScale α p0) (B.vScale β d)
      w ≠ B.vZero ∧ B.inCone1 w = true := by
  let n := B.vCross p0 d
  cases hc : B.inCone1 n
  · -- n ∉ Cone₁: take w = n × conj(n)! It is nonzero, orthogonal to n, and conj(w) = -w!
    let w := B.vCross n (B.vConj n)
    have hw_ne0 : w ≠ B.vZero := by
      intro h0
      have h1 : B.toField.mul n.2.1 (B.conj n.2.2) = B.toField.mul (B.conj n.2.1) n.2.2 := by
        have := B.toField.sub_eq_zero_iff.mp (congrArg Prod.fst h0)
        simp only [vConj] at this
        rwa [B.toField.mul_comm n.2.2 (B.conj n.2.1)] at this
      have h2 : B.toField.mul n.2.2 (B.conj n.1) = B.toField.mul (B.conj n.2.2) n.1 := by
        have := B.toField.sub_eq_zero_iff.mp (congrArg (fun p => p.2.1) h0)
        simp only [vConj] at this
        rwa [B.toField.mul_comm n.1 (B.conj n.2.2)] at this
      have h3 : B.toField.mul n.1 (B.conj n.2.1) = B.toField.mul (B.conj n.1) n.2.1 := by
        have := B.toField.sub_eq_zero_iff.mp (congrArg (fun p => p.2.2) h0)
        simp only [vConj] at this
        rwa [B.toField.mul_comm n.2.1 (B.conj n.1)] at this
      have htrue : B.inCone1 n = true := by
        simp [inCone1, h1, h2, h3]
      rw [htrue] at hc; cases hc
    have hw_dot : B.vDot n w = B.toField.zero := by
      -- vDot n (n × conj n) = vDot (n × conj n) n = 0!
      have hcomm : B.vDot n w = B.vDot w n := by
        simp only [vDot]; rw [B.toField.mul_comm n.1, B.toField.mul_comm n.2.1, B.toField.mul_comm n.2.2]
      rw [hcomm]; exact B.vDot_cross_self_left n (B.vConj n)
    have hw_cone : B.inCone1 w = true := by
      have hsub_conj : ∀ a b : Fin (q * q),
          B.conj (B.toField.sub (B.toField.mul a (B.conj b)) (B.toField.mul b (B.conj a))) =
          B.toField.neg (B.toField.sub (B.toField.mul a (B.conj b)) (B.toField.mul b (B.conj a))) := by
        intro a b
        simp only [FiniteFieldData.sub, B.conj_add, B.conj_neg, B.conj_mul, B.conj_invol,
          B.toField.neg_add_distrib, B.toField.neg_neg]
        rw [B.toField.add_comm, B.toField.mul_comm (B.conj a) b, B.toField.mul_comm (B.conj b) a]
      exact B.inCone1_of_conj_neg (hsub_conj n.2.1 n.2.2) (hsub_conj n.2.2 n.1) (hsub_conj n.1 n.2.1)
    rcases B.mem_span_of_dot_cross_eq_zero hn hw_dot with ⟨α, β, hw_eq⟩
    exact ⟨α, β, by rw [← hw_eq]; exact hw_ne0, by rw [← hw_eq]; exact hw_cone⟩
  · -- n ∈ Cone₁: scale n = lam • (a, b, c) with (a, b, c) ∈ F_q³ \ {0}, then pick orthogonal w ∈ F_q³ \ {0}!
    rcases B.inCone1_exists_base hn hc with ⟨lam, a, b, c, _, habc, hn_eq⟩
    have hdot_base : ∀ x y z : Fin q,
        B.base.add (B.base.add (B.base.mul a x) (B.base.mul b y)) (B.base.mul c z) = B.base.zero →
        B.vDot n (B.embed x, B.embed y, B.embed z) = B.toField.zero := by
      intro x y z h0
      have he_add : ∀ u v : Fin q, B.toField.add (B.embed u) (B.embed v) = B.embed (B.base.add u v) := by
        intro u v; simp only [QuadExtData.toField, QuadExtData.embed, B.unpack_pack, QuadExtData.eAdd, B.base.add_zero]
      have he_mul : ∀ u v : Fin q, B.toField.mul (B.embed u) (B.embed v) = B.embed (B.base.mul u v) := by
        intro u v; simp only [QuadExtData.toField, QuadExtData.embed, B.unpack_pack, QuadExtData.eMul,
          B.base.zero_mul, B.base.mul_zero, B.base.add_zero]
      have hdot_s : B.vDot (B.vScale lam (B.embed a, B.embed b, B.embed c)) (B.embed x, B.embed y, B.embed z) =
          B.toField.mul lam (B.vDot (B.embed a, B.embed b, B.embed c) (B.embed x, B.embed y, B.embed z)) := by
        simp only [vDot, vScale, B.toField.mul_add, B.toField.mul_assoc]
      show B.vDot (B.vCross p0 d) (B.embed x, B.embed y, B.embed z) = B.toField.zero
      rw [hn_eq, hdot_s]
      simp only [vDot, he_mul, he_add, h0]
      exact B.toField.mul_zero lam
    have he_ne0 : ∀ u : Fin q, u ≠ B.base.zero → B.embed u ≠ B.toField.zero := by
      intro u hu h0
      have := congrArg B.unpack h0
      simp only [QuadExtData.embed, QuadExtData.toField, QuadExtData.eZero, B.unpack_pack] at this
      exact hu (congrArg Prod.fst this)
    by_cases ha : a ≠ B.base.zero
    · -- Take w = (-b, a, 0) ∈ F_q³ \ {0}!
      let w := (B.embed (B.base.neg b), B.embed a, B.embed B.base.zero)
      have hw_ne0 : w ≠ B.vZero := fun h => he_ne0 a ha (congrArg (fun p => p.2.1) h)
      have hw_dot : B.vDot n w = B.toField.zero := hdot_base _ _ _ (by
        rw [B.base.mul_neg, B.base.mul_comm b a, B.base.neg_add, B.base.mul_zero, B.base.add_zero])
      rcases B.mem_span_of_dot_cross_eq_zero hn hw_dot with ⟨α, β, hw_eq⟩
      exact ⟨α, β, by rw [← hw_eq]; exact hw_ne0, by rw [← hw_eq]; exact B.inCone1_of_in_base ..⟩
    · have ha0 : a = B.base.zero := by by_cases h : a = B.base.zero; exact h; exact absurd h ha
      -- Take w = (1, 0, 0) ∈ F_q³ \ {0}!
      let w := (B.embed B.base.one, B.embed B.base.zero, B.embed B.base.zero)
      have hw_ne0 : w ≠ B.vZero := fun h => he_ne0 B.base.one B.base.zero_ne_one.symm (congrArg Prod.fst h)
      have hw_dot : B.vDot n w = B.toField.zero := hdot_base _ _ _ (by
        rw [ha0, B.base.zero_mul, B.base.mul_zero, B.base.mul_zero, B.base.add_zero, B.base.add_zero])
      rcases B.mem_span_of_dot_cross_eq_zero hn hw_dot with ⟨α, β, hw_eq⟩
      exact ⟨α, β, by rw [← hw_eq]; exact hw_ne0, by rw [← hw_eq]; exact B.inCone1_of_in_base ..⟩

/-- **2-DISJOINT-BAER-SUBPLANE CONE LINE-FREENESS THEOREM:**
    `baerConeAG3Set B` contains NO affine line in `AG(3, F_{q²})`! -/
theorem baerConeAG3Set_isLineFree :
    IsLineFreeField3 B.toField B.baerConeAG3Set := by
  intro x0 y0 z0 dx dy dz hdir
  let p0 : Fin (q * q) × Fin (q * q) × Fin (q * q) := (x0, y0, z0)
  let d : Fin (q * q) × Fin (q * q) × Fin (q * q) := (dx, dy, dz)
  have hd_ne0 : d ≠ B.vZero := by
    intro h0
    rcases hdir with h | h | h
    · exact h (congrArg Prod.fst h0)
    · exact h (congrArg (fun p => p.2.1) h0)
    · exact h (congrArg (fun p => p.2.2) h0)
  by_cases hcross : B.vCross p0 d = B.vZero
  · -- Line passes through the origin 0 ∈ Cone₁!
    -- Find t with p0 + t • d = 0: pick a nonzero coordinate of d!
    have hcol : ∃ t : Fin (q * q), B.vAdd p0 (B.vScale t d) = B.vZero := by
      have h1 : B.toField.mul p0.2.1 d.2.2 = B.toField.mul p0.2.2 d.2.1 :=
        B.toField.sub_eq_zero_iff.mp (congrArg Prod.fst hcross)
      have h2 : B.toField.mul p0.2.2 d.1 = B.toField.mul p0.1 d.2.2 :=
        B.toField.sub_eq_zero_iff.mp (congrArg (fun p => p.2.1) hcross)
      have h3 : B.toField.mul p0.1 d.2.1 = B.toField.mul p0.2.1 d.1 :=
        B.toField.sub_eq_zero_iff.mp (congrArg (fun p => p.2.2) hcross)
      rcases hdir with hdx | hdy | hdz
      · let t := B.toField.mul (B.toField.neg p0.1) (B.toField.inv d.1)
        have ht : B.toField.mul t d.1 = B.toField.neg p0.1 := by
          simp only [t]; rw [B.toField.mul_assoc, B.toField.inv_mul d.1 hdx, B.toField.mul_one]
        refine ⟨t, Prod.ext ?_ (Prod.ext ?_ ?_)⟩
        · show B.toField.add p0.1 (B.toField.mul t d.1) = B.toField.zero; rw [ht, B.toField.add_neg]
        · apply B.toField.mul_left_cancel hdx
          show B.toField.mul d.1 (B.toField.add p0.2.1 (B.toField.mul t d.2.1)) = B.toField.mul d.1 B.toField.zero
          rw [B.toField.mul_zero, B.toField.mul_add, B.toField.mul_comm d.1 p0.2.1, ← h3,
              B.toField.mul_comm d.1 (B.toField.mul t d.2.1), B.toField.mul_assoc, B.toField.mul_comm d.2.1 d.1,
              ← B.toField.mul_assoc, ht, B.toField.neg_mul, B.toField.mul_comm p0.1 d.2.1,
              B.toField.mul_comm d.2.1 p0.1, B.toField.add_neg]
        · apply B.toField.mul_left_cancel hdx
          show B.toField.mul d.1 (B.toField.add p0.2.2 (B.toField.mul t d.2.2)) = B.toField.mul d.1 B.toField.zero
          rw [B.toField.mul_zero, B.toField.mul_add, B.toField.mul_comm d.1 p0.2.2, h2,
              B.toField.mul_comm d.1 (B.toField.mul t d.2.2), B.toField.mul_assoc, B.toField.mul_comm d.2.2 d.1,
              ← B.toField.mul_assoc, ht, B.toField.neg_mul, B.toField.add_neg]
      · let t := B.toField.mul (B.toField.neg p0.2.1) (B.toField.inv d.2.1)
        have ht : B.toField.mul t d.2.1 = B.toField.neg p0.2.1 := by
          simp only [t]; rw [B.toField.mul_assoc, B.toField.inv_mul d.2.1 hdy, B.toField.mul_one]
        refine ⟨t, Prod.ext ?_ (Prod.ext ?_ ?_)⟩
        · apply B.toField.mul_left_cancel hdy
          show B.toField.mul d.2.1 (B.toField.add p0.1 (B.toField.mul t d.1)) = B.toField.mul d.2.1 B.toField.zero
          rw [B.toField.mul_zero, B.toField.mul_add, B.toField.mul_comm d.2.1 p0.1, h3,
              B.toField.mul_comm d.2.1 (B.toField.mul t d.1), B.toField.mul_assoc, B.toField.mul_comm d.1 d.2.1,
              ← B.toField.mul_assoc, ht, B.toField.neg_mul, B.toField.add_neg]
        · show B.toField.add p0.2.1 (B.toField.mul t d.2.1) = B.toField.zero; rw [ht, B.toField.add_neg]
        · apply B.toField.mul_left_cancel hdy
          show B.toField.mul d.2.1 (B.toField.add p0.2.2 (B.toField.mul t d.2.2)) = B.toField.mul d.2.1 B.toField.zero
          rw [B.toField.mul_zero, B.toField.mul_add, B.toField.mul_comm d.2.1 p0.2.2, ← h1,
              B.toField.mul_comm d.2.1 (B.toField.mul t d.2.2), B.toField.mul_assoc, B.toField.mul_comm d.2.2 d.2.1,
              ← B.toField.mul_assoc, ht, B.toField.neg_mul, B.toField.add_neg]
      · let t := B.toField.mul (B.toField.neg p0.2.2) (B.toField.inv d.2.2)
        have ht : B.toField.mul t d.2.2 = B.toField.neg p0.2.2 := by
          simp only [t]; rw [B.toField.mul_assoc, B.toField.inv_mul d.2.2 hdz, B.toField.mul_one]
        refine ⟨t, Prod.ext ?_ (Prod.ext ?_ ?_)⟩
        · apply B.toField.mul_left_cancel hdz
          show B.toField.mul d.2.2 (B.toField.add p0.1 (B.toField.mul t d.1)) = B.toField.mul d.2.2 B.toField.zero
          rw [B.toField.mul_zero, B.toField.mul_add, B.toField.mul_comm d.2.2 p0.1, ← h2,
              B.toField.mul_comm d.2.2 (B.toField.mul t d.1), B.toField.mul_assoc, B.toField.mul_comm d.1 d.2.2,
              ← B.toField.mul_assoc, ht, B.toField.neg_mul, B.toField.add_neg]
        · apply B.toField.mul_left_cancel hdz
          show B.toField.mul d.2.2 (B.toField.add p0.2.1 (B.toField.mul t d.2.1)) = B.toField.mul d.2.2 B.toField.zero
          rw [B.toField.mul_zero, B.toField.mul_add, B.toField.mul_comm d.2.2 p0.2.1, h1,
              B.toField.mul_comm d.2.2 (B.toField.mul t d.2.1), B.toField.mul_assoc, B.toField.mul_comm d.2.1 d.2.2,
              ← B.toField.mul_assoc, ht, B.toField.neg_mul, B.toField.add_neg]
        · show B.toField.add p0.2.2 (B.toField.mul t d.2.2) = B.toField.zero; rw [ht, B.toField.add_neg]
    rcases hcol with ⟨t, ht⟩
    refine ⟨t, ?_⟩
    unfold baerConeAG3Set
    have hpt : (B.toField.add x0 (B.toField.mul t dx), B.toField.add y0 (B.toField.mul t dy),
        B.toField.add z0 (B.toField.mul t dz)) = B.vZero := ht
    rw [hpt, B.inCone1_zero]; rfl
  · -- Line misses the origin: apply plane_meets_cone1 to BOTH (p0, d) and (T⁻¹ p0, T⁻¹ d)!
    rcases B.plane_meets_cone1 hcross with ⟨α1, β1, hw1_ne0, hw1_c⟩
    by_cases hα1 : α1 ≠ B.toField.zero
    · let t := B.toField.mul (B.toField.inv α1) β1
      refine ⟨t, ?_⟩
      unfold baerConeAG3Set
      have hpt : (B.toField.add x0 (B.toField.mul t dx), B.toField.add y0 (B.toField.mul t dy),
          B.toField.add z0 (B.toField.mul t dz)) = B.vScale (B.toField.inv α1) (B.vAdd (B.vScale α1 p0) (B.vScale β1 d)) := by
        apply Prod.ext
        · simp only [vScale, vAdd, t, p0, d, B.toField.mul_add, ← B.toField.mul_assoc, B.toField.inv_mul α1 hα1, B.toField.one_mul]
        · apply Prod.ext <;>
            simp only [vScale, vAdd, t, p0, d, B.toField.mul_add, ← B.toField.mul_assoc, B.toField.inv_mul α1 hα1, B.toField.one_mul]
      rw [hpt, B.inCone1_scale _ _ hw1_c]; rfl
    · -- α1 = 0 => β1 ≠ 0 => d ∈ Cone₁! Now check pullback plane (T⁻¹ p0, T⁻¹ d) in Cone₁!
      have hα10 : α1 = B.toField.zero := by by_cases h : α1 = B.toField.zero; exact h; exact absurd h hα1
      have hβ1_ne0 : β1 ≠ B.toField.zero := fun h0 => hw1_ne0 (by
        simp [hα10, h0, vAdd, vScale, vZero, B.toField.zero_mul, B.toField.add_zero])
      have hd_cone1 : B.inCone1 d = true := by
        have hrew : d = B.vScale (B.toField.inv β1) (B.vAdd (B.vScale α1 p0) (B.vScale β1 d)) := by
          rw [hα10]; apply Prod.ext
          · simp [vScale, vAdd, B.toField.zero_mul, B.toField.zero_add, ← B.toField.mul_assoc, B.toField.inv_mul β1 hβ1_ne0, B.toField.one_mul]
          · apply Prod.ext <;>
              simp [vScale, vAdd, B.toField.zero_mul, B.toField.zero_add, ← B.toField.mul_assoc, B.toField.inv_mul β1 hβ1_ne0, B.toField.one_mul]
        rw [hrew]; exact B.inCone1_scale _ _ hw1_c
      -- Also T⁻¹ p0 × T⁻¹ d ≠ 0 (otherwise T⁻¹ p0 = λ • T⁻¹ d => p0 = λ • d => p0 × d = 0!)
      have hcross2 : B.vCross (B.twistTInv p0) (B.twistTInv d) ≠ B.vZero := by
        intro hc2
        -- Same collinearity lemma on (T⁻¹ p0, T⁻¹ d) would give t with T⁻¹(p0 + t d) = 0 => p0 + t d = 0!
        have hTd_ne0 : B.twistTInv d ≠ B.vZero := fun h0 => hd_ne0 (by
          have := congrArg B.twistT h0; rw [B.twistT_twistTInv, B.twistT_zero] at this; exact this)
        have h1 : B.toField.mul (B.twistTInv p0).2.1 (B.twistTInv d).2.2 =
            B.toField.mul (B.twistTInv p0).2.2 (B.twistTInv d).2.1 :=
          B.toField.sub_eq_zero_iff.mp (congrArg Prod.fst hc2)
        have h2 : B.toField.mul (B.twistTInv p0).2.2 (B.twistTInv d).1 =
            B.toField.mul (B.twistTInv p0).1 (B.twistTInv d).2.2 :=
          B.toField.sub_eq_zero_iff.mp (congrArg (fun p => p.2.1) hc2)
        have h3 : B.toField.mul (B.twistTInv p0).1 (B.twistTInv d).2.1 =
            B.toField.mul (B.twistTInv p0).2.1 (B.twistTInv d).1 :=
          B.toField.sub_eq_zero_iff.mp (congrArg (fun p => p.2.2) hc2)
        -- Find scalar s with T⁻¹ p0 = s • T⁻¹ d!
        have hex : ∃ s : Fin (q * q), B.twistTInv p0 = B.vScale s (B.twistTInv d) := by
          by_cases c1 : (B.twistTInv d).1 ≠ B.toField.zero
          · let s := B.toField.mul (B.twistTInv p0).1 (B.toField.inv (B.twistTInv d).1)
            have hs : B.toField.mul s (B.twistTInv d).1 = (B.twistTInv p0).1 := by
              simp only [s]; rw [B.toField.mul_assoc, B.toField.inv_mul _ c1, B.toField.mul_one]
            refine ⟨s, Prod.ext hs.symm (Prod.ext ?_ ?_)⟩
            · apply B.toField.mul_left_cancel c1
              simp only [vScale]
              rw [B.toField.mul_comm (B.twistTInv d).1 (B.twistTInv p0).2.1, ← h3,
                  B.toField.mul_comm (B.twistTInv d).1 (B.toField.mul s _), B.toField.mul_assoc,
                  B.toField.mul_comm (B.twistTInv d).2.1 (B.twistTInv d).1, ← B.toField.mul_assoc, hs]
            · apply B.toField.mul_left_cancel c1
              simp only [vScale]
              rw [B.toField.mul_comm (B.twistTInv d).1 (B.twistTInv p0).2.2, h2,
                  B.toField.mul_comm (B.twistTInv d).1 (B.toField.mul s _), B.toField.mul_assoc,
                  B.toField.mul_comm (B.twistTInv d).2.2 (B.twistTInv d).1, ← B.toField.mul_assoc, hs]
          · have c10 : (B.twistTInv d).1 = B.toField.zero := by by_cases h : (B.twistTInv d).1 = B.toField.zero; exact h; exact absurd h c1
            by_cases c2 : (B.twistTInv d).2.1 ≠ B.toField.zero
            · let s := B.toField.mul (B.twistTInv p0).2.1 (B.toField.inv (B.twistTInv d).2.1)
              have hs : B.toField.mul s (B.twistTInv d).2.1 = (B.twistTInv p0).2.1 := by
                simp only [s]; rw [B.toField.mul_assoc, B.toField.inv_mul _ c2, B.toField.mul_one]
              refine ⟨s, Prod.ext ?_ (Prod.ext hs.symm ?_)⟩
              · apply B.toField.mul_left_cancel c2
                simp only [vScale]
                rw [B.toField.mul_comm (B.twistTInv d).2.1 (B.twistTInv p0).1, h3,
                    B.toField.mul_comm (B.twistTInv d).2.1 (B.toField.mul s _), B.toField.mul_assoc,
                    B.toField.mul_comm (B.twistTInv d).1 (B.twistTInv d).2.1, ← B.toField.mul_assoc, hs]
              · apply B.toField.mul_left_cancel c2
                simp only [vScale]
                rw [B.toField.mul_comm (B.twistTInv d).2.1 (B.twistTInv p0).2.2, ← h1,
                    B.toField.mul_comm (B.twistTInv d).2.1 (B.toField.mul s _), B.toField.mul_assoc,
                    B.toField.mul_comm (B.twistTInv d).2.2 (B.twistTInv d).2.1, ← B.toField.mul_assoc, hs]
            · have c20 : (B.twistTInv d).2.1 = B.toField.zero := by by_cases h : (B.twistTInv d).2.1 = B.toField.zero; exact h; exact absurd h c2
              have c3 : (B.twistTInv d).2.2 ≠ B.toField.zero := fun h => hTd_ne0 (Prod.ext c10 (Prod.ext c20 h))
              let s := B.toField.mul (B.twistTInv p0).2.2 (B.toField.inv (B.twistTInv d).2.2)
              have hs : B.toField.mul s (B.twistTInv d).2.2 = (B.twistTInv p0).2.2 := by
                simp only [s]; rw [B.toField.mul_assoc, B.toField.inv_mul _ c3, B.toField.mul_one]
              refine ⟨s, Prod.ext ?_ (Prod.ext ?_ hs.symm)⟩
              · apply B.toField.mul_left_cancel c3
                simp only [vScale]
                rw [B.toField.mul_comm (B.twistTInv d).2.2 (B.twistTInv p0).1, ← h2,
                    B.toField.mul_comm (B.twistTInv d).2.2 (B.toField.mul s _), B.toField.mul_assoc,
                    B.toField.mul_comm (B.twistTInv d).1 (B.twistTInv d).2.2, ← B.toField.mul_assoc, hs]
              · apply B.toField.mul_left_cancel c3
                simp only [vScale]
                rw [B.toField.mul_comm (B.twistTInv d).2.2 (B.twistTInv p0).2.1, h1,
                    B.toField.mul_comm (B.twistTInv d).2.2 (B.toField.mul s _), B.toField.mul_assoc,
                    B.toField.mul_comm (B.twistTInv d).2.1 (B.twistTInv d).2.2, ← B.toField.mul_assoc, hs]
        rcases hex with ⟨s, hs⟩
        have hp0_eq : p0 = B.vScale s d := by
          have := congrArg B.twistT hs
          rwa [B.twistT_twistTInv, B.twistT_scale, B.twistT_twistTInv] at this
        apply hcross; rw [hp0_eq]
        apply Prod.ext
        · simp [vCross, vScale, vZero, B.toField.mul_assoc, B.toField.mul_comm d.2.1 d.2.2, B.toField.sub_self]
        · apply Prod.ext
          · simp [vCross, vScale, vZero, B.toField.mul_assoc, B.toField.mul_comm d.2.2 d.1, B.toField.sub_self]
          · simp [vCross, vScale, vZero, B.toField.mul_assoc, B.toField.mul_comm d.1 d.2.1, B.toField.sub_self]
      rcases B.plane_meets_cone1 hcross2 with ⟨α2, β2, hw2_ne0, hw2_c⟩
      have hα2 : α2 ≠ B.toField.zero := by
        intro hα20
        have hβ2_ne0 : β2 ≠ B.toField.zero := fun h0 => hw2_ne0 (by
          simp [hα20, h0, vAdd, vScale, vZero, B.toField.zero_mul, B.toField.add_zero])
        have hTinv_d_c : B.inCone1 (B.twistTInv d) = true := by
          have hrew : B.twistTInv d = B.vScale (B.toField.inv β2) (B.vAdd (B.vScale α2 (B.twistTInv p0)) (B.vScale β2 (B.twistTInv d))) := by
            rw [hα20]; apply Prod.ext
            · simp [vScale, vAdd, B.toField.zero_mul, B.toField.zero_add, ← B.toField.mul_assoc, B.toField.inv_mul β2 hβ2_ne0, B.toField.one_mul]
            · apply Prod.ext <;>
                simp [vScale, vAdd, B.toField.zero_mul, B.toField.zero_add, ← B.toField.mul_assoc, B.toField.inv_mul β2 hβ2_ne0, B.toField.one_mul]
          rw [hrew]; exact B.inCone1_scale _ _ hw2_c
        have hTd_ne0 : B.twistTInv d ≠ B.vZero := fun h0 => hd_ne0 (by
          have := congrArg B.twistT h0; rw [B.twistT_twistTInv, B.twistT_zero] at this; exact this)
        exact B.cone1_inter_cone2_zero hTd_ne0 hTinv_d_c (by rw [B.twistT_twistTInv]; exact hd_cone1)
      let t := B.toField.mul (B.toField.inv α2) β2
      refine ⟨t, ?_⟩
      unfold baerConeAG3Set
      have hpt : B.twistTInv (B.toField.add x0 (B.toField.mul t dx), B.toField.add y0 (B.toField.mul t dy),
          B.toField.add z0 (B.toField.mul t dz)) =
          B.vScale (B.toField.inv α2) (B.vAdd (B.vScale α2 (B.twistTInv p0)) (B.vScale β2 (B.twistTInv d))) := by
        show B.twistTInv (B.vAdd p0 (B.vScale t d)) = _
        rw [B.twistTInv_add, B.twistTInv_scale]
        apply Prod.ext
        · simp only [vScale, vAdd, t, B.toField.mul_add, ← B.toField.mul_assoc, B.toField.inv_mul α2 hα2, B.toField.one_mul]
        · apply Prod.ext <;>
            simp only [vScale, vAdd, t, B.toField.mul_add, ← B.toField.mul_assoc, B.toField.inv_mul α2 hα2, B.toField.one_mul]
      rw [hpt, B.inCone1_scale _ _ hw2_c]; simp

/-- Exact cardinality of `baerConeAG3Set B`:
    `cardField3 (q * q) (baerConeAG3Set B) + 1 + 2 * (q * q - 1) * (q * q + q + 1) = (q * q)^3`! -/
theorem baerConeAG3Set_exact_card :
    cardField3 (q * q) B.baerConeAG3Set + 1 + 2 * (q * q - 1) * (q * q + q + 1) = (q * q) ^ 3 := by
  let Q := q * q
  let allV : List (Fin Q × Fin Q × Fin Q) :=
    (List.finRange Q).flatMap fun x => (List.finRange Q).flatMap fun y => (List.finRange Q).map fun z => (x, y, z)
  have hallV_mem : ∀ v : Fin Q × Fin Q × Fin Q, v ∈ allV := by
    intro ⟨x, y, z⟩
    simp only [allV, List.mem_flatMap, List.mem_map]
    exact ⟨x, List.mem_finRange x, y, List.mem_finRange y, z, List.mem_finRange z, rfl⟩
  have hallV_nd : allV.Nodup := by
    have hflat_nd : ∀ {α β : Type} (A : List α) (f : α → List β),
        A.Nodup → (∀ a ∈ A, (f a).Nodup) →
        (∀ a1 ∈ A, ∀ a2 ∈ A, a1 ≠ a2 → ∀ b, b ∈ f a1 → b ∉ f a2) →
        (A.flatMap f).Nodup := by
      intro α β A f hAnd hfnd hdisj
      induction A with
      | nil => exact List.Pairwise.nil
      | cons a as ih =>
        rw [List.nodup_cons] at hAnd
        rw [List.flatMap_cons, List.nodup_append]
        refine ⟨hfnd a (List.mem_cons_self ..),
          ih hAnd.2 (fun x hx => hfnd x (List.mem_cons_of_mem a hx))
            (fun x hx y hy hne => hdisj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hne),
          fun b hb1 c hc2 hbc => ?_⟩
        subst hbc
        rcases List.mem_flatMap.mp hc2 with ⟨a2, ha2, hba2⟩
        have hne : a ≠ a2 := fun h => hAnd.1 (h ▸ ha2)
        exact hdisj a (List.mem_cons_self ..) a2 (List.mem_cons_of_mem a ha2) hne b hb1 hba2
    apply hflat_nd (List.finRange Q) _ (List.nodup_finRange Q)
    · intro x _
      apply hflat_nd (List.finRange Q) _ (List.nodup_finRange Q)
      · intro y _; exact nodup_map_of_inj (fun z1 z2 h => by injection h with _ h'; injection h') (List.nodup_finRange Q)
      · intro y1 _ y2 _ hne b hb1 hb2
        rcases List.mem_map.mp hb1 with ⟨z1, _, rfl⟩
        rcases List.mem_map.mp hb2 with ⟨z2, _, heq⟩
        injection heq with _ h'; injection h' with hy _; exact hne hy.symm
    · intro x1 _ x2 _ hne b hb1 hb2
      rcases List.mem_flatMap.mp hb1 with ⟨y1, _, hy1⟩
      rcases List.mem_map.mp hy1 with ⟨z1, _, rfl⟩
      rcases List.mem_flatMap.mp hb2 with ⟨y2, _, hy2⟩
      rcases List.mem_map.mp hy2 with ⟨z2, _, heq⟩
      injection heq with hx _; exact hne hx.symm
  have hallV_len : allV.length = Q ^ 3 := by
    have haux1 : ∀ (L : List (Fin Q)) (f : Fin Q → List (Fin Q × Fin Q × Fin Q)) (c : Nat),
        (∀ x, (f x).length = c) → (L.flatMap f).length = L.length * c := by
      intro L f c hc; induction L with
      | nil => simp
      | cons a as ih => simp [List.flatMap_cons, hc a, ih, Nat.succ_mul, Nat.add_comm]
    have hinner : ∀ x : Fin Q, ((List.finRange Q).flatMap fun y => (List.finRange Q).map fun z => (x, y, z)).length = Q * Q := by
      intro x
      rw [haux1 _ _ Q (fun y => by simp), List.length_finRange]
    rw [haux1 _ _ (Q * Q) hinner, List.length_finRange]
    simp [Nat.pow_succ]; ac_rfl
  -- Relate cardField3 to allV.filter baerConeAG3Set!
  have hcard_eq : cardField3 Q B.baerConeAG3Set =
      (allV.filter fun v => B.baerConeAG3Set v.1 v.2.1 v.2.2).length := by
    have hflt_flat : ∀ {α β : Type} (L : List α) (f : α → List β) (p : β → Bool),
        ((L.flatMap f).filter p).length = listSum (L.map fun a => ((f a).filter p).length) := by
      intro α β L f p; induction L with
      | nil => simp [listSum]
      | cons a as ih => simp [List.flatMap_cons, List.filter_append, listSum_cons, ih]
    unfold cardField3
    rw [hflt_flat]
    congr 1; apply List.map_congr_left; intro x _
    rw [hflt_flat]
    congr 1; apply List.map_congr_left; intro y _
    have hmap : ∀ (M : List (Fin Q)),
        ((M.map fun z => (x, y, z)).filter fun v => B.baerConeAG3Set v.1 v.2.1 v.2.2).length =
        (M.filter fun z => B.baerConeAG3Set x y z).length := by
      intro M; induction M with
      | nil => rfl
      | cons z zs ih => simp only [List.map_cons, List.filter_cons]; cases B.baerConeAG3Set x y z <;> simp [ih]
    exact (hmap (List.finRange Q)).symm
  -- Count Cone₁ \ {0} explicitly: exact size (Q - 1) * (Q + q + 1)!
  let cone1Nz := allV.filter fun v => B.inCone1 v && !(v == B.vZero)
  let cone2Nz := allV.filter fun v => B.inCone1 (B.twistTInv v) && !(v == B.vZero)
  -- Bijection twistT : cone1Nz → cone2Nz!
  have hcone2_eq : cone2Nz.length = cone1Nz.length := by
    have hsub1 : ∀ v ∈ cone2Nz, v ∈ cone1Nz.map B.twistT := by
      intro v hv
      have hf := Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp hv).2
      have hv_ne0 : v ≠ B.vZero := by intro h; rw [h] at hf; simp at hf
      have hTv_ne0 : B.twistTInv v ≠ B.vZero := fun h0 => hv_ne0 (by
        have := congrArg B.twistT h0; rw [B.twistT_twistTInv, B.twistT_zero] at this; exact this)
      rw [List.mem_map]
      refine ⟨B.twistTInv v, List.mem_filter.mpr ⟨hallV_mem _, ?_⟩, B.twistT_twistTInv v⟩
      simp [hf.1, beq_false_of_ne hTv_ne0]
    have hsub2 : ∀ v ∈ cone1Nz.map B.twistT, v ∈ cone2Nz := by
      intro v hv
      rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩
      have hf := Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp hu).2
      have hu_ne0 : u ≠ B.vZero := by intro h; rw [h] at hf; simp at hf
      have hTu_ne0 : B.twistT u ≠ B.vZero := fun h0 => hu_ne0 (B.twistT_ker_trivial h0)
      rw [List.mem_filter]
      refine ⟨hallV_mem _, ?_⟩
      simp [B.twistTInv_twistT, hf.1, beq_false_of_ne hTu_ne0]
    have hnd1 : cone2Nz.Nodup := nodup_filter _ hallV_nd
    have hnd2 : (cone1Nz.map B.twistT).Nodup := nodup_map_of_inj (fun _ _ h => B.twistT_inj h) (nodup_filter _ hallV_nd)
    have h1 := length_le_of_subset_nodup hnd1 hsub1
    have h2 := length_le_of_subset_nodup hnd2 hsub2
    rw [List.length_map] at h1 h2
    omega
  -- Exact count of cone1Nz = (Q - 1) * (Q + q + 1)!
  -- Construct an explicit Nodup parameterization of cone1Nz of length (Q - 1) * (q * q + q + 1)!
  have hcone1_cnt : cone1Nz.length = (Q - 1) * (Q + q + 1) := by
    let nzQ := (List.finRange Q).filter fun c => !(c == B.toField.zero)
    have hnzQ_len : nzQ.length = Q - 1 := QuadExtData.count_finRange_ne_fin B.toField.zero
    have hnzQ_nd : nzQ.Nodup := nodup_filter _ (List.nodup_finRange Q)
    let p1List := nzQ.flatMap fun x => (List.finRange q).flatMap fun a => (List.finRange q).map fun b =>
      (x, B.toField.mul x (B.embed a), B.toField.mul x (B.embed b))
    let p2List := nzQ.flatMap fun y => (List.finRange q).map fun b =>
      (B.toField.zero, y, B.toField.mul y (B.embed b))
    let p3List := nzQ.map fun z => (B.toField.zero, B.toField.zero, z)
    let param := p1List ++ p2List ++ p3List
    have hemb_inj : ∀ a b : Fin q, B.embed a = B.embed b → a = b := by
      intro a b h
      have := congrArg B.unpack h
      simp only [QuadExtData.embed, B.unpack_pack] at this
      exact congrArg Prod.fst this
    have hsub1 : ∀ v ∈ cone1Nz, v ∈ param := by
      intro v hv
      have hf := Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp hv).2
      have hv_ne0 : v ≠ B.vZero := by intro h; rw [h] at hf; simp at hf
      rcases B.inCone1_exists_base hv_ne0 hf.1 with ⟨lam, a, b, c, hlam0, habc, hv_eq⟩
      have he_mul : ∀ u w : Fin q, B.toField.mul (B.embed u) (B.embed w) = B.embed (B.base.mul u w) := by
        intro u w; simp only [QuadExtData.toField, QuadExtData.embed, B.unpack_pack, QuadExtData.eMul,
          B.base.zero_mul, B.base.mul_zero, B.base.add_zero]
      have hlam_nz : ∀ u : Fin q, u ≠ B.base.zero → B.toField.mul lam (B.embed u) ∈ nzQ := by
        intro u hu
        rw [List.mem_filter]; refine ⟨List.mem_finRange _, ?_⟩
        have hne : B.toField.mul lam (B.embed u) ≠ B.toField.zero := by
          intro h0; rcases B.toField.mul_eq_zero_iff.mp h0 with h | h
          · exact hlam0 h
          · exact hu (hemb_inj u B.base.zero h)
        simp [beq_false_of_ne hne]
      rw [hv_eq]
      by_cases ha : a ≠ B.base.zero
      · simp only [param, List.mem_append]; left; left
        simp only [p1List, List.mem_flatMap, List.mem_map]
        let a' := B.base.mul (B.base.inv a) b
        let b' := B.base.mul (B.base.inv a) c
        refine ⟨B.toField.mul lam (B.embed a), hlam_nz a ha, a', List.mem_finRange _, b', List.mem_finRange _, ?_⟩
        simp only [vScale]
        refine Prod.ext rfl (Prod.ext ?_ ?_)
        · show B.toField.mul (B.toField.mul lam (B.embed a)) (B.embed a') = B.toField.mul lam (B.embed b)
          rw [B.toField.mul_assoc, he_mul, ← B.base.mul_assoc, B.base.mul_inv a ha, B.base.one_mul]
        · show B.toField.mul (B.toField.mul lam (B.embed a)) (B.embed b') = B.toField.mul lam (B.embed c)
          rw [B.toField.mul_assoc, he_mul, ← B.base.mul_assoc, B.base.mul_inv a ha, B.base.one_mul]
      · have ha0 : a = B.base.zero := by by_cases h : a = B.base.zero; exact h; exact absurd h ha
        have hlam0a : B.toField.mul lam (B.embed a) = B.toField.zero := by rw [ha0]; exact B.toField.mul_zero lam
        by_cases hb : b ≠ B.base.zero
        · simp only [param, List.mem_append]; left; right
          simp only [p2List, List.mem_flatMap, List.mem_map]
          let b' := B.base.mul (B.base.inv b) c
          refine ⟨B.toField.mul lam (B.embed b), hlam_nz b hb, b', List.mem_finRange _, ?_⟩
          simp only [vScale]
          refine Prod.ext hlam0a.symm (Prod.ext rfl ?_)
          show B.toField.mul (B.toField.mul lam (B.embed b)) (B.embed b') = B.toField.mul lam (B.embed c)
          rw [B.toField.mul_assoc, he_mul, ← B.base.mul_assoc, B.base.mul_inv b hb, B.base.one_mul]
        · have hb0 : b = B.base.zero := by by_cases h : b = B.base.zero; exact h; exact absurd h hb
          have hlam0b : B.toField.mul lam (B.embed b) = B.toField.zero := by rw [hb0]; exact B.toField.mul_zero lam
          have hc : c ≠ B.base.zero := by
            rcases habc with h | h | h
            · exact absurd ha0 h
            · exact absurd hb0 h
            · exact h
          simp only [param, List.mem_append]; right
          rw [List.mem_map]
          exact ⟨B.toField.mul lam (B.embed c), hlam_nz c hc, Prod.ext hlam0a.symm (Prod.ext hlam0b.symm rfl)⟩
    have hsub2 : ∀ v ∈ param, v ∈ cone1Nz := by
      have he0 : B.embed B.base.zero = B.toField.zero := rfl
      have he1 : B.embed B.base.one = B.toField.one := rfl
      intro v hv
      rw [List.mem_filter]; refine ⟨hallV_mem v, ?_⟩
      simp only [param, List.mem_append] at hv
      rcases hv with (h1 | h2) | h3
      · rcases List.mem_flatMap.mp h1 with ⟨x, hx, h1'⟩
        rcases List.mem_flatMap.mp h1' with ⟨a, _, h1''⟩
        rcases List.mem_map.mp h1'' with ⟨b, _, rfl⟩
        have hx0 : x ≠ B.toField.zero := by
          have hf := (List.mem_filter.mp hx).2; intro h; rw [h] at hf; simp at hf
        have hsc : (x, B.toField.mul x (B.embed a), B.toField.mul x (B.embed b)) =
            B.vScale x (B.embed B.base.one, B.embed a, B.embed b) := by
          simp only [vScale, he1, B.toField.mul_one]
        have hne : (x, B.toField.mul x (B.embed a), B.toField.mul x (B.embed b)) ≠ B.vZero :=
          fun h => hx0 (congrArg Prod.fst h)
        rw [hsc, B.inCone1_scale _ _ (B.inCone1_of_in_base ..)]; rw [← hsc]; simp [beq_false_of_ne hne]
      · rcases List.mem_flatMap.mp h2 with ⟨y, hy, h2'⟩
        rcases List.mem_map.mp h2' with ⟨b, _, rfl⟩
        have hy0 : y ≠ B.toField.zero := by
          have hf := (List.mem_filter.mp hy).2; intro h; rw [h] at hf; simp at hf
        have hsc : (B.toField.zero, y, B.toField.mul y (B.embed b)) =
            B.vScale y (B.embed B.base.zero, B.embed B.base.one, B.embed b) := by
          simp only [vScale, he0, he1, B.toField.mul_zero, B.toField.mul_one]
        have hne : (B.toField.zero, y, B.toField.mul y (B.embed b)) ≠ B.vZero :=
          fun h => hy0 (congrArg (fun p => p.2.1) h)
        rw [hsc, B.inCone1_scale _ _ (B.inCone1_of_in_base ..)]; rw [← hsc]; simp [beq_false_of_ne hne]
      · rcases List.mem_map.mp h3 with ⟨z, hz, rfl⟩
        have hz0 : z ≠ B.toField.zero := by
          have hf := (List.mem_filter.mp hz).2; intro h; rw [h] at hf; simp at hf
        have hsc : (B.toField.zero, B.toField.zero, z) =
            B.vScale z (B.embed B.base.zero, B.embed B.base.zero, B.embed B.base.one) := by
          simp only [vScale, he0, he1, B.toField.mul_zero, B.toField.mul_one]
        have hne : (B.toField.zero, B.toField.zero, z) ≠ B.vZero :=
          fun h => hz0 (congrArg (fun p => p.2.2) h)
        rw [hsc, B.inCone1_scale _ _ (B.inCone1_of_in_base ..)]; rw [← hsc]; simp [beq_false_of_ne hne]
    -- Show param is Nodup and compute param.length = (Q - 1) * (Q + q + 1)!
    have hflat_nd : ∀ {α β : Type} (A : List α) (f : α → List β),
        A.Nodup → (∀ a ∈ A, (f a).Nodup) →
        (∀ a1 ∈ A, ∀ a2 ∈ A, a1 ≠ a2 → ∀ b, b ∈ f a1 → b ∉ f a2) →
        (A.flatMap f).Nodup := by
      intro α β A f hAnd hfnd hdisj
      induction A with
      | nil => exact List.Pairwise.nil
      | cons a as ih =>
        rw [List.nodup_cons] at hAnd; rw [List.flatMap_cons, List.nodup_append]
        refine ⟨hfnd a (List.mem_cons_self ..),
          ih hAnd.2 (fun x hx => hfnd x (List.mem_cons_of_mem a hx))
            (fun x hx y hy hne => hdisj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hne),
          fun b hb1 c hc2 hbc => ?_⟩
        subst hbc; rcases List.mem_flatMap.mp hc2 with ⟨a2, ha2, hba2⟩
        exact hdisj a (List.mem_cons_self ..) a2 (List.mem_cons_of_mem a ha2) (fun h => hAnd.1 (h ▸ ha2)) b hb1 hba2
    have hnz_val : ∀ x ∈ nzQ, x ≠ B.toField.zero := fun x hx h0 => by
      have hf := (List.mem_filter.mp hx).2; rw [h0] at hf; simp at hf
    have hp1_nd : p1List.Nodup := by
      apply hflat_nd nzQ _ hnzQ_nd
      · intro x hx
        have hx0 := hnz_val x hx
        apply hflat_nd (List.finRange q) _ (List.nodup_finRange q)
        · intro a _
          exact nodup_map_of_inj (fun b1 b2 h => by
            injection h with _ h'; injection h' with _ hb
            exact hemb_inj b1 b2 (B.toField.mul_left_cancel hx0 hb)) (List.nodup_finRange q)
        · intro a1 _ a2 _ hne v hv1 hv2
          rcases List.mem_map.mp hv1 with ⟨b1, _, rfl⟩
          rcases List.mem_map.mp hv2 with ⟨b2, _, heq⟩
          injection heq with _ h'; injection h' with ha _
          exact hne (hemb_inj a2 a1 (B.toField.mul_left_cancel hx0 ha)).symm
      · intro x1 _ x2 _ hne v hv1 hv2
        rcases List.mem_flatMap.mp hv1 with ⟨a1, _, h1'⟩; rcases List.mem_map.mp h1' with ⟨b1, _, rfl⟩
        rcases List.mem_flatMap.mp hv2 with ⟨a2, _, h2'⟩; rcases List.mem_map.mp h2' with ⟨b2, _, heq⟩
        injection heq with hx _; exact hne hx.symm
    have hp2_nd : p2List.Nodup := by
      apply hflat_nd nzQ _ hnzQ_nd
      · intro y hy
        have hy0 := hnz_val y hy
        exact nodup_map_of_inj (fun b1 b2 h => by
          injection h with _ h'; injection h' with _ hb
          exact hemb_inj b1 b2 (B.toField.mul_left_cancel hy0 hb)) (List.nodup_finRange q)
      · intro y1 _ y2 _ hne v hv1 hv2
        rcases List.mem_map.mp hv1 with ⟨b1, _, rfl⟩
        rcases List.mem_map.mp hv2 with ⟨b2, _, heq⟩
        injection heq with _ h'; injection h' with hy _; exact hne hy.symm
    have hp3_nd : p3List.Nodup :=
      nodup_map_of_inj (fun z1 z2 h => by injection h with _ h'; injection h') hnzQ_nd
    have hparam_nd : param.Nodup := by
      rw [List.nodup_append, List.nodup_append]
      refine ⟨⟨hp1_nd, hp2_nd, fun v hv1 w hw2 hvw => ?_⟩, hp3_nd, fun v hv12 w hw3 hvw => ?_⟩
      · subst hvw
        rcases List.mem_flatMap.mp hv1 with ⟨x, hx, h1'⟩; rcases List.mem_flatMap.mp h1' with ⟨_, _, h1''⟩
        rcases List.mem_map.mp h1'' with ⟨_, _, rfl⟩
        rcases List.mem_flatMap.mp hw2 with ⟨_, _, h2'⟩; rcases List.mem_map.mp h2' with ⟨_, _, heq⟩
        injection heq with hx0 _; exact hnz_val x hx hx0.symm
      · subst hvw
        rcases List.mem_map.mp hw3 with ⟨z, _, rfl⟩
        rcases List.mem_append.mp hv12 with hv1 | hv2
        · rcases List.mem_flatMap.mp hv1 with ⟨x, hx, h1'⟩; rcases List.mem_flatMap.mp h1' with ⟨_, _, h1''⟩
          rcases List.mem_map.mp h1'' with ⟨_, _, heq⟩
          injection heq with hx0 _; exact hnz_val x hx hx0
        · rcases List.mem_flatMap.mp hv2 with ⟨y, hy, h2'⟩; rcases List.mem_map.mp h2' with ⟨_, _, heq⟩
          injection heq with _ h'; injection h' with hy0 _; exact hnz_val y hy hy0
    have hlen_flat : ∀ {α β : Type} (L : List α) (f : α → List β) (c : Nat),
        (∀ a, (f a).length = c) → (L.flatMap f).length = L.length * c := by
      intro α β L f c hc; induction L with
      | nil => simp
      | cons a as ih => simp [List.flatMap_cons, hc a, ih, Nat.succ_mul, Nat.add_comm]
    have hparam_len : param.length = (Q - 1) * (Q + q + 1) := by
      simp only [param, List.length_append]
      have hl1 : p1List.length = (Q - 1) * Q := by
        rw [hlen_flat nzQ _ Q (fun x => by rw [hlen_flat _ _ q (fun _ => by simp), List.length_finRange]), hnzQ_len]
      have hl2 : p2List.length = (Q - 1) * q := by
        rw [hlen_flat nzQ _ q (fun _ => by simp), hnzQ_len]
      have hl3 : p3List.length = Q - 1 := by simp [p3List, hnzQ_len]
      rw [hl1, hl2, hl3, Nat.mul_add, Nat.mul_add, Nat.mul_one]
    have h1 := length_le_of_subset_nodup (nodup_filter _ hallV_nd) hsub1
    have h2 := length_le_of_subset_nodup hparam_nd hsub2
    rw [hparam_len] at h1 h2
    exact Nat.le_antisymm h1 h2
  -- Finally, partition allV into 4 pairwise disjoint buckets:
  --   baerConeAG3Set ⊔ {0} ⊔ cone1Nz ⊔ cone2Nz = allV!
  have hpart : ∀ L : List (Fin Q × Fin Q × Fin Q),
      (L.filter fun v => B.baerConeAG3Set v.1 v.2.1 v.2.2).length +
      (L.filter fun v => v == B.vZero).length +
      (L.filter fun v => B.inCone1 v && !(v == B.vZero)).length +
      (L.filter fun v => B.inCone1 (B.twistTInv v) && !(v == B.vZero)).length = L.length := by
    intro L; induction L with
    | nil => simp
    | cons v vs ih =>
      rcases v with ⟨vx, vy, vz⟩
      simp only [List.filter_cons, List.length_cons]
      by_cases hv0 : (vx, vy, vz) = B.vZero
      · have h0 : ((vx, vy, vz) == B.vZero) = true := beq_iff_eq.mpr hv0
        have hb : B.baerConeAG3Set vx vy vz = false := by
          unfold baerConeAG3Set; rw [hv0, B.inCone1_zero]; rfl
        simp [h0, hb]
        omega
      · have hnz : ((vx, vy, vz) == B.vZero) = false := beq_false_of_ne hv0
        cases h1 : B.inCone1 (vx, vy, vz) <;> cases h2 : B.inCone1 (B.twistTInv (vx, vy, vz))
        · have hb : B.baerConeAG3Set vx vy vz = true := by
            unfold baerConeAG3Set; simp [h1, h2]
          simp [hnz, hb]
          omega
        · have hb : B.baerConeAG3Set vx vy vz = false := by
            unfold baerConeAG3Set; simp [h1, h2]
          simp [hnz, hb]
          omega
        · have hb : B.baerConeAG3Set vx vy vz = false := by
            unfold baerConeAG3Set; simp [h1, h2]
          simp [hnz, hb]
          omega
        · exfalso
          have hTv_ne0 : B.twistTInv (vx, vy, vz) ≠ B.vZero := fun h0 => hv0 (by
            have := congrArg B.twistT h0; rw [B.twistT_twistTInv, B.twistT_zero] at this; exact this)
          exact B.cone1_inter_cone2_zero hTv_ne0 h2 (by rw [B.twistT_twistTInv]; exact h1)
  have hzero_cnt : (allV.filter fun v => v == B.vZero).length = 1 := by
    have hsub1 : ∀ v ∈ allV.filter (fun v => v == B.vZero), v ∈ [B.vZero] := fun v hv =>
      List.mem_singleton.mpr (beq_iff_eq.mp (List.mem_filter.mp hv).2)
    have hsub2 : ∀ v ∈ [B.vZero], v ∈ allV.filter (fun v => v == B.vZero) := fun v hv => by
      rw [List.mem_singleton.mp hv]; exact List.mem_filter.mpr ⟨hallV_mem _, beq_iff_eq.mpr rfl⟩
    have h1 := length_le_of_subset_nodup (nodup_filter _ hallV_nd) hsub1
    have h2 := length_le_of_subset_nodup (List.pairwise_singleton _ B.vZero) hsub2
    simp at h1 h2; omega
  have hmain := hpart allV
  rw [← hcard_eq, hzero_cnt, hallV_len] at hmain
  change cardField3 Q B.baerConeAG3Set + 1 + cone1Nz.length + cone2Nz.length = Q ^ 3 at hmain
  rw [hcone2_eq, hcone1_cnt] at hmain
  show cardField3 Q B.baerConeAG3Set + 1 + 2 * (Q - 1) * (Q + q + 1) = Q ^ 3
  have h2m : 2 * (Q - 1) * (Q + q + 1) = (Q - 1) * (Q + q + 1) + (Q - 1) * (Q + q + 1) := by
    rw [Nat.mul_assoc]; omega
  omega

/-- **ALL-`q²` 2-DISJOINT-BAER-SUBPLANE CONE THEOREM (CREDITING SINGER 1938 / BAER 1946):**
    For EVERY finite field `F_q` with quadratic extension `F_{q²}` and irreducible cubic
    `c₀ t³ + c₁ t² + c₂ t - 1`, there exists an affine line-free subset `A ⊆ AG(3, F_{q²})`
    of exact cardinality `|A| = q⁶ - 2 q⁴ - 2 q³ + 2 q + 1 = Q³ - 2 Q² - 2 Q^{3/2} + 2 √Q + 1`! -/
theorem baer_cone_ag3_bound :
    ∃ A : Fin (q * q) → Fin (q * q) → Fin (q * q) → Bool,
      IsLineFreeField3 B.toField A ∧
      cardField3 (q * q) A + 1 + 2 * (q * q - 1) * (q * q + q + 1) = (q * q) ^ 3 :=
  ⟨B.baerConeAG3Set, B.baerConeAG3Set_isLineFree, B.baerConeAG3Set_exact_card⟩

end DisjointBaerCubic

/-! ### 6. Concrete Verified Finite Fields `F₃`, `F₅` and Extensions `F₉`, `F₂₅` -/

def fieldF3 : FiniteFieldData 3 where
  zero := ⟨0, by decide⟩
  one  := ⟨1, by decide⟩
  add  := fun a b => ⟨(a.val + b.val) % 3, Nat.mod_lt _ (by decide)⟩
  neg  := fun a => ⟨(3 - a.val) % 3, Nat.mod_lt _ (by decide)⟩
  mul  := fun a b => ⟨(a.val * b.val) % 3, Nat.mod_lt _ (by decide)⟩
  inv  := fun a => a
  zero_ne_one := by decide
  add_comm  := by decide
  add_assoc := by decide
  zero_add  := by decide
  add_neg   := by decide
  mul_comm  := by decide
  mul_assoc := by decide
  one_mul   := by decide
  mul_add   := by decide
  mul_inv   := by decide

def fieldF5 : FiniteFieldData 5 where
  zero := ⟨0, by decide⟩
  one  := ⟨1, by decide⟩
  add  := fun a b => ⟨(a.val + b.val) % 5, Nat.mod_lt _ (by decide)⟩
  neg  := fun a => ⟨(5 - a.val) % 5, Nat.mod_lt _ (by decide)⟩
  mul  := fun a b => ⟨(a.val * b.val) % 5, Nat.mod_lt _ (by decide)⟩
  inv  := fun a => ⟨(a.val * a.val * a.val) % 5, Nat.mod_lt _ (by decide)⟩
  zero_ne_one := by decide
  add_comm  := by decide
  add_assoc := by decide
  zero_add  := by decide
  add_neg   := by decide
  mul_comm  := by decide
  mul_assoc := by decide
  one_mul   := by decide
  mul_add   := by decide
  mul_inv   := by decide

/-- `F₉ = F₃[ω] / (ω² - 2)`. -/
def quadExtF9 : QuadExtData 3 where
  base  := fieldF3
  u     := ⟨0, by decide⟩
  v     := ⟨2, by decide⟩
  irred := by decide

/-- `F₂₅ = F₅[ω] / (ω² - 2)`. -/
def quadExtF25 : QuadExtData 5 where
  base  := fieldF5
  u     := ⟨0, by decide⟩
  v     := ⟨2, by decide⟩
  irred := by decide

/-- Concrete Corollary 1: `r₉(AG(3, F₉)) ≥ 516` via Zero-Deletion Subfield Theorem (`ℓ = 1`). -/
theorem ag3_f9_subfield_ge_516 :
    ∃ A : Fin 9 → Fin 9 → Fin 9 → Bool,
      IsLineFreeField3 quadExtF9.toField A ∧ 516 ≤ cardField3 9 A := by
  rcases quadExtF9.subfield_ag3_zero_deletion 1 (by decide) with ⟨A, hlf, hcard⟩
  change cardField3 9 A + 6 = 522 at hcard
  exact ⟨A, hlf, by omega⟩

/-- Concrete Corollary 2: `r₂₅(AG(3, F₂₅)) ≥ 13846` via Zero-Deletion Subfield Theorem (`ℓ = 2`). -/
theorem ag3_f25_subfield_ge_13846 :
    ∃ A : Fin 25 → Fin 25 → Fin 25 → Bool,
      IsLineFreeField3 quadExtF25.toField A ∧ 13846 ≤ cardField3 25 A := by
  rcases quadExtF25.subfield_ag3_zero_deletion 2 (by decide) with ⟨A, hlf, hcard⟩
  change cardField3 25 A + 30 = 13876 at hcard
  exact ⟨A, hlf, by omega⟩

/-- Irreducible cubic `t³ - t - 1` over `F₃` (i.e. `c₀ = 1, c₁ = 0, c₂ = 2`). -/
def baerF9 : DisjointBaerCubic 3 where
  toQuadExtData := quadExtF9
  c0 := ⟨1, by decide⟩
  c1 := ⟨0, by decide⟩
  c2 := ⟨2, by decide⟩
  c0_ne_zero := by decide
  cubic_no_root := by decide

/-- Irreducible cubic `4 t³ + 4 t - 1 = -(t³ + t + 1)` over `F₅` (i.e. `c₀ = 4, c₁ = 0, c₂ = 4`). -/
def baerF25 : DisjointBaerCubic 5 where
  toQuadExtData := quadExtF25
  c0 := ⟨4, by decide⟩
  c1 := ⟨0, by decide⟩
  c2 := ⟨4, by decide⟩
  c0_ne_zero := by decide
  cubic_no_root := by decide

/-- **Concrete Corollary 3:** `r₉(AG(3, F₉)) ≥ 520` via 2-Disjoint-Baer-Subplane Cone Theorem (+8 over cube 512). -/
theorem ag3_f9_baer_ge_520 :
    ∃ A : Fin 9 → Fin 9 → Fin 9 → Bool,
      IsLineFreeField3 quadExtF9.toField A ∧ 520 ≤ cardField3 9 A := by
  rcases baerF9.baer_cone_ag3_bound with ⟨A, hlf, hcard⟩
  change cardField3 9 A + 1 + 208 = 729 at hcard
  exact ⟨A, hlf, by omega⟩

/-- **Concrete Corollary 4:** `r₂₅(AG(3, F₂₅)) ≥ 14136` via 2-Disjoint-Baer-Subplane Cone Theorem (+312 over cube 13824). -/
theorem ag3_f25_baer_ge_14136 :
    ∃ A : Fin 25 → Fin 25 → Fin 25 → Bool,
      IsLineFreeField3 quadExtF25.toField A ∧ 14136 ≤ cardField3 25 A := by
  rcases baerF25.baer_cone_ag3_bound with ⟨A, hlf, hcard⟩
  change cardField3 25 A + 1 + 1488 = 15625 at hcard
  exact ⟨A, hlf, by omega⟩

end CrownSweep.SubfieldAndBaerAG3
