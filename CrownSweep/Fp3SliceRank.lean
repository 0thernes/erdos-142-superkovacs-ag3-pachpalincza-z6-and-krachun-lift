/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648).
Independent Researcher, Spokane, Washington, USA.

Self-contained zero-Mathlib, pure-kernel proof of:
  1. Tao's diagonal slice-rank lemma over `𝔽₃`,
  2. The Ellenberg–Gijswijt cap-set bound `|U| ≤ 3 * M₃(n, ⌊2n/3⌋)` for every 3-AP-free
     subset `U ⊆ 𝔽₃^n`, and
  3. Exact pure-`Nat` Chernoff upper bound `M₃(m, ⌊2m/3⌋) * 625^m ≤ 1722^m`
     (base `1722 / 625 = 2.7552 < 2.756`, certified via `u = 593, v = 1000`).
-/
import CrownSweep.Core

namespace CrownSweep.Fp3SliceRank

open CrownSweep.Core

/-! ### 1. Exact Arithmetic on `𝔽₃ = Fin 3` -/

abbrev F3 := Fin 3

def f3Zero : F3 := ⟨0, by decide⟩
def f3One  : F3 := ⟨1, by decide⟩
def f3Two  : F3 := ⟨2, by decide⟩

def f3Add (a b : F3) : F3 := ⟨(a.val + b.val) % 3, Nat.mod_lt _ (by decide)⟩
def f3Mul (a b : F3) : F3 := ⟨(a.val * b.val) % 3, Nat.mod_lt _ (by decide)⟩
def f3Neg (a : F3) : F3 := ⟨(3 - a.val) % 3, Nat.mod_lt _ (by decide)⟩
def f3Sub (a b : F3) : F3 := f3Add a (f3Neg b)
def f3Inv (a : F3) : F3 := a -- in 𝔽₃, 1⁻¹ = 1 and 2⁻¹ = 2!

def f3Pow (a : F3) : Nat → F3
  | 0     => f3One
  | k + 1 => f3Mul a (f3Pow a k)

theorem f3Add_comm  (a b : F3) : f3Add a b = f3Add b a := by revert a b; decide
theorem f3Add_assoc (a b c : F3) : f3Add (f3Add a b) c = f3Add a (f3Add b c) := by revert a b c; decide
theorem f3Add_zero  (a : F3) : f3Add a f3Zero = a := by revert a; decide
theorem f3Zero_add  (a : F3) : f3Add f3Zero a = a := by revert a; decide
theorem f3Add_neg   (a : F3) : f3Add a (f3Neg a) = f3Zero := by revert a; decide
theorem f3Neg_add   (a : F3) : f3Add (f3Neg a) a = f3Zero := by revert a; decide
theorem f3Sub_self  (a : F3) : f3Sub a a = f3Zero := by revert a; decide
theorem f3Mul_comm  (a b : F3) : f3Mul a b = f3Mul b a := by revert a b; decide
theorem f3Mul_assoc (a b c : F3) : f3Mul (f3Mul a b) c = f3Mul a (f3Mul b c) := by revert a b c; decide
theorem f3Mul_zero  (a : F3) : f3Mul a f3Zero = f3Zero := by revert a; decide
theorem f3Zero_mul  (a : F3) : f3Mul f3Zero a = f3Zero := by revert a; decide
theorem f3Mul_one   (a : F3) : f3Mul a f3One = a := by revert a; decide
theorem f3One_mul   (a : F3) : f3Mul f3One a = a := by revert a; decide
theorem f3Mul_add   (a b c : F3) : f3Mul a (f3Add b c) = f3Add (f3Mul a b) (f3Mul a c) := by revert a b c; decide
theorem f3Add_mul   (a b c : F3) : f3Mul (f3Add a b) c = f3Add (f3Mul a c) (f3Mul b c) := by revert a b c; decide
theorem f3Mul_neg   (a b : F3) : f3Mul a (f3Neg b) = f3Neg (f3Mul a b) := by revert a b; decide
theorem f3Neg_mul   (a b : F3) : f3Mul (f3Neg a) b = f3Neg (f3Mul a b) := by revert a b; decide
theorem f3Neg_neg   (a : F3) : f3Neg (f3Neg a) = a := by revert a; decide
theorem f3Neg_zero  : f3Neg f3Zero = f3Zero := by decide
theorem f3Neg_add_distrib (a b : F3) : f3Neg (f3Add a b) = f3Add (f3Neg a) (f3Neg b) := by revert a b; decide

theorem f3Mul_inv {a : F3} (ha : a ≠ f3Zero) : f3Mul a (f3Inv a) = f3One := by
  revert a ha; decide

theorem f3Mul_ne_zero {a b : F3} (ha : a ≠ f3Zero) (hb : b ≠ f3Zero) : f3Mul a b ≠ f3Zero := by
  revert a b ha hb; decide

theorem f3_indicator_sq (u : F3) :
    f3Sub f3One (f3Pow u 2) = if u = f3Zero then f3One else f3Zero := by
  revert u; decide

theorem f3_self_triple (a : F3) : f3Add a (f3Add a a) = f3Zero := by
  revert a; decide

/-! ### 2. Finite Sums in `𝔽₃` -/

def sumF3 (N : Nat) (f : Fin N → F3) : F3 :=
  (List.finRange N).foldr (fun i acc => f3Add (f i) acc) f3Zero

theorem foldr_f3Add_congr {α : Type} (l : List α) (f g : α → F3)
    (h : ∀ x, x ∈ l → f x = g x) :
    l.foldr (fun x acc => f3Add (f x) acc) f3Zero =
    l.foldr (fun x acc => f3Add (g x) acc) f3Zero := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldr_cons]
    rw [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem sumF3_congr {N : Nat} {f g : Fin N → F3} (h : ∀ i, f i = g i) :
    sumF3 N f = sumF3 N g :=
  foldr_f3Add_congr (List.finRange N) f g (fun i _ => h i)

theorem foldr_f3Add_zero {α : Type} (l : List α) :
    l.foldr (fun _ acc => f3Add f3Zero acc) f3Zero = f3Zero := by
  induction l with
  | nil => rfl
  | cons _ t ih => rw [List.foldr_cons, ih, f3Zero_add]

theorem sumF3_zero (N : Nat) : sumF3 N (fun _ => f3Zero) = f3Zero :=
  foldr_f3Add_zero (List.finRange N)

theorem foldr_f3Add_add {α : Type} (l : List α) (f g : α → F3) :
    l.foldr (fun x acc => f3Add (f3Add (f x) (g x)) acc) f3Zero =
    f3Add (l.foldr (fun x acc => f3Add (f x) acc) f3Zero)
          (l.foldr (fun x acc => f3Add (g x) acc) f3Zero) := by
  induction l with
  | nil => simp [f3Add_zero]
  | cons a t ih =>
    simp only [List.foldr_cons, ih]
    rw [f3Add_assoc, f3Add_assoc, f3Add_comm (g a), f3Add_assoc, f3Add_comm _ (g a)]

theorem sumF3_add (N : Nat) (f g : Fin N → F3) :
    sumF3 N (fun i => f3Add (f i) (g i)) = f3Add (sumF3 N f) (sumF3 N g) :=
  foldr_f3Add_add (List.finRange N) f g

theorem foldr_f3Add_mul_left {α : Type} (c : F3) (l : List α) (f : α → F3) :
    l.foldr (fun x acc => f3Add (f3Mul c (f x)) acc) f3Zero =
    f3Mul c (l.foldr (fun x acc => f3Add (f x) acc) f3Zero) := by
  induction l with
  | nil => simp [f3Mul_zero]
  | cons a t ih => simp only [List.foldr_cons, ih, f3Mul_add]

theorem sumF3_mul_left (N : Nat) (c : F3) (f : Fin N → F3) :
    sumF3 N (fun i => f3Mul c (f i)) = f3Mul c (sumF3 N f) :=
  foldr_f3Add_mul_left c (List.finRange N) f

theorem sumF3_mul_right (N : Nat) (f : Fin N → F3) (c : F3) :
    sumF3 N (fun i => f3Mul (f i) c) = f3Mul (sumF3 N f) c := by
  rw [sumF3_congr (fun i => f3Mul_comm (f i) c), sumF3_mul_left, f3Mul_comm]

theorem foldr_f3Add_neg {α : Type} (l : List α) (f : α → F3) :
    l.foldr (fun x acc => f3Add (f3Neg (f x)) acc) f3Zero =
    f3Neg (l.foldr (fun x acc => f3Add (f x) acc) f3Zero) := by
  induction l with
  | nil => exact f3Neg_zero.symm
  | cons a t ih => simp only [List.foldr_cons, ih, f3Neg_add_distrib]

theorem sumF3_neg (N : Nat) (f : Fin N → F3) :
    sumF3 N (fun i => f3Neg (f i)) = f3Neg (sumF3 N f) :=
  foldr_f3Add_neg (List.finRange N) f

theorem foldr_f3Add_comm {α β : Type} (l₁ : List α) (l₂ : List β) (f : α → β → F3) :
    l₁.foldr (fun a acc => f3Add (l₂.foldr (fun b acc' => f3Add (f a b) acc') f3Zero) acc) f3Zero =
    l₂.foldr (fun b acc' => f3Add (l₁.foldr (fun a acc => f3Add (f a b) acc) f3Zero) acc') f3Zero := by
  induction l₁ with
  | nil => simp [foldr_f3Add_zero]
  | cons a t ih => simp only [List.foldr_cons, ih, ← foldr_f3Add_add]

theorem sumF3_comm {M N : Nat} (f : Fin M → Fin N → F3) :
    sumF3 M (fun i => sumF3 N (fun j => f i j)) =
    sumF3 N (fun j => sumF3 M (fun i => f i j)) :=
  foldr_f3Add_comm (List.finRange M) (List.finRange N) f

theorem foldr_f3Add_kronecker {α : Type} [DecidableEq α]
    (l : List α) (hnd : l.Nodup) (x₀ : α) (hx₀ : x₀ ∈ l) (c : F3) :
    l.foldr (fun x acc => f3Add (if x = x₀ then c else f3Zero) acc) f3Zero = c := by
  induction l with
  | nil => cases hx₀
  | cons a t ih =>
    simp only [List.foldr_cons]
    by_cases ha : a = x₀
    · subst ha
      have hna : a ∉ t := (List.nodup_cons.mp hnd).1
      have hzero : t.foldr (fun x acc => f3Add (if x = a then c else f3Zero) acc) f3Zero = f3Zero := by
        rw [foldr_f3Add_congr t _ (fun _ => f3Zero) (fun x hx => by
          have hne : x ≠ a := fun h => hna (h ▸ hx)
          simp [hne])]
        exact foldr_f3Add_zero t
      simp only [↓reduceIte, hzero, f3Add_zero]
    · simp only [ha, ↓reduceIte, f3Zero_add]
      rcases List.mem_cons.mp hx₀ with rfl | hmt
      · exact absurd rfl ha
      · exact ih (List.nodup_cons.mp hnd).2 hmt

theorem sumF3_kronecker {N : Nat} (x₀ : Fin N) (c : F3) :
    sumF3 N (fun x => if x = x₀ then c else f3Zero) = c :=
  foldr_f3Add_kronecker (List.finRange N) (List.nodup_finRange N) x₀ (List.mem_finRange x₀) c

theorem foldr_f3Add_append {α : Type} (l₁ l₂ : List α) (f : α → F3) :
    (l₁ ++ l₂).foldr (fun x acc => f3Add (f x) acc) f3Zero =
    f3Add (l₁.foldr (fun x acc => f3Add (f x) acc) f3Zero)
          (l₂.foldr (fun x acc => f3Add (f x) acc) f3Zero) := by
  induction l₁ with
  | nil => simp [f3Zero_add]
  | cons a t ih => simp only [List.cons_append, List.foldr_cons, ih, f3Add_assoc]

theorem sumF3_succ (N : Nat) (f : Fin (N + 1) → F3) :
    sumF3 (N + 1) f = f3Add (f ⟨0, Nat.succ_pos N⟩) (sumF3 N (fun i => f i.succ)) := by
  unfold sumF3
  rw [List.finRange_succ, List.foldr_cons]
  have aux : ∀ l : List (Fin N),
      (l.map Fin.succ).foldr (fun i acc => f3Add (f i) acc) f3Zero =
      l.foldr (fun i acc => f3Add (f i.succ) acc) f3Zero := by
    intro l; induction l with
    | nil => rfl
    | cons a t ih => simp only [List.map_cons, List.foldr_cons, ih]
  rw [aux]; rfl

theorem sumF3_bij {M N : Nat} (e : Fin M → Fin N) (inv : Fin N → Fin M)
    (he : ∀ i, inv (e i) = i) (hi : ∀ j, e (inv j) = j) (f : Fin N → F3) :
    sumF3 M (fun i => f (e i)) = sumF3 N f := by
  have h1 : ∀ i : Fin M, f (e i) = sumF3 N (fun j => if j = e i then f j else f3Zero) := by
    intro i
    have hpt : ∀ j : Fin N, (if j = e i then f j else f3Zero) = (if j = e i then f (e i) else f3Zero) := by
      intro j
      by_cases hje : j = e i
      · subst hje; simp
      · simp [hje]
    rw [sumF3_congr hpt]
    exact (sumF3_kronecker (e i) (f (e i))).symm
  rw [sumF3_congr h1, sumF3_comm]
  apply sumF3_congr; intro j
  have h2 : ∀ i : Fin M, (if j = e i then f j else f3Zero) = (if i = inv j then f j else f3Zero) := by
    intro i; by_cases hij : i = inv j
    · subst hij; rw [hi j]; simp
    · have hne : j ≠ e i := fun h => hij (by rw [h, he i])
      simp [hij, hne]
  rw [sumF3_congr h2]
  exact sumF3_kronecker (inv j) (f j)

/-! ### 3. Constructive Homogeneous Linear System & Tao's Diagonal Slice-Rank Lemma Over `𝔽₃` -/

def finSkip {N : Nat} (j₀ : Fin (N + 1)) (k : Fin N) : Fin (N + 1) :=
  if _ : k.val < j₀.val then ⟨k.val, Nat.lt_trans k.isLt (Nat.lt_succ_self N)⟩
  else ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩

theorem sumF3_punch_out (N : Nat) (j₀ : Fin (N + 1)) (f : Fin (N + 1) → F3) :
    sumF3 (N + 1) f = f3Add (f j₀) (sumF3 N (fun k => f (finSkip j₀ k))) := by
  let e : Fin (N + 1) → Fin (N + 1) := fun idx =>
    match idx with
    | ⟨0, _⟩ => j₀
    | ⟨k + 1, hk⟩ => finSkip j₀ ⟨k, Nat.lt_of_succ_lt_succ hk⟩
  let inv : Fin (N + 1) → Fin (N + 1) := fun x =>
    if _ : x.val = j₀.val then ⟨0, Nat.succ_pos N⟩
    else if _ : x.val < j₀.val then ⟨x.val + 1, by have := j₀.isLt; omega⟩
    else ⟨x.val, x.isLt⟩
  have he : ∀ idx : Fin (N + 1), inv (e idx) = idx := by
    intro ⟨idx, hidx⟩
    cases idx with
    | zero => change inv j₀ = ⟨0, Nat.succ_pos N⟩; dsimp only [inv]; simp
    | succ k =>
      apply Fin.ext
      change (inv (finSkip j₀ ⟨k, Nat.lt_of_succ_lt_succ hidx⟩)).val = k + 1
      dsimp only [finSkip, inv]
      by_cases hlt : k < j₀.val
      · have hne : ¬(k = j₀.val) := by omega
        simp [hlt, hne]
      · have hne : ¬(k + 1 = j₀.val) := by omega
        have hnl : ¬(k + 1 < j₀.val) := by omega
        simp [hlt, hne, hnl]
  have hi : ∀ x : Fin (N + 1), e (inv x) = x := by
    intro ⟨xv, hxv⟩
    apply Fin.ext
    dsimp only [inv]
    by_cases hx : xv = j₀.val
    · simp only [hx, ↓reduceDIte]; rfl
    · by_cases hlt : xv < j₀.val
      · simp only [hx, hlt, ↓reduceDIte]
        change (finSkip j₀ ⟨xv, _⟩).val = xv
        dsimp only [finSkip]; simp [hlt]
      · simp only [hx, hlt, ↓reduceDIte]
        cases xv with
        | zero => exfalso; omega
        | succ k =>
          change (finSkip j₀ ⟨k, _⟩).val = k + 1
          dsimp only [finSkip]
          have hnl : ¬(k < j₀.val) := by omega
          simp [hnl]
  rw [← sumF3_bij e inv he hi f, sumF3_succ]; rfl

theorem f3_homogeneous_nontrivial_sol :
    ∀ (m N : Nat), m < N →
      ∀ (A : Fin m → Fin N → F3),
        ∃ v : Fin N → F3,
          (∃ j : Fin N, v j ≠ f3Zero) ∧
          (∀ i : Fin m, sumF3 N (fun j => f3Mul (A i j) (v j)) = f3Zero) := by
  intro m
  induction m with
  | zero =>
    intro N hN A
    refine ⟨fun j => if j.val = 0 then f3One else f3Zero, ⟨⟨0, hN⟩, by simp; decide⟩, fun i => Fin.elim0 i⟩
  | succ m ih =>
    intro N hN A
    have hrow0 : (∃ j₀ : Fin N, A ⟨0, Nat.succ_pos m⟩ j₀ ≠ f3Zero) ∨
                 (∀ j : Fin N, A ⟨0, Nat.succ_pos m⟩ j = f3Zero) := by
      have aux : ∀ k : Nat, k ≤ N →
          (∃ j₀ : Fin N, j₀.val < k ∧ A ⟨0, Nat.succ_pos m⟩ j₀ ≠ f3Zero) ∨
          (∀ j : Fin N, j.val < k → A ⟨0, Nat.succ_pos m⟩ j = f3Zero) := by
        intro k; induction k with
        | zero => intro _; exact Or.inr (fun j hj => by omega)
        | succ k ihk =>
          intro hk
          by_cases hcur : A ⟨0, Nat.succ_pos m⟩ ⟨k, hk⟩ ≠ f3Zero
          · exact Or.inl ⟨⟨k, hk⟩, Nat.lt_succ_self k, hcur⟩
          · rcases ihk (by omega) with ⟨j₀, hj₀, hnz⟩ | hall
            · exact Or.inl ⟨j₀, by omega, hnz⟩
            · refine Or.inr (fun j hj => ?_)
              by_cases hjk : j.val = k
              · have hjeq : j = ⟨k, hk⟩ := Fin.ext hjk
                rw [hjeq]; by_cases h0 : A ⟨0, Nat.succ_pos m⟩ ⟨k, hk⟩ = f3Zero; exact h0; exact absurd h0 hcur
              · exact hall j (by omega)
      rcases aux N (Nat.le_refl N) with ⟨j₀, _, hnz⟩ | hall
      · exact Or.inl ⟨j₀, hnz⟩
      · exact Or.inr (fun j => hall j j.isLt)
    rcases hrow0 with ⟨j₀, hj₀_nz⟩ | hall_zero
    · cases N with
      | zero => omega
      | succ N' =>
        let a00 := A ⟨0, Nat.succ_pos m⟩ j₀
        let inv00 := f3Inv a00
        have hinv : f3Mul a00 inv00 = f3One := f3Mul_inv hj₀_nz
        let A' : Fin m → Fin N' → F3 := fun i k =>
          let j := finSkip j₀ k
          f3Sub (A i.succ j) (f3Mul (f3Mul (A i.succ j₀) inv00) (A ⟨0, Nat.succ_pos m⟩ j))
        rcases ih N' (by omega) A' with ⟨w, ⟨k₀, hk₀_nz⟩, hw_sol⟩
        let vj0 : F3 := f3Neg (f3Mul inv00 (sumF3 N' (fun k => f3Mul (A ⟨0, Nat.succ_pos m⟩ (finSkip j₀ k)) (w k))))
        let v : Fin (N' + 1) → F3 := fun j =>
          if _ : j.val = j₀.val then vj0
          else if _ : j.val < j₀.val then w ⟨j.val, by have := j₀.isLt; omega⟩
          else w ⟨j.val - 1, by have := j.isLt; omega⟩
        have hv_j0 : v j₀ = vj0 := by simp [v]
        have hv_above : ∀ k : Fin N', v (finSkip j₀ k) = w k := by
          intro k; dsimp only [v, finSkip]
          by_cases hlt : k.val < j₀.val
          · have hne : ¬(k.val = j₀.val) := by omega
            simp [hlt, hne]
          · have hne : ¬(k.val + 1 = j₀.val) := by omega
            have hnl : ¬(k.val + 1 < j₀.val) := by omega
            simp [hlt, hne, hnl]
        refine ⟨v, ⟨finSkip j₀ k₀, by rw [hv_above]; exact hk₀_nz⟩, fun i => ?_⟩
        rw [sumF3_punch_out N' j₀, hv_j0, sumF3_congr (fun k => by rw [hv_above k])]
        cases i using Fin.cases with
        | zero =>
          change f3Add (f3Mul a00 vj0) (sumF3 N' (fun k => f3Mul (A ⟨0, Nat.succ_pos m⟩ (finSkip j₀ k)) (w k))) = f3Zero
          dsimp only [vj0]
          rw [f3Mul_neg, ← f3Mul_assoc, hinv, f3One_mul, f3Neg_add]
        | succ i' =>
          have hi' := hw_sol i'
          dsimp only [A'] at hi'
          have hexp : ∀ k : Fin N',
              f3Mul (f3Sub (A i'.succ (finSkip j₀ k))
                           (f3Mul (f3Mul (A i'.succ j₀) inv00) (A ⟨0, Nat.succ_pos m⟩ (finSkip j₀ k)))) (w k) =
              f3Add (f3Mul (A i'.succ (finSkip j₀ k)) (w k))
                    (f3Neg (f3Mul (f3Mul (A i'.succ j₀) inv00) (f3Mul (A ⟨0, Nat.succ_pos m⟩ (finSkip j₀ k)) (w k)))) := by
            intro k; unfold f3Sub; rw [f3Add_mul, f3Neg_mul, f3Mul_assoc]
          rw [sumF3_congr hexp, sumF3_add, sumF3_neg, sumF3_mul_left, f3Mul_assoc, ← f3Mul_neg] at hi'
          change f3Add (f3Mul (A i'.succ j₀) vj0) _ = f3Zero
          rw [f3Add_comm]; exact hi'
    · rcases ih N (by omega) (fun i => A i.succ) with ⟨v, hnz, hv⟩
      refine ⟨v, hnz, fun i => ?_⟩
      cases i using Fin.cases with
      | zero =>
        rw [sumF3_congr (fun j => by
          have hz : A 0 j = f3Zero := hall_zero j
          rw [hz, f3Zero_mul]), sumF3_zero]
      | succ i' => exact hv i'

def suppListF3 {N : Nat} (v : Fin N → F3) : List (Fin N) :=
  (List.finRange N).filter (fun j => decide (v j ≠ f3Zero))

theorem mem_suppListF3_iff {N : Nat} (v : Fin N → F3) (j : Fin N) :
    j ∈ suppListF3 v ↔ v j ≠ f3Zero := by
  simp [suppListF3]

theorem suppListF3_nodup {N : Nat} (v : Fin N → F3) : (suppListF3 v).Nodup :=
  nodup_filter _ (List.nodup_finRange N)

theorem suppListF3_length_le {N : Nat} (v : Fin N → F3) : (suppListF3 v).length ≤ N := by
  unfold suppListF3
  have h := List.length_filter_le (fun j => decide (v j ≠ f3Zero)) (List.finRange N)
  simpa only [List.length_finRange] using h

theorem list_nodup_get_inj {α : Type} {l : List α} (hnd : l.Nodup) {i j : Fin l.length}
    (h : l.get i = l.get j) : i = j := by
  induction l with
  | nil => exact Fin.elim0 i
  | cons a t ih =>
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => rfl
      | succ j' =>
        exfalso; change a = t.get j' at h
        exact (List.nodup_cons.mp hnd).1 (h ▸ List.get_mem t j')
    | succ i' =>
      cases j using Fin.cases with
      | zero =>
        exfalso; change t.get i' = a at h
        exact (List.nodup_cons.mp hnd).1 (h.symm ▸ List.get_mem t i')
      | succ j' => exact congrArg Fin.succ (ih (List.nodup_cons.mp hnd).2 h)

theorem f3_kernel_large_support (r₁ N : Nat) (F : Fin r₁ → Fin N → F3) :
    ∃ v : Fin N → F3,
      (∀ a : Fin r₁, sumF3 N (fun x => f3Mul (F a x) (v x)) = f3Zero) ∧
      N ≤ r₁ + (suppListF3 v).length := by
  have step : ∀ v : Fin N → F3,
      (∀ a : Fin r₁, sumF3 N (fun x => f3Mul (F a x) (v x)) = f3Zero) →
      r₁ + (suppListF3 v).length < N →
      ∃ v' : Fin N → F3,
        (∀ a : Fin r₁, sumF3 N (fun x => f3Mul (F a x) (v' x)) = f3Zero) ∧
        (suppListF3 v).length < (suppListF3 v').length := by
    intro v hv hlt
    let supp := suppListF3 v
    let s := supp.length
    let A : Fin (r₁ + s) → Fin N → F3 := fun i x =>
      if hi : i.val < r₁ then F ⟨i.val, hi⟩ x
      else
        let idx : Fin s := ⟨i.val - r₁, by omega⟩
        if x = supp.get idx then f3One else f3Zero
    rcases f3_homogeneous_nontrivial_sol (r₁ + s) N hlt A with ⟨w, ⟨j₀, hj₀_nz⟩, hw⟩
    have hw_ker : ∀ a : Fin r₁, sumF3 N (fun x => f3Mul (F a x) (w x)) = f3Zero := by
      intro a
      have ha := hw ⟨a.val, by omega⟩
      dsimp only [A] at ha; simp only [a.isLt, ↓reduceDIte] at ha; exact ha
    have hw_disj : ∀ x : Fin N, v x ≠ f3Zero → w x = f3Zero := by
      intro x hx
      have hmem : x ∈ supp := (mem_suppListF3_iff v x).mpr hx
      rcases List.mem_iff_get.mp hmem with ⟨idx, hidx⟩
      have hi := hw ⟨r₁ + idx.val, by have := idx.isLt; dsimp only [s]; omega⟩
      dsimp only [A] at hi
      have hnot : ¬(r₁ + idx.val < r₁) := by omega
      simp only [hnot, ↓reduceDIte] at hi
      have hidx_eq : (⟨r₁ + idx.val - r₁, by have := idx.isLt; dsimp only [s]; omega⟩ : Fin s) = idx := Fin.ext (by simp)
      rw [hidx_eq, hidx] at hi
      have hpt : ∀ y : Fin N, f3Mul (if y = x then f3One else f3Zero) (w y) =
          if y = x then w x else f3Zero := by
        intro y
        by_cases hyx : y = x
        · subst hyx; simp [f3One_mul]
        · simp [hyx, f3Zero_mul]
      rw [sumF3_congr hpt, sumF3_kronecker] at hi; exact hi
    let v' : Fin N → F3 := fun x => f3Add (v x) (w x)
    refine ⟨v', fun a => by
      rw [sumF3_congr (fun x => f3Mul_add (F a x) (v x) (w x)), sumF3_add, hv a, hw_ker a, f3Add_zero], ?_⟩
    have hsub : ∀ x, x ∈ suppListF3 v → x ∈ suppListF3 v' := by
      intro x hx
      have hvx := (mem_suppListF3_iff v x).mp hx
      rw [mem_suppListF3_iff]; dsimp only [v']; rw [hw_disj x hvx, f3Add_zero]; exact hvx
    have hj0_not : j₀ ∉ suppListF3 v := fun hm => hj₀_nz (hw_disj j₀ ((mem_suppListF3_iff v j₀).mp hm))
    have hj0_in : j₀ ∈ suppListF3 v' := by
      rw [mem_suppListF3_iff]
      have hvj0 : v j₀ = f3Zero := by
        by_cases h : v j₀ = f3Zero; exact h; exact absurd ((mem_suppListF3_iff v j₀).mpr h) hj0_not
      dsimp only [v']; rw [hvj0, f3Zero_add]; exact hj₀_nz
    have hnd2 : (j₀ :: suppListF3 v).Nodup := List.nodup_cons.mpr ⟨hj0_not, suppListF3_nodup v⟩
    have hs2 : ∀ z, z ∈ j₀ :: suppListF3 v → z ∈ suppListF3 v' := by
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hzt
      · exact hj0_in
      · exact hsub z hzt
    have hle := length_le_of_subset_nodup hnd2 hs2
    simp only [List.length_cons] at hle; omega
  have loop : ∀ fuel : Nat, ∀ v : Fin N → F3,
      N - (suppListF3 v).length ≤ fuel →
      (∀ a : Fin r₁, sumF3 N (fun x => f3Mul (F a x) (v x)) = f3Zero) →
      ∃ v' : Fin N → F3,
        (∀ a : Fin r₁, sumF3 N (fun x => f3Mul (F a x) (v' x)) = f3Zero) ∧
        N ≤ r₁ + (suppListF3 v').length := by
    intro fuel; induction fuel with
    | zero => intro v hfuel hv; exact ⟨v, hv, by omega⟩
    | succ fuel ih =>
      intro v hfuel hv
      by_cases hdone : N ≤ r₁ + (suppListF3 v).length
      · exact ⟨v, hv, hdone⟩
      · rcases step v hv (by omega) with ⟨v', hv', hinc⟩
        exact ih v' (by have := suppListF3_length_le v'; omega) hv'
  exact loop N (fun _ => f3Zero) (Nat.sub_le _ _) (fun a => by
    rw [sumF3_congr (fun x => f3Mul_zero (F a x)), sumF3_zero])

/-- **Tao's Diagonal Slice-Rank Lemma Over `𝔽₃`** (zero Mathlib, standard Lean axioms only). -/
theorem diag_srank_ge_card_f3 (N r₁ r₂ r₃ : Nat)
    (T : Fin N → Fin N → Fin N → F3)
    (hdiag : ∀ x : Fin N, T x x x ≠ f3Zero)
    (hoff : ∀ x y z : Fin N, T x y z ≠ f3Zero → x = y ∧ y = z)
    (f₁ : Fin r₁ → Fin N → F3) (g₁ : Fin r₁ → Fin N → Fin N → F3)
    (f₂ : Fin r₂ → Fin N → F3) (g₂ : Fin r₂ → Fin N → Fin N → F3)
    (f₃ : Fin r₃ → Fin N → F3) (g₃ : Fin r₃ → Fin N → Fin N → F3)
    (hdecomp : ∀ x y z : Fin N,
      T x y z =
        f3Add (sumF3 r₁ (fun a => f3Mul (f₁ a x) (g₁ a y z)))
              (f3Add (sumF3 r₂ (fun b => f3Mul (f₂ b y) (g₂ b x z)))
                     (sumF3 r₃ (fun c => f3Mul (f₃ c z) (g₃ c x y))))) :
    N ≤ r₁ + r₂ + r₃ := by
  rcases f3_kernel_large_support r₁ N f₁ with ⟨v, hv_ker, hv_supp⟩
  by_cases hle : N ≤ r₁ + r₂ + r₃
  · exact hle
  · exfalso
    let supp := suppListF3 v
    let s := supp.length
    have hlt_s : r₂ + r₃ < s := by change r₂ + r₃ < (suppListF3 v).length; omega
    let W : Fin (r₂ + r₃) → Fin s → F3 := fun idx k =>
      let z := supp.get k
      if hi : idx.val < r₂ then sumF3 N (fun x => f3Mul (v x) (g₂ ⟨idx.val, hi⟩ x z))
      else f₃ ⟨idx.val - r₂, by have := idx.isLt; omega⟩ z
    rcases f3_homogeneous_nontrivial_sol (r₂ + r₃) s hlt_s W with ⟨u, ⟨k₀, hk₀_nz⟩, hu_sol⟩
    let y₀ : Fin N := supp.get k₀
    have hy0_nz : v y₀ ≠ f3Zero := (mem_suppListF3_iff v y₀).mp (List.get_mem supp k₀)
    have hM_diag : ∀ z : Fin N,
        sumF3 N (fun x => f3Mul (v x) (T x y₀ z)) =
        if z = y₀ then f3Mul (v y₀) (T y₀ y₀ y₀) else f3Zero := by
      intro z
      by_cases hzy : z = y₀
      · rw [hzy]; simp only [↓reduceIte]
        have hpt : ∀ x : Fin N, f3Mul (v x) (T x y₀ y₀) =
            if x = y₀ then f3Mul (v y₀) (T y₀ y₀ y₀) else f3Zero := by
          intro x; by_cases hxy : x = y₀
          · rw [hxy]; simp
          · simp only [hxy, ↓reduceIte]
            have hT0 : T x y₀ y₀ = f3Zero := by
              by_cases h : T x y₀ y₀ = f3Zero; exact h; exact absurd (hoff x y₀ y₀ h).1 hxy
            rw [hT0, f3Mul_zero]
        rw [sumF3_congr hpt, sumF3_kronecker]
      · simp only [hzy, ↓reduceIte]
        have hpt : ∀ x : Fin N, f3Mul (v x) (T x y₀ z) = f3Zero := by
          intro x
          have hT0 : T x y₀ z = f3Zero := by
            by_cases h : T x y₀ z = f3Zero; exact h; exact absurd (hoff x y₀ z h).2 (fun h' => hzy h'.symm)
          rw [hT0, f3Mul_zero]
        rw [sumF3_congr hpt, sumF3_zero]
    have hlhs : sumF3 s (fun k => f3Mul (sumF3 N (fun x => f3Mul (v x) (T x y₀ (supp.get k)))) (u k)) =
                f3Mul (f3Mul (v y₀) (T y₀ y₀ y₀)) (u k₀) := by
      have hpt : ∀ k : Fin s,
          f3Mul (sumF3 N (fun x => f3Mul (v x) (T x y₀ (supp.get k)))) (u k) =
          if k = k₀ then f3Mul (f3Mul (v y₀) (T y₀ y₀ y₀)) (u k₀) else f3Zero := by
        intro k; rw [hM_diag (supp.get k)]
        by_cases hkk0 : k = k₀
        · rw [hkk0]; simp [y₀]
        · have hne : supp.get k ≠ y₀ := fun heq => hkk0 (list_nodup_get_inj (suppListF3_nodup v) heq)
          simp only [hkk0, hne, ↓reduceIte, f3Zero_mul]
      rw [sumF3_congr hpt, sumF3_kronecker]
    have hM_slice : ∀ z : Fin N,
        sumF3 N (fun x => f3Mul (v x) (T x y₀ z)) =
        f3Add (sumF3 r₂ (fun b => f3Mul (f₂ b y₀) (sumF3 N (fun x => f3Mul (v x) (g₂ b x z)))))
              (sumF3 r₃ (fun c => f3Mul (sumF3 N (fun x => f3Mul (v x) (g₃ c x y₀))) (f₃ c z))) := by
      intro z
      rw [sumF3_congr (fun x => by rw [hdecomp x y₀ z, f3Mul_add, f3Mul_add]), sumF3_add, sumF3_add]
      have ht1 : sumF3 N (fun x => f3Mul (v x) (sumF3 r₁ (fun a => f3Mul (f₁ a x) (g₁ a y₀ z)))) = f3Zero := by
        rw [sumF3_congr (fun x => by rw [← sumF3_mul_left]), sumF3_comm]
        have ha0 : ∀ a : Fin r₁, sumF3 N (fun x => f3Mul (v x) (f3Mul (f₁ a x) (g₁ a y₀ z))) = f3Zero := by
          intro a
          rw [sumF3_congr (fun x => by rw [← f3Mul_assoc, f3Mul_comm (v x)]), sumF3_mul_right, hv_ker a, f3Zero_mul]
        rw [sumF3_congr ha0, sumF3_zero]
      have ht2 : sumF3 N (fun x => f3Mul (v x) (sumF3 r₂ (fun b => f3Mul (f₂ b y₀) (g₂ b x z)))) =
                 sumF3 r₂ (fun b => f3Mul (f₂ b y₀) (sumF3 N (fun x => f3Mul (v x) (g₂ b x z)))) := by
        rw [sumF3_congr (fun x => by rw [← sumF3_mul_left]), sumF3_comm]
        apply sumF3_congr; intro b; rw [← sumF3_mul_left]
        apply sumF3_congr; intro x; rw [← f3Mul_assoc, f3Mul_comm (v x), f3Mul_assoc]
      have ht3 : sumF3 N (fun x => f3Mul (v x) (sumF3 r₃ (fun c => f3Mul (f₃ c z) (g₃ c x y₀)))) =
                 sumF3 r₃ (fun c => f3Mul (sumF3 N (fun x => f3Mul (v x) (g₃ c x y₀))) (f₃ c z)) := by
        rw [sumF3_congr (fun x => by rw [← sumF3_mul_left]), sumF3_comm]
        apply sumF3_congr; intro c; rw [← sumF3_mul_right]
        apply sumF3_congr; intro x; rw [f3Mul_comm (f₃ c z), ← f3Mul_assoc]
      rw [ht1, ht2, ht3, f3Zero_add]
    have hrhs : sumF3 s (fun k => f3Mul (sumF3 N (fun x => f3Mul (v x) (T x y₀ (supp.get k)))) (u k)) = f3Zero := by
      rw [sumF3_congr (fun k => by rw [hM_slice (supp.get k), f3Add_mul]), sumF3_add]
      have hs2 : sumF3 s (fun k => f3Mul (sumF3 r₂ (fun b => f3Mul (f₂ b y₀) (sumF3 N (fun x => f3Mul (v x) (g₂ b x (supp.get k)))))) (u k)) = f3Zero := by
        rw [sumF3_congr (fun k => by rw [← sumF3_mul_right]), sumF3_comm]
        have hb0 : ∀ b : Fin r₂,
            sumF3 s (fun k => f3Mul (f3Mul (f₂ b y₀) (sumF3 N (fun x => f3Mul (v x) (g₂ b x (supp.get k))))) (u k)) = f3Zero := by
          intro b
          rw [sumF3_congr (fun k => f3Mul_assoc ..), sumF3_mul_left]
          have hsol := hu_sol ⟨b.val, by omega⟩
          dsimp only [W] at hsol; simp only [b.isLt, ↓reduceDIte] at hsol
          rw [hsol, f3Mul_zero]
        rw [sumF3_congr hb0, sumF3_zero]
      have hs3 : sumF3 s (fun k => f3Mul (sumF3 r₃ (fun c => f3Mul (sumF3 N (fun x => f3Mul (v x) (g₃ c x y₀))) (f₃ c (supp.get k)))) (u k)) = f3Zero := by
        rw [sumF3_congr (fun k => by rw [← sumF3_mul_right]), sumF3_comm]
        have hc0 : ∀ c : Fin r₃,
            sumF3 s (fun k => f3Mul (f3Mul (sumF3 N (fun x => f3Mul (v x) (g₃ c x y₀))) (f₃ c (supp.get k))) (u k)) = f3Zero := by
          intro c
          rw [sumF3_congr (fun k => f3Mul_assoc ..), sumF3_mul_left]
          have hsol := hu_sol ⟨r₂ + c.val, by omega⟩
          dsimp only [W] at hsol
          have hnot : ¬(r₂ + c.val < r₂) := by omega
          simp only [hnot, ↓reduceDIte] at hsol
          have hceq : (⟨r₂ + c.val - r₂, by omega⟩ : Fin r₃) = c := Fin.ext (by simp)
          rw [hceq] at hsol; rw [hsol, f3Mul_zero]
        rw [sumF3_congr hc0, sumF3_zero]
      rw [hs2, hs3, f3Add_zero]
    have h0 : f3Mul (f3Mul (v y₀) (T y₀ y₀ y₀)) (u k₀) = f3Zero := by rw [← hlhs, hrhs]
    exact f3Mul_ne_zero (f3Mul_ne_zero hy0_nz (hdiag y₀)) hk₀_nz h0

/-! ### 4. `𝔽₃^n` Vector Spaces, Monomials, and Ellenberg–Gijswijt `|U| ≤ 3 * M₃(n, ⌊2n/3⌋)` -/

abbrev Vec3 (n : Nat) := Fin n → F3

def vecCons {α : Type} {n : Nat} (d : α) (v : Fin n → α) : Fin (n + 1) → α :=
  fun i => Fin.cases d v i

instance instDecidableEqFinFun {n : Nat} {α : Type} [DecidableEq α] : DecidableEq (Fin n → α) :=
  fun f g =>
    if h : ∀ i : Fin n, f i = g i then isTrue (funext h)
    else isFalse (fun heq => h (fun i => congrFun heq i))

def allVec3 : (n : Nat) → List (Vec3 n)
  | 0     => [Fin.elim0]
  | n + 1 => (List.finRange 3).flatMap (fun d => (allVec3 n).map (vecCons d))

theorem allVec3_mem : ∀ {n : Nat} (v : Vec3 n), v ∈ allVec3 n
  | 0, v => by
    have hv : v = Fin.elim0 := funext (fun i => Fin.elim0 i)
    subst hv; simp [allVec3]
  | n + 1, v => by
    simp only [allVec3, List.mem_flatMap, List.mem_map]
    refine ⟨v ⟨0, Nat.succ_pos n⟩, List.mem_finRange _, fun i => v i.succ, allVec3_mem _, ?_⟩
    funext i; cases i using Fin.cases with | zero => rfl | succ j => rfl

theorem allVec3_nodup : ∀ n : Nat, (allVec3 n).Nodup
  | 0 => List.pairwise_singleton _ Fin.elim0
  | n + 1 => by
    have hfm : ∀ (l : List F3), l.Nodup →
        (l.flatMap (fun d => (allVec3 n).map (vecCons d))).Nodup := by
      intro l; induction l with
      | nil => intro _; exact List.Pairwise.nil
      | cons d tl ihtl =>
        intro hnd
        rw [List.flatMap_cons, List.nodup_append]
        refine ⟨nodup_map_of_inj (fun u v h => funext (fun i => congrFun h i.succ)) (allVec3_nodup n),
          ihtl (List.nodup_cons.mp hnd).2, ?_⟩
        intro x hx y hy hxy; subst hxy
        rcases List.mem_map.mp hx with ⟨u, _, rfl⟩
        rcases List.mem_flatMap.mp hy with ⟨d', hd', hy'⟩
        rcases List.mem_map.mp hy' with ⟨v, _, hvu⟩
        have hdd : d' = d := congrFun hvu ⟨0, Nat.succ_pos n⟩
        exact (List.nodup_cons.mp hnd).1 (hdd ▸ hd')
    exact hfm (List.finRange 3) (List.nodup_finRange 3)

theorem allVec3_length : ∀ n : Nat, (allVec3 n).length = 3 ^ n
  | 0 => rfl
  | n + 1 => by
    have haux : ∀ (l : List F3), (l.flatMap (fun d => (allVec3 n).map (vecCons d))).length = l.length * 3 ^ n := by
      intro l; induction l with
      | nil => simp
      | cons a t ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_map, allVec3_length n, ih, List.length_cons, Nat.succ_mul]
        omega
    simp only [allVec3, haux, List.length_finRange, Nat.pow_succ, Nat.mul_comm]

def prodF3 : List F3 → F3
  | []     => f3One
  | a :: t => f3Mul a (prodF3 t)

def monomDeg3 {n : Nat} (e : Vec3 n) : Nat :=
  ((List.finRange n).map (fun t => (e t).val)).sum

def monomEval3 {n : Nat} (e a : Vec3 n) : F3 :=
  prodF3 ((List.finRange n).map (fun t => f3Pow (a t) (e t).val))

def monomsLe3 (n d : Nat) : List (Vec3 n) :=
  (allVec3 n).filter (fun e => decide (monomDeg3 e ≤ d))

def M3 (n d : Nat) : Nat := (monomsLe3 n d).length

theorem monomEval3_vecCons {n : Nat} (d : F3) (e : Vec3 n) (a : Vec3 (n + 1)) :
    monomEval3 (vecCons d e) a =
    f3Mul (f3Pow (a ⟨0, Nat.succ_pos n⟩) d.val) (monomEval3 e (fun i => a i.succ)) := by
  unfold monomEval3
  rw [List.finRange_succ, List.map_cons, prodF3, List.map_map]; rfl

/-- Exact 1-coordinate degree-`≤ 2` polynomial expansion of `1[x + y + z = 0]` in `𝔽₃`:
    `1 - (x + y + z)^2 = 1 + 2x^2 + 2y^2 + 2z^2 + xy + xz + yz`! -/
def coeffCoord3 (i j l : F3) : F3 :=
  match i.val, j.val, l.val with
  | 0, 0, 0 => f3One
  | 2, 0, 0 => f3Two
  | 0, 2, 0 => f3Two
  | 0, 0, 2 => f3Two
  | 1, 1, 0 => f3One
  | 1, 0, 1 => f3One
  | 0, 1, 1 => f3One
  | _, _, _ => f3Zero

theorem coeffCoord3_deg (i j l : F3) (h : 2 < i.val + j.val + l.val) :
    coeffCoord3 i j l = f3Zero := by
  revert i j l h; decide

theorem coeffCoord3_eval (x y z : F3) :
    (if f3Add x (f3Add y z) = f3Zero then f3One else f3Zero) =
    sumF3 3 (fun i => sumF3 3 (fun j => sumF3 3 (fun l =>
      f3Mul (coeffCoord3 i j l) (f3Mul (f3Pow x i.val) (f3Mul (f3Pow y j.val) (f3Pow z l.val)))))) := by
  revert x y z; decide

theorem foldr_f3Add_flatMap {α β : Type} (l : List α) (g : α → List β) (f : β → F3) :
    (l.flatMap g).foldr (fun x acc => f3Add (f x) acc) f3Zero =
    l.foldr (fun a acc => f3Add ((g a).foldr (fun x acc' => f3Add (f x) acc') f3Zero) acc) f3Zero := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.flatMap_cons, foldr_f3Add_append, List.foldr_cons, ih]

theorem foldr_f3Add_map {α β : Type} (l : List α) (g : α → β) (f : β → F3) :
    (l.map g).foldr (fun x acc => f3Add (f x) acc) f3Zero =
    l.foldr (fun a acc => f3Add (f (g a)) acc) f3Zero := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, List.foldr_cons, ih]

theorem foldr_f3Add_filter {α : Type} (l : List α) (pred : α → Bool) (f : α → F3) :
    (l.filter pred).foldr (fun x acc => f3Add (f x) acc) f3Zero =
    l.foldr (fun x acc => f3Add (if pred x then f x else f3Zero) acc) f3Zero := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.filter_cons, List.foldr_cons]
    cases hpa : pred a
    · simp only [Bool.false_eq_true, ↓reduceIte, f3Zero_add, ih]
    · simp only [↓reduceIte, List.foldr_cons, ih]

theorem foldr_f3Add_get {α : Type} (l : List α) (f : α → F3) :
    sumF3 l.length (fun i => f (l.get i)) = l.foldr (fun x acc => f3Add (f x) acc) f3Zero := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.length_cons, sumF3_succ, List.foldr_cons]; rw [← ih]; rfl

theorem foldr_f3Add_mul_dist {α β : Type} (l₁ : List α) (l₂ : List β) (F : α → F3) (G : β → F3) :
    f3Mul (l₁.foldr (fun a acc => f3Add (F a) acc) f3Zero)
          (l₂.foldr (fun b acc => f3Add (G b) acc) f3Zero) =
    l₁.foldr (fun a acc => f3Add (l₂.foldr (fun b acc' => f3Add (f3Mul (F a) (G b)) acc') f3Zero) acc) f3Zero := by
  induction l₁ with
  | nil => simp [f3Zero_mul]
  | cons a t ih => rw [List.foldr_cons, List.foldr_cons, f3Add_mul, ih, ← foldr_f3Add_mul_left]

theorem f3_vec_indicator_poly_expand :
    ∀ n : Nat,
      ∃ C : Vec3 n → Vec3 n → Vec3 n → F3,
        (∀ e₁ e₂ e₃ : Vec3 n, 2 * n < monomDeg3 e₁ + monomDeg3 e₂ + monomDeg3 e₃ → C e₁ e₂ e₃ = f3Zero) ∧
        ∀ a₁ a₂ a₃ : Vec3 n,
          (if (∀ t : Fin n, f3Add (a₁ t) (f3Add (a₂ t) (a₃ t)) = f3Zero) then f3One else f3Zero) =
          (allVec3 n).foldr (fun e₁ acc₁ =>
            f3Add ((allVec3 n).foldr (fun e₂ acc₂ =>
              f3Add ((allVec3 n).foldr (fun e₃ acc₃ =>
                f3Add (f3Mul (C e₁ e₂ e₃)
                             (f3Mul (monomEval3 e₁ a₁) (f3Mul (monomEval3 e₂ a₂) (monomEval3 e₃ a₃)))) acc₃) f3Zero) acc₂) f3Zero) acc₁) f3Zero := by
  intro n
  induction n with
  | zero =>
    refine ⟨fun _ _ _ => f3One, fun _ _ _ hgt => by simp [monomDeg3] at hgt, fun a₁ a₂ a₃ => ?_⟩
    have hall : ∀ t : Fin 0, f3Add (a₁ t) (f3Add (a₂ t) (a₃ t)) = f3Zero := fun t => Fin.elim0 t
    simp [hall, allVec3, monomEval3, prodF3, f3Mul_one, f3Add_zero]
  | succ n ih =>
    rcases ih with ⟨Cn, hCn_deg, hCn_eq⟩
    let C : Vec3 (n + 1) → Vec3 (n + 1) → Vec3 (n + 1) → F3 := fun e₁ e₂ e₃ =>
      f3Mul (coeffCoord3 (e₁ ⟨0, Nat.succ_pos n⟩) (e₂ ⟨0, Nat.succ_pos n⟩) (e₃ ⟨0, Nat.succ_pos n⟩))
            (Cn (fun t => e₁ t.succ) (fun t => e₂ t.succ) (fun t => e₃ t.succ))
    refine ⟨C, fun e₁ e₂ e₃ hgt => ?_, fun a₁ a₂ a₃ => ?_⟩
    · have hsp : ∀ e : Vec3 (n + 1), monomDeg3 e = (e ⟨0, Nat.succ_pos n⟩).val + monomDeg3 (fun t => e t.succ) := by
        intro e; unfold monomDeg3; rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map]; rfl
      rw [hsp e₁, hsp e₂, hsp e₃, Nat.mul_succ] at hgt
      dsimp only [C]
      by_cases hh : 2 < (e₁ ⟨0, Nat.succ_pos n⟩).val + (e₂ ⟨0, Nat.succ_pos n⟩).val + (e₃ ⟨0, Nat.succ_pos n⟩).val
      · rw [coeffCoord3_deg _ _ _ hh, f3Zero_mul]
      · rw [hCn_deg _ _ _ (by omega), f3Mul_zero]
    · have hprod :
          (if (∀ t : Fin (n + 1), f3Add (a₁ t) (f3Add (a₂ t) (a₃ t)) = f3Zero) then f3One else f3Zero) =
          f3Mul (if f3Add (a₁ ⟨0, Nat.succ_pos n⟩) (f3Add (a₂ ⟨0, Nat.succ_pos n⟩) (a₃ ⟨0, Nat.succ_pos n⟩)) = f3Zero then f3One else f3Zero)
                (if (∀ t : Fin n, f3Add (a₁ t.succ) (f3Add (a₂ t.succ) (a₃ t.succ)) = f3Zero) then f3One else f3Zero) := by
        by_cases h0 : f3Add (a₁ ⟨0, Nat.succ_pos n⟩) (f3Add (a₂ ⟨0, Nat.succ_pos n⟩) (a₃ ⟨0, Nat.succ_pos n⟩)) = f3Zero
        · by_cases ht : ∀ t : Fin n, f3Add (a₁ t.succ) (f3Add (a₂ t.succ) (a₃ t.succ)) = f3Zero
          · have hall : ∀ t : Fin (n + 1), f3Add (a₁ t) (f3Add (a₂ t) (a₃ t)) = f3Zero := fun t => by
              cases t using Fin.cases with | zero => exact h0 | succ j => exact ht j
            rw [ite_eq_left_iff.mpr (fun hn => absurd hall hn),
                ite_eq_left_iff.mpr (fun hn => absurd h0 hn),
                ite_eq_left_iff.mpr (fun hn => absurd ht hn), f3Mul_one]
          · have hnot : ¬(∀ t : Fin (n + 1), f3Add (a₁ t) (f3Add (a₂ t) (a₃ t)) = f3Zero) := fun h => ht (fun j => h j.succ)
            rw [ite_eq_right_iff.mpr (fun hy => absurd hy hnot),
                ite_eq_left_iff.mpr (fun hn => absurd h0 hn),
                ite_eq_right_iff.mpr (fun hy => absurd hy ht), f3Mul_zero]
        · have hnot : ¬(∀ t : Fin (n + 1), f3Add (a₁ t) (f3Add (a₂ t) (a₃ t)) = f3Zero) := fun h => h0 (h ⟨0, Nat.succ_pos n⟩)
          rw [ite_eq_right_iff.mpr (fun hy => absurd hy hnot),
              ite_eq_right_iff.mpr (fun hy => absurd hy h0), f3Zero_mul]
      rw [hprod, coeffCoord3_eval, hCn_eq (fun t => a₁ t.succ) (fun t => a₂ t.succ) (fun t => a₃ t.succ)]
      simp only [allVec3, foldr_f3Add_flatMap, foldr_f3Add_map]
      unfold sumF3
      rw [foldr_f3Add_mul_dist]
      apply foldr_f3Add_congr; intro i _; apply foldr_f3Add_congr; intro e₁ _
      rw [foldr_f3Add_mul_dist]
      apply foldr_f3Add_congr; intro j _; apply foldr_f3Add_congr; intro e₂ _
      rw [foldr_f3Add_mul_dist]
      apply foldr_f3Add_congr; intro l _; apply foldr_f3Add_congr; intro e₃ _
      dsimp only [C]
      have hts : ∀ (d : F3) (e : Vec3 n), (fun t : Fin n => vecCons d e t.succ) = e := fun _ _ => rfl
      have h0s : ∀ (d : F3) (e : Vec3 n), vecCons d e ⟨0, Nat.succ_pos n⟩ = d := fun _ _ => rfl
      rw [h0s, h0s, h0s, hts, hts, hts, monomEval3_vecCons, monomEval3_vecCons, monomEval3_vecCons]
      have swap4 : ∀ u v w r : F3, f3Mul (f3Mul u v) (f3Mul w r) = f3Mul (f3Mul u w) (f3Mul v r) := by
        intro u v w r; revert u v w r; decide
      rw [swap4]; congr 1; rw [swap4]; congr 1; exact swap4 ..

theorem indicator_slice_decomp_f3 (n d : Nat) (hdeg : 2 * n ≤ 3 * d + 2) :
    ∃ (f₁ : Fin (M3 n d) → Vec3 n → F3) (g₁ : Fin (M3 n d) → Vec3 n → Vec3 n → F3)
      (f₂ : Fin (M3 n d) → Vec3 n → F3) (g₂ : Fin (M3 n d) → Vec3 n → Vec3 n → F3)
      (f₃ : Fin (M3 n d) → Vec3 n → F3) (g₃ : Fin (M3 n d) → Vec3 n → Vec3 n → F3),
      ∀ a₁ a₂ a₃ : Vec3 n,
        (if (∀ t : Fin n, f3Add (a₁ t) (f3Add (a₂ t) (a₃ t)) = f3Zero) then f3One else f3Zero) =
        f3Add (sumF3 (M3 n d) (fun i => f3Mul (f₁ i a₁) (g₁ i a₂ a₃)))
              (f3Add (sumF3 (M3 n d) (fun j => f3Mul (f₂ j a₂) (g₂ j a₁ a₃)))
                     (sumF3 (M3 n d) (fun k => f3Mul (f₃ k a₃) (g₃ k a₁ a₂)))) := by
  rcases f3_vec_indicator_poly_expand n with ⟨C, hC_deg, hC_eq⟩
  let L := monomsLe3 n d
  let f₁ : Fin L.length → Vec3 n → F3 := fun i a₁ => monomEval3 (L.get i) a₁
  let g₁ : Fin L.length → Vec3 n → Vec3 n → F3 := fun i a₂ a₃ =>
    (allVec3 n).foldr (fun e₂ acc₂ =>
      f3Add ((allVec3 n).foldr (fun e₃ acc₃ =>
        f3Add (f3Mul (C (L.get i) e₂ e₃) (f3Mul (monomEval3 e₂ a₂) (monomEval3 e₃ a₃))) acc₃) f3Zero) acc₂) f3Zero
  let f₂ : Fin L.length → Vec3 n → F3 := fun j a₂ => monomEval3 (L.get j) a₂
  let g₂ : Fin L.length → Vec3 n → Vec3 n → F3 := fun j a₁ a₃ =>
    (allVec3 n).foldr (fun e₁ acc₁ =>
      f3Add (if decide (monomDeg3 e₁ ≤ d) then f3Zero
             else (allVec3 n).foldr (fun e₃ acc₃ =>
               f3Add (f3Mul (C e₁ (L.get j) e₃) (f3Mul (monomEval3 e₁ a₁) (monomEval3 e₃ a₃))) acc₃) f3Zero) acc₁) f3Zero
  let f₃ : Fin L.length → Vec3 n → F3 := fun k a₃ => monomEval3 (L.get k) a₃
  let g₃ : Fin L.length → Vec3 n → Vec3 n → F3 := fun k a₁ a₂ =>
    (allVec3 n).foldr (fun e₁ acc₁ =>
      f3Add (if decide (monomDeg3 e₁ ≤ d) then f3Zero
             else (allVec3 n).foldr (fun e₂ acc₂ =>
               f3Add (if decide (monomDeg3 e₂ ≤ d) then f3Zero
                      else f3Mul (C e₁ e₂ (L.get k)) (f3Mul (monomEval3 e₁ a₁) (monomEval3 e₂ a₂))) acc₂) f3Zero) acc₁) f3Zero
  refine ⟨f₁, g₁, f₂, g₂, f₃, g₃, fun a₁ a₂ a₃ => ?_⟩
  rw [hC_eq a₁ a₂ a₃]
  let term : Vec3 n → Vec3 n → Vec3 n → F3 := fun e₁ e₂ e₃ =>
    f3Mul (C e₁ e₂ e₃) (f3Mul (monomEval3 e₁ a₁) (f3Mul (monomEval3 e₂ a₂) (monomEval3 e₃ a₃)))
  have hS1 : sumF3 L.length (fun i => f3Mul (f₁ i a₁) (g₁ i a₂ a₃)) =
      (allVec3 n).foldr (fun e₁ acc₁ =>
        f3Add ((allVec3 n).foldr (fun e₂ acc₂ =>
          f3Add ((allVec3 n).foldr (fun e₃ acc₃ =>
            f3Add (if decide (monomDeg3 e₁ ≤ d) then term e₁ e₂ e₃ else f3Zero) acc₃) f3Zero) acc₂) f3Zero) acc₁) f3Zero := by
    have hget := foldr_f3Add_get L (fun e₁ => f3Mul (monomEval3 e₁ a₁)
      ((allVec3 n).foldr (fun e₂ acc₂ =>
        f3Add ((allVec3 n).foldr (fun e₃ acc₃ =>
          f3Add (f3Mul (C e₁ e₂ e₃) (f3Mul (monomEval3 e₂ a₂) (monomEval3 e₃ a₃))) acc₃) f3Zero) acc₂) f3Zero))
    rw [show sumF3 L.length (fun i => f3Mul (f₁ i a₁) (g₁ i a₂ a₃)) = _ from hget]
    dsimp only [L, monomsLe3]; rw [foldr_f3Add_filter]
    apply foldr_f3Add_congr; intro e₁ _
    by_cases h1 : monomDeg3 e₁ ≤ d
    · simp only [h1, decide_true, ↓reduceIte]
      rw [← foldr_f3Add_mul_left]; apply foldr_f3Add_congr; intro e₂ _
      rw [← foldr_f3Add_mul_left]; apply foldr_f3Add_congr; intro e₃ _
      dsimp only [term]; rw [← f3Mul_assoc, f3Mul_comm (monomEval3 e₁ a₁) (C e₁ e₂ e₃), f3Mul_assoc]
    · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [foldr_f3Add_congr (allVec3 n) _ (fun _ => f3Zero) (fun _ _ => foldr_f3Add_zero _), foldr_f3Add_zero]
  have hS2 : sumF3 L.length (fun j => f3Mul (f₂ j a₂) (g₂ j a₁ a₃)) =
      (allVec3 n).foldr (fun e₁ acc₁ =>
        f3Add ((allVec3 n).foldr (fun e₂ acc₂ =>
          f3Add ((allVec3 n).foldr (fun e₃ acc₃ =>
            f3Add (if !decide (monomDeg3 e₁ ≤ d) && decide (monomDeg3 e₂ ≤ d) then term e₁ e₂ e₃ else f3Zero) acc₃) f3Zero) acc₂) f3Zero) acc₁) f3Zero := by
    have hget := foldr_f3Add_get L (fun e₂ => f3Mul (monomEval3 e₂ a₂)
      ((allVec3 n).foldr (fun e₁ acc₁ =>
        f3Add (if decide (monomDeg3 e₁ ≤ d) then f3Zero
               else (allVec3 n).foldr (fun e₃ acc₃ =>
                 f3Add (f3Mul (C e₁ e₂ e₃) (f3Mul (monomEval3 e₁ a₁) (monomEval3 e₃ a₃))) acc₃) f3Zero) acc₁) f3Zero))
    rw [show sumF3 L.length (fun j => f3Mul (f₂ j a₂) (g₂ j a₁ a₃)) = _ from hget]
    dsimp only [L, monomsLe3]; rw [foldr_f3Add_filter]
    have hpush : (allVec3 n).foldr (fun e₂ acc₂ =>
        f3Add (if decide (monomDeg3 e₂ ≤ d) then f3Mul (monomEval3 e₂ a₂)
          ((allVec3 n).foldr (fun e₁ acc₁ =>
            f3Add (if decide (monomDeg3 e₁ ≤ d) then f3Zero
                   else (allVec3 n).foldr (fun e₃ acc₃ =>
                     f3Add (f3Mul (C e₁ e₂ e₃) (f3Mul (monomEval3 e₁ a₁) (monomEval3 e₃ a₃))) acc₃) f3Zero) acc₁) f3Zero)
        else f3Zero) acc₂) f3Zero =
      (allVec3 n).foldr (fun e₂ acc₂ =>
        f3Add ((allVec3 n).foldr (fun e₁ acc₁ =>
          f3Add ((allVec3 n).foldr (fun e₃ acc₃ =>
            f3Add (if !decide (monomDeg3 e₁ ≤ d) && decide (monomDeg3 e₂ ≤ d) then term e₁ e₂ e₃ else f3Zero) acc₃) f3Zero) acc₁) f3Zero) acc₂) f3Zero := by
      apply foldr_f3Add_congr; intro e₂ _
      by_cases h2 : monomDeg3 e₂ ≤ d
      · simp only [h2, decide_true, Bool.and_true, ↓reduceIte]
        rw [← foldr_f3Add_mul_left]; apply foldr_f3Add_congr; intro e₁ _
        by_cases h1 : monomDeg3 e₁ ≤ d
        · simp only [h1, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, f3Mul_zero]; rw [foldr_f3Add_zero]
        · simp only [h1, decide_false, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
          rw [← foldr_f3Add_mul_left]; apply foldr_f3Add_congr; intro e₃ _
          dsimp only [term]
          rw [← f3Mul_assoc, f3Mul_comm (monomEval3 e₂ a₂) (C e₁ e₂ e₃), f3Mul_assoc,
              ← f3Mul_assoc (monomEval3 e₂ a₂), f3Mul_comm (monomEval3 e₂ a₂) (monomEval3 e₁ a₁), f3Mul_assoc]
      · simp only [h2, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        rw [foldr_f3Add_congr (allVec3 n) _ (fun _ => f3Zero) (fun _ _ => foldr_f3Add_zero _), foldr_f3Add_zero]
    rw [hpush, foldr_f3Add_comm]
  have hS3 : sumF3 L.length (fun k => f3Mul (f₃ k a₃) (g₃ k a₁ a₂)) =
      (allVec3 n).foldr (fun e₁ acc₁ =>
        f3Add ((allVec3 n).foldr (fun e₂ acc₂ =>
          f3Add ((allVec3 n).foldr (fun e₃ acc₃ =>
            f3Add (if !decide (monomDeg3 e₁ ≤ d) && !decide (monomDeg3 e₂ ≤ d) && decide (monomDeg3 e₃ ≤ d) then term e₁ e₂ e₃ else f3Zero) acc₃) f3Zero) acc₂) f3Zero) acc₁) f3Zero := by
    have hget := foldr_f3Add_get L (fun e₃ => f3Mul (monomEval3 e₃ a₃)
      ((allVec3 n).foldr (fun e₁ acc₁ =>
        f3Add (if decide (monomDeg3 e₁ ≤ d) then f3Zero
               else (allVec3 n).foldr (fun e₂ acc₂ =>
                 f3Add (if decide (monomDeg3 e₂ ≤ d) then f3Zero
                        else f3Mul (C e₁ e₂ e₃) (f3Mul (monomEval3 e₁ a₁) (monomEval3 e₂ a₂))) acc₂) f3Zero) acc₁) f3Zero))
    rw [show sumF3 L.length (fun k => f3Mul (f₃ k a₃) (g₃ k a₁ a₂)) = _ from hget]
    dsimp only [L, monomsLe3]; rw [foldr_f3Add_filter]
    have hpush : (allVec3 n).foldr (fun e₃ acc₃ =>
        f3Add (if decide (monomDeg3 e₃ ≤ d) then f3Mul (monomEval3 e₃ a₃)
          ((allVec3 n).foldr (fun e₁ acc₁ =>
            f3Add (if decide (monomDeg3 e₁ ≤ d) then f3Zero
                   else (allVec3 n).foldr (fun e₂ acc₂ =>
                     f3Add (if decide (monomDeg3 e₂ ≤ d) then f3Zero
                            else f3Mul (C e₁ e₂ e₃) (f3Mul (monomEval3 e₁ a₁) (monomEval3 e₂ a₂))) acc₂) f3Zero) acc₁) f3Zero)
        else f3Zero) acc₃) f3Zero =
      (allVec3 n).foldr (fun e₃ acc₃ =>
        f3Add ((allVec3 n).foldr (fun e₁ acc₁ =>
          f3Add ((allVec3 n).foldr (fun e₂ acc₂ =>
            f3Add (if !decide (monomDeg3 e₁ ≤ d) && !decide (monomDeg3 e₂ ≤ d) && decide (monomDeg3 e₃ ≤ d) then term e₁ e₂ e₃ else f3Zero) acc₂) f3Zero) acc₁) f3Zero) acc₃) f3Zero := by
      apply foldr_f3Add_congr; intro e₃ _
      by_cases h3 : monomDeg3 e₃ ≤ d
      · simp only [h3, decide_true, Bool.and_true, ↓reduceIte]
        rw [← foldr_f3Add_mul_left]; apply foldr_f3Add_congr; intro e₁ _
        by_cases h1 : monomDeg3 e₁ ≤ d
        · simp only [h1, decide_true, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, f3Mul_zero]; rw [foldr_f3Add_zero]
        · simp only [h1, decide_false, Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
          rw [← foldr_f3Add_mul_left]; apply foldr_f3Add_congr; intro e₂ _
          by_cases h2 : monomDeg3 e₂ ≤ d
          · simp only [h2, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, f3Mul_zero]
          · simp only [h2, decide_false, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
            dsimp only [term]
            rw [← f3Mul_assoc, f3Mul_comm (monomEval3 e₃ a₃) (C e₁ e₂ e₃), f3Mul_assoc,
                ← f3Mul_assoc (monomEval3 e₃ a₃), f3Mul_comm (monomEval3 e₃ a₃) (monomEval3 e₁ a₁), f3Mul_assoc,
                f3Mul_comm (monomEval3 e₃ a₃) (monomEval3 e₂ a₂)]
      · simp only [h3, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        rw [foldr_f3Add_congr (allVec3 n) _ (fun _ => f3Zero) (fun _ _ => foldr_f3Add_zero _), foldr_f3Add_zero]
    rw [hpush, foldr_f3Add_comm]
    apply foldr_f3Add_congr; intro e₁ _; rw [foldr_f3Add_comm]
  change _ = f3Add (sumF3 L.length (fun i => f3Mul (f₁ i a₁) (g₁ i a₂ a₃)))
               (f3Add (sumF3 L.length (fun j => f3Mul (f₂ j a₂) (g₂ j a₁ a₃)))
                      (sumF3 L.length (fun k => f3Mul (f₃ k a₃) (g₃ k a₁ a₂))))
  rw [hS1, hS2, hS3, ← foldr_f3Add_add, ← foldr_f3Add_add]
  apply foldr_f3Add_congr; intro e₁ _
  rw [← foldr_f3Add_add, ← foldr_f3Add_add]
  apply foldr_f3Add_congr; intro e₂ _
  rw [← foldr_f3Add_add, ← foldr_f3Add_add]
  apply foldr_f3Add_congr; intro e₃ _
  by_cases h1 : monomDeg3 e₁ ≤ d
  · simp [h1, f3Add_zero]; rfl
  · by_cases h2 : monomDeg3 e₂ ≤ d
    · simp [h1, h2, f3Zero_add, f3Add_zero]; rfl
    · by_cases h3 : monomDeg3 e₃ ≤ d
      · simp [h1, h2, h3, f3Zero_add]; rfl
      · simp only [h1, h2, h3, decide_false, Bool.not_false, Bool.true_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte, f3Add_zero]
        rw [hC_deg e₁ e₂ e₃ (by omega), f3Zero_mul]

/-! ### 5. Ellenberg–Gijswijt Cap-Set Bound & Exact Pure-`Nat` Chernoff Certificate -/

def v3Zero (n : Nat) : Vec3 n := fun _ => f3Zero
def v3Add {n : Nat} (a b : Vec3 n) : Vec3 n := fun t => f3Add (a t) (b t)
def v3Scale {n : Nat} (c : F3) (a : Vec3 n) : Vec3 n := fun t => f3Mul c (a t)

def cardVec3 (n : Nat) (U : Vec3 n → Bool) : Nat :=
  ((allVec3 n).filter U).length

/-- `U ⊆ 𝔽₃^n` is 3-AP-free iff no `x ∈ U` and `d ≠ 0` satisfy `x, x + d, x + 2d ∈ U`. -/
def Is3APFree3 (n : Nat) (U : Vec3 n → Bool) : Prop :=
  ∀ x d : Vec3 n, d ≠ v3Zero n →
    ¬ (U x = true ∧ U (v3Add x d) = true ∧ U (v3Add x (v3Scale f3Two d)) = true)

/-- **ELLENBERG–GIJSWIJT (2017) CAP-SET THEOREM OVER `𝔽₃^n`** (zero Mathlib, zero `native_decide`):
    Every 3-AP-free subset `U ⊆ 𝔽₃^n` satisfies `|U| ≤ 3 * M₃(n, ⌊2n/3⌋)`! -/
theorem ellenberg_gijswijt_f3 (n : Nat) (U : Vec3 n → Bool) (hU : Is3APFree3 n U) :
    cardVec3 n U ≤ 3 * M3 n (2 * n / 3) := by
  let L := (allVec3 n).filter U
  have hnd : L.Nodup := nodup_filter U (allVec3_nodup n)
  let N := L.length
  let pts : Fin N → Vec3 n := fun i => L.get i
  have hpts_in : ∀ i : Fin N, U (pts i) = true := fun i =>
    (List.mem_filter.mp (List.get_mem L i)).2
  let d := 2 * n / 3
  have hdeg : 2 * n ≤ 3 * d + 2 := by dsimp only [d]; omega
  rcases indicator_slice_decomp_f3 n d hdeg with ⟨f₁, g₁, f₂, g₂, f₃, g₃, hdec⟩
  let T : Fin N → Fin N → Fin N → F3 := fun i j k =>
    if (∀ t : Fin n, f3Add (pts i t) (f3Add (pts j t) (pts k t)) = f3Zero) then f3One else f3Zero
  have hdiag : ∀ i : Fin N, T i i i ≠ f3Zero := by
    intro i; dsimp only [T]
    have hall : ∀ t : Fin n, f3Add (pts i t) (f3Add (pts i t) (pts i t)) = f3Zero := fun t => f3_self_triple _
    simp [hall]; decide
  have hoff : ∀ i j k : Fin N, T i j k ≠ f3Zero → i = j ∧ j = k := by
    intro i j k hnz
    dsimp only [T] at hnz
    by_cases hall : ∀ t : Fin n, f3Add (pts i t) (f3Add (pts j t) (pts k t)) = f3Zero
    · have hij : i = j := by
        by_cases h : i = j
        · exact h
        · exfalso
          let x := pts i
          let diff : Vec3 n := fun t => f3Sub (pts j t) (pts i t)
          have hdiff_ne : diff ≠ v3Zero n := by
            intro h0
            have hpts_eq : pts i = pts j := funext (fun t => by
              have ht := congrFun h0 t
              dsimp only [diff, v3Zero] at ht
              have : ∀ a b : F3, f3Sub b a = f3Zero → a = b := by decide
              exact this _ _ ht)
            exact h (list_nodup_get_inj hnd hpts_eq)
          have h1 : v3Add x diff = pts j := funext (fun t => by
            show f3Add (pts i t) (f3Sub (pts j t) (pts i t)) = pts j t
            have : ∀ a b : F3, f3Add a (f3Sub b a) = b := by decide
            exact this _ _)
          have h2 : v3Add x (v3Scale f3Two diff) = pts k := funext (fun t => by
            have ht := hall t
            show f3Add (pts i t) (f3Mul f3Two (f3Sub (pts j t) (pts i t))) = pts k t
            have : ∀ a b c : F3, f3Add a (f3Add b c) = f3Zero → f3Add a (f3Mul f3Two (f3Sub b a)) = c := by decide
            exact this _ _ _ ht)
          exact hU x diff hdiff_ne ⟨hpts_in i, h1 ▸ hpts_in j, h2 ▸ hpts_in k⟩
      subst hij
      have hjk : i = k := by
        apply list_nodup_get_inj hnd; funext t
        have ht := hall t
        have : ∀ a c : F3, f3Add a (f3Add a c) = f3Zero → a = c := by decide
        exact this _ _ ht
      exact ⟨rfl, hjk⟩
    · simp [hall] at hnz
  have hbound := diag_srank_ge_card_f3 N (M3 n d) (M3 n d) (M3 n d) T hdiag hoff
    (fun a i => f₁ a (pts i)) (fun a j k => g₁ a (pts j) (pts k))
    (fun b j => f₂ b (pts j)) (fun b i k => g₂ b (pts i) (pts k))
    (fun c k => f₃ c (pts k)) (fun c i j => g₃ c (pts i) (pts j))
    (fun i j k => hdec (pts i) (pts j) (pts k))
  change N ≤ 3 * M3 n d
  omega

/-- Pure-`Nat` multinomial Chernoff bound for `M₃(n, d)`:
    for all `0 ≤ u ≤ v`, `M₃(n, d) * u^d * v^(2n) ≤ v^d * (v^2 + u*v + u^2)^n`. -/
theorem M3_chernoff_general (n d u v : Nat) (huv : u ≤ v) :
    M3 n d * u ^ d * v ^ (2 * n) ≤ v ^ d * (v * v + u * v + u * u) ^ n := by
  let S3 := v * v + u * v + u * u
  let wt : {k : Nat} → Vec3 k → Nat := fun {k} e =>
    ((List.finRange k).map (fun t => u ^ (e t).val * v ^ (2 - (e t).val))).foldr (· * ·) 1
  have hdeg_le : ∀ {k : Nat} (e : Vec3 k), monomDeg3 e ≤ 2 * k := by
    intro k; induction k with
    | zero => intro _; simp [monomDeg3]
    | succ k ih =>
      intro e
      have hsp : monomDeg3 e = (e ⟨0, Nat.succ_pos k⟩).val + monomDeg3 (fun i => e i.succ) := by
        unfold monomDeg3; rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map]; rfl
      have h0 : (e ⟨0, Nat.succ_pos k⟩).val ≤ 2 := by have := (e ⟨0, Nat.succ_pos k⟩).isLt; omega
      have ht := ih (fun i => e i.succ)
      rw [hsp, Nat.mul_succ]; omega
  have hwt_eq : ∀ {k : Nat} (e : Vec3 k), wt e = u ^ monomDeg3 e * v ^ (2 * k - monomDeg3 e) := by
    intro k; induction k with
    | zero => intro e; simp [wt, monomDeg3]
    | succ k ih =>
      intro e
      have hsp_deg : monomDeg3 e = (e ⟨0, Nat.succ_pos k⟩).val + monomDeg3 (fun i => e i.succ) := by
        unfold monomDeg3; rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map]; rfl
      have hsp_wt : wt e = (u ^ (e ⟨0, Nat.succ_pos k⟩).val * v ^ (2 - (e ⟨0, Nat.succ_pos k⟩).val)) * wt (fun i => e i.succ) := by
        dsimp only [wt]; rw [List.finRange_succ, List.map_cons, List.foldr_cons, List.map_map]; rfl
      rw [hsp_wt, ih (fun i => e i.succ), hsp_deg]
      have h0 : (e ⟨0, Nat.succ_pos k⟩).val ≤ 2 := by have := (e ⟨0, Nat.succ_pos k⟩).isLt; omega
      have ht := hdeg_le (fun i => e i.succ)
      have hexp : (2 - (e ⟨0, Nat.succ_pos k⟩).val) + (2 * k - monomDeg3 (fun i => e i.succ)) =
                  2 * (k + 1) - ((e ⟨0, Nat.succ_pos k⟩).val + monomDeg3 (fun i => e i.succ)) := by
        rw [Nat.mul_succ]; omega
      calc (u ^ (e ⟨0, Nat.succ_pos k⟩).val * v ^ (2 - (e ⟨0, Nat.succ_pos k⟩).val)) *
           (u ^ monomDeg3 (fun i => e i.succ) * v ^ (2 * k - monomDeg3 (fun i => e i.succ)))
          = (u ^ (e ⟨0, Nat.succ_pos k⟩).val * u ^ monomDeg3 (fun i => e i.succ)) *
            (v ^ (2 - (e ⟨0, Nat.succ_pos k⟩).val) * v ^ (2 * k - monomDeg3 (fun i => e i.succ))) := by ac_rfl
        _ = u ^ ((e ⟨0, Nat.succ_pos k⟩).val + monomDeg3 (fun i => e i.succ)) *
            v ^ ((2 - (e ⟨0, Nat.succ_pos k⟩).val) + (2 * k - monomDeg3 (fun i => e i.succ))) := by
            rw [← Nat.pow_add, ← Nat.pow_add]
        _ = u ^ ((e ⟨0, Nat.succ_pos k⟩).val + monomDeg3 (fun i => e i.succ)) *
            v ^ (2 * (k + 1) - ((e ⟨0, Nat.succ_pos k⟩).val + monomDeg3 (fun i => e i.succ))) := by rw [hexp]
  have hsum_wt : ∀ k : Nat, ((allVec3 k).map wt).sum = S3 ^ k := by
    intro k; induction k with
    | zero => simp [allVec3, wt]
    | succ k ih =>
      have hmul_s : ∀ {α : Type} (c : Nat) (l : List α) (f : α → Nat),
          (l.map (fun x => c * f x)).sum = c * (l.map f).sum := by
        intro α c l f; induction l with | nil => simp | cons a t ih' => simp [List.map_cons, List.sum_cons, ih', Nat.mul_add]
      have hmap_fm : ∀ {α β : Type} (l : List α) (g : α → List β) (f : β → Nat),
          ((l.flatMap g).map f).sum = (l.map (fun a => ((g a).map f).sum)).sum := by
        intro α β l g f; induction l with | nil => simp | cons a t ih' => simp [List.flatMap_cons, List.map_append, List.sum_append, ih']
      simp only [allVec3]; rw [hmap_fm]
      have hstep : ∀ j : F3, (((allVec3 k).map (vecCons j)).map wt).sum = (u ^ j.val * v ^ (2 - j.val)) * S3 ^ k := by
        intro j; rw [List.map_map]
        have hpt : (allVec3 k).map (wt ∘ vecCons j) = (allVec3 k).map (fun e => (u ^ j.val * v ^ (2 - j.val)) * wt e) := by
          apply List.map_congr_left; intro e _
          show wt (vecCons j e) = _; dsimp only [wt]
          rw [List.finRange_succ, List.map_cons, List.foldr_cons, List.map_map]; rfl
        rw [hpt, hmul_s, ih]
      have hfin3 : List.finRange 3 = [f3Zero, f3One, f3Two] := by decide
      rw [hfin3]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hstep]
      have h0 : u ^ f3Zero.val * v ^ (2 - f3Zero.val) = v * v := by
        show u ^ 0 * v ^ 2 = v * v; rw [Nat.pow_zero, Nat.one_mul, Nat.pow_two]
      have h1 : u ^ f3One.val * v ^ (2 - f3One.val) = u * v := by
        show u ^ 1 * v ^ 1 = u * v; rw [Nat.pow_one, Nat.pow_one]
      have h2 : u ^ f3Two.val * v ^ (2 - f3Two.val) = u * u := by
        show u ^ 2 * v ^ 0 = u * u; rw [Nat.pow_zero, Nat.mul_one, Nat.pow_two]
      rw [h0, h1, h2, Nat.add_zero, ← Nat.add_mul, ← Nat.add_mul]
      have hS3 : v * v + (u * v + u * u) = S3 := by dsimp only [S3]; omega
      rw [hS3, Nat.pow_succ, Nat.mul_comm]
  have hpt_le : ∀ e : Vec3 n, monomDeg3 e ≤ d → u ^ d * v ^ (2 * n) ≤ v ^ d * wt e := by
    intro e hed
    rw [hwt_eq e]
    have hmax := hdeg_le e
    have hdu : d = monomDeg3 e + (d - monomDeg3 e) := by omega
    have hvp : 2 * n = monomDeg3 e + (2 * n - monomDeg3 e) := by omega
    have h1 : u ^ (d - monomDeg3 e) ≤ v ^ (d - monomDeg3 e) := Nat.pow_le_pow_left huv _
    calc u ^ d * v ^ (2 * n)
        = (u ^ monomDeg3 e * u ^ (d - monomDeg3 e)) * (v ^ monomDeg3 e * v ^ (2 * n - monomDeg3 e)) := by
          rw [← Nat.pow_add, ← Nat.pow_add, ← hdu, ← hvp]
      _ = u ^ (d - monomDeg3 e) * (u ^ monomDeg3 e * v ^ monomDeg3 e * v ^ (2 * n - monomDeg3 e)) := by ac_rfl
      _ ≤ v ^ (d - monomDeg3 e) * (u ^ monomDeg3 e * v ^ monomDeg3 e * v ^ (2 * n - monomDeg3 e)) :=
          Nat.mul_le_mul_right _ h1
      _ = (v ^ monomDeg3 e * v ^ (d - monomDeg3 e)) * (u ^ monomDeg3 e * v ^ (2 * n - monomDeg3 e)) := by ac_rfl
      _ = v ^ d * (u ^ monomDeg3 e * v ^ (2 * n - monomDeg3 e)) := by rw [← Nat.pow_add, ← hdu]
  have hsum_flt : ∀ {α : Type} (l : List α) (pred : α → Bool) (f : α → Nat) (C : Nat),
      (∀ x, x ∈ l → pred x = true → C ≤ f x) → (l.filter pred).length * C ≤ (l.map f).sum := by
    intro α l pred f C hC; induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.filter_cons, List.map_cons, List.sum_cons]
      have iht := ih (fun x hx => hC x (List.mem_cons_of_mem _ hx))
      cases hpa : pred a
      · simp only [Bool.false_eq_true, ↓reduceIte]; omega
      · simp only [↓reduceIte, List.length_cons, Nat.succ_mul]
        have ha := hC a (List.mem_cons_self ..) hpa; omega
  have hmul_s : ∀ {α : Type} (c : Nat) (l : List α) (f : α → Nat),
      (l.map (fun x => c * f x)).sum = c * (l.map f).sum := by
    intro α c l f; induction l with | nil => simp | cons a t ih => simp [List.map_cons, List.sum_cons, ih, Nat.mul_add]
  have h1 := hsum_flt (allVec3 n) (fun e => decide (monomDeg3 e ≤ d))
    (fun e => v ^ d * wt e) (u ^ d * v ^ (2 * n)) (fun e _ hp => hpt_le e (of_decide_eq_true hp))
  rw [hmul_s, hsum_wt n] at h1
  unfold M3 monomsLe3; rwa [Nat.mul_assoc]

/-- **EXACT PURE-`Nat` RATIONAL BASE FOR ELLENBERG–GIJSWIJT (`1722 / 625 = 2.7552`):**
    For EVERY `m : Nat`, `M₃(m, ⌊2m/3⌋) * 625^m ≤ 1722^m`! -/
theorem M3_le_1722_div_625 (m : Nat) :
    M3 m (2 * m / 3) * 625 ^ m ≤ 1722 ^ m := by
  let d := 2 * m / 3
  have h3d : 3 * d ≤ 2 * m := by dsimp only [d]; omega
  have hch := M3_chernoff_general m d 593 1000 (by decide)
  -- Raise hch to the 3rd power:
  --   M3^3 * 593^(3d) * 1000^(6m) ≤ 1000^(3d) * S3^(3m)
  -- Multiply by 593^(2m - 3d) and use 593^(2m - 3d) ≤ 1000^(2m - 3d) to replace 3d by 2m!
  let S3 := 1000 * 1000 + 593 * 1000 + 593 * 593
  have hch3 : (M3 m d * 593 ^ d * 1000 ^ (2 * m)) ^ 3 ≤ (1000 ^ d * S3 ^ m) ^ 3 :=
    Nat.pow_le_pow_left hch 3
  have hbase : S3 ^ 3 * 625 ^ 3 ≤ 1722 ^ 3 * (593 ^ 2 * 1000 ^ 4) := by decide
  have hbase_m : (S3 ^ 3 * 625 ^ 3) ^ m ≤ (1722 ^ 3 * (593 ^ 2 * 1000 ^ 4)) ^ m :=
    Nat.pow_le_pow_left hbase m
  have hpow3 : (M3 m d * 625 ^ m) ^ 3 * (593 ^ (2 * m) * 1000 ^ (4 * m)) ≤
               (1722 ^ m) ^ 3 * (593 ^ (2 * m) * 1000 ^ (4 * m)) := by
    have hL : (M3 m d * 593 ^ d * 1000 ^ (2 * m)) ^ 3 =
              M3 m d ^ 3 * 593 ^ (3 * d) * 1000 ^ (6 * m) := by
      rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]
      have e1 : d * 3 = 3 * d := by omega
      have e2 : 2 * m * 3 = 6 * m := by omega
      rw [e1, e2]
    have hR : (1000 ^ d * S3 ^ m) ^ 3 = 1000 ^ (3 * d) * S3 ^ (3 * m) := by
      rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]
      have e1 : d * 3 = 3 * d := by omega
      have e2 : m * 3 = 3 * m := by omega
      rw [e1, e2]
    rw [hL, hR] at hch3
    have hstep1 : M3 m d ^ 3 * 593 ^ (2 * m) * 1000 ^ (6 * m) ≤ 1000 ^ (2 * m) * S3 ^ (3 * m) := by
      have hgap : 593 ^ (2 * m - 3 * d) ≤ 1000 ^ (2 * m - 3 * d) := Nat.pow_le_pow_left (by decide) _
      have heq_e : 3 * d + (2 * m - 3 * d) = 2 * m := by omega
      calc M3 m d ^ 3 * 593 ^ (2 * m) * 1000 ^ (6 * m)
          = (M3 m d ^ 3 * 593 ^ (3 * d) * 1000 ^ (6 * m)) * 593 ^ (2 * m - 3 * d) := by
              have : 593 ^ (2 * m) = 593 ^ (3 * d) * 593 ^ (2 * m - 3 * d) := by rw [← Nat.pow_add, heq_e]
              rw [this]; ac_rfl
        _ ≤ (1000 ^ (3 * d) * S3 ^ (3 * m)) * 593 ^ (2 * m - 3 * d) := Nat.mul_le_mul_right _ hch3
        _ ≤ (1000 ^ (3 * d) * S3 ^ (3 * m)) * 1000 ^ (2 * m - 3 * d) := Nat.mul_le_mul_left _ hgap
        _ = (1000 ^ (3 * d) * 1000 ^ (2 * m - 3 * d)) * S3 ^ (3 * m) := by ac_rfl
        _ = 1000 ^ (2 * m) * S3 ^ (3 * m) := by rw [← Nat.pow_add, heq_e]
    -- Cancel `1000 ^ (2 * m)` from `hstep1`!
    have hstep2 : M3 m d ^ 3 * 593 ^ (2 * m) * 1000 ^ (4 * m) ≤ S3 ^ (3 * m) := by
      have h1000 : 1000 ^ (6 * m) = 1000 ^ (2 * m) * 1000 ^ (4 * m) := by
        rw [← Nat.pow_add]; congr 1; omega
      have hmul : 1000 ^ (2 * m) * (M3 m d ^ 3 * 593 ^ (2 * m) * 1000 ^ (4 * m)) ≤
                  1000 ^ (2 * m) * S3 ^ (3 * m) := by
        calc 1000 ^ (2 * m) * (M3 m d ^ 3 * 593 ^ (2 * m) * 1000 ^ (4 * m))
            = M3 m d ^ 3 * 593 ^ (2 * m) * (1000 ^ (2 * m) * 1000 ^ (4 * m)) := by ac_rfl
          _ = M3 m d ^ 3 * 593 ^ (2 * m) * 1000 ^ (6 * m) := by rw [← h1000]
          _ ≤ 1000 ^ (2 * m) * S3 ^ (3 * m) := hstep1
      exact Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos (by decide))
    -- Multiply by `(625 ^ m)^3 = (625^3)^m` and combine with `hbase_m`!
    have h625 : (625 ^ m) ^ 3 = (625 ^ 3) ^ m := by rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm]
    have h1722 : (1722 ^ m) ^ 3 = (1722 ^ 3) ^ m := by rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm]
    have hS3m : S3 ^ (3 * m) = (S3 ^ 3) ^ m := by rw [← Nat.pow_mul]
    have h593m : (593 ^ 2 * 1000 ^ 4) ^ m = 593 ^ (2 * m) * 1000 ^ (4 * m) := by
      rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]
    calc (M3 m d * 625 ^ m) ^ 3 * (593 ^ (2 * m) * 1000 ^ (4 * m))
        = (M3 m d ^ 3 * 593 ^ (2 * m) * 1000 ^ (4 * m)) * (625 ^ 3) ^ m := by
            rw [Nat.mul_pow, h625]; ac_rfl
      _ ≤ S3 ^ (3 * m) * (625 ^ 3) ^ m := Nat.mul_le_mul_right _ hstep2
      _ = (S3 ^ 3 * 625 ^ 3) ^ m := by rw [hS3m, Nat.mul_pow]
      _ ≤ (1722 ^ 3 * (593 ^ 2 * 1000 ^ 4)) ^ m := hbase_m
      _ = (1722 ^ m) ^ 3 * (593 ^ (2 * m) * 1000 ^ (4 * m)) := by rw [Nat.mul_pow, h1722, h593m]
  have hpos : 0 < 593 ^ (2 * m) * 1000 ^ (4 * m) :=
    Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have h3 := Nat.le_of_mul_le_mul_right hpow3 hpos
  exact (pow_le_pow_iff (by decide : 1 ≤ 3)).mp h3

end CrownSweep.Fp3SliceRank
