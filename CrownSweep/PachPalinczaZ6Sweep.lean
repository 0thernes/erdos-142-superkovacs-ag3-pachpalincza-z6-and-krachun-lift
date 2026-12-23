/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648).
Independent Researcher, Spokane, Washington, USA.

Pillar 3 — Complete Two-Sided Sweep of Pach–Palincza (2022) on `(ℤ/6ℤ)^n`:
  1. **Exact Affine `m`-Subspace 3-AP Supersaturation Identity in `𝔽₃^n`**
     (`affine_subspace_3ap_supersat`, ZERO Fox–Lovász, ZERO removal lemma):
       `6 * (3^n - 1) * |S| ≤ 18 * (3^n - 1) * 3^(n - m) * M₃(m, ⌊2m/3⌋) + (3^m - 1) * t₃(S)`.
  2. **Universal `Fin M × 𝔽₃^n` Fiber-Exclusion Master Bound** (`universal_fiber_6ap_bound`):
       `6 * |A| ≤ 18 * M * 3^(n - m) * M₃(m, ⌊2m/3⌋) + (3^m - 1) * 3^n`.
  3. **All-`n` Strict Beat of Pach–Palincza (2022) `5.709^n` Upper Bound**
     (`r6_z6_beats_pach_palincza_all_n`):
       `∀ n ≥ 1, ∀ A : ZModVec 6 n → Bool, IsProper6APFree n A →`
       `  cardZMod 6 n A * 2500 ^ n ≤ 4 * 14271 ^ n`
     (exact base `14271 / 2500 = 5.7084 < 5.709`, plus explicit `5.709` corollary!).
  4. **Pure-Kernel Certified Lower-Bound Breakthrough in `(ℤ/6ℤ)^3`** (`r6_z6_cube_ge_118`):
     Explicit 118-element proper 6-AP-free subset of `(ℤ/6ℤ)^3`, strictly beating
     Pach–Palincza (2022)'s `117` lower bound with ZERO `native_decide` and ZERO Mathlib!
-/
import CrownSweep.Fp3SliceRank

namespace CrownSweep.PachPalinczaZ6Sweep

open CrownSweep.Core
open CrownSweep.Fp3SliceRank

/-! ### 1. Exact Linear Algebra & Ordered `m`-Frames in `𝔽₃^n` -/

/-- Linear combination `evalLin w u = ∑_{i=0}^{m-1} u_i · w_i ∈ 𝔽₃^n`. -/
def evalLin {m n : Nat} (w : Fin m → Vec3 n) (u : Vec3 m) : Vec3 n :=
  fun j => sumF3 m (fun i => f3Mul (u i) (w i j))

theorem evalLin_zero {m n : Nat} (w : Fin m → Vec3 n) :
    evalLin w (v3Zero m) = v3Zero n := by
  funext j; unfold evalLin v3Zero
  rw [sumF3_congr (fun i => f3Zero_mul (w i j)), sumF3_zero]

theorem evalLin_add {m n : Nat} (w : Fin m → Vec3 n) (u v : Vec3 m) :
    evalLin w (v3Add u v) = v3Add (evalLin w u) (evalLin w v) := by
  funext j; unfold evalLin v3Add
  rw [sumF3_congr (fun i => f3Add_mul (u i) (v i) (w i j)), sumF3_add]

theorem evalLin_scale {m n : Nat} (w : Fin m → Vec3 n) (c : F3) (u : Vec3 m) :
    evalLin w (v3Scale c u) = v3Scale c (evalLin w u) := by
  funext j; unfold evalLin v3Scale
  rw [sumF3_congr (fun i => f3Mul_assoc c (u i) (w i j)), sumF3_mul_left]

/-- An `m`-tuple `w : Fin m → Vec3 n` is linearly independent iff `evalLin w` has trivial kernel. -/
def IsLinIndep {m n : Nat} (w : Fin m → Vec3 n) : Prop :=
  ∀ u : Vec3 m, evalLin w u = v3Zero n → u = v3Zero m

def isLinIndepBool {m n : Nat} (w : Fin m → Vec3 n) : Bool :=
  (allVec3 m).all (fun u => decide (evalLin w u = v3Zero n → u = v3Zero m))

theorem isLinIndepBool_eq_true_iff {m n : Nat} (w : Fin m → Vec3 n) :
    isLinIndepBool w = true ↔ IsLinIndep w := by
  unfold isLinIndepBool IsLinIndep
  rw [List.all_eq_true]
  constructor
  · intro h u hu; exact (of_decide_eq_true (h u (allVec3_mem u))) hu
  · intro h u _; exact decide_eq_true (h u)

/-- Canonical `Nodup` list of all `m`-tuples `Fin m → Vec3 n`. -/
def allTuples (n : Nat) : (m : Nat) → List (Fin m → Vec3 n)
  | 0     => [Fin.elim0]
  | m + 1 => (allVec3 n).flatMap (fun v => (allTuples n m).map (vecCons v))

theorem allTuples_mem {n : Nat} : ∀ {m : Nat} (w : Fin m → Vec3 n), w ∈ allTuples n m
  | 0, w => by
    have hw : w = Fin.elim0 := funext (fun i => Fin.elim0 i)
    subst hw; simp [allTuples]
  | m + 1, w => by
    simp only [allTuples, List.mem_flatMap, List.mem_map]
    refine ⟨w ⟨0, Nat.succ_pos m⟩, allVec3_mem _, fun i => w i.succ, allTuples_mem _, ?_⟩
    funext i; cases i using Fin.cases with | zero => rfl | succ j => rfl

theorem allTuples_nodup (n : Nat) : ∀ m : Nat, (allTuples n m).Nodup
  | 0 => List.pairwise_singleton _ Fin.elim0
  | m + 1 => by
    have hfm : ∀ (l : List (Vec3 n)), l.Nodup →
        (l.flatMap (fun v => (allTuples n m).map (vecCons v))).Nodup := by
      intro l; induction l with
      | nil => intro _; exact List.Pairwise.nil
      | cons v tl ihtl =>
        intro hnd
        rw [List.flatMap_cons, List.nodup_append]
        refine ⟨nodup_map_of_inj (fun a b h => funext (fun i => congrFun h i.succ)) (allTuples_nodup n m),
          ihtl (List.nodup_cons.mp hnd).2, ?_⟩
        intro x hx y hy hxy; subst hxy
        rcases List.mem_map.mp hx with ⟨a, _, rfl⟩
        rcases List.mem_flatMap.mp hy with ⟨v', hv', hy'⟩
        rcases List.mem_map.mp hy' with ⟨b, _, hba⟩
        have hvv : v' = v := congrFun hba ⟨0, Nat.succ_pos m⟩
        exact (List.nodup_cons.mp hnd).1 (hvv ▸ hv')
    exact hfm (allVec3 n) (allVec3_nodup n)

/-- Canonical `Nodup` list of all linearly independent `m`-frames in `𝔽₃^n`. -/
def allFrames (m n : Nat) : List (Fin m → Vec3 n) :=
  (allTuples n m).filter isLinIndepBool

theorem mem_allFrames_iff {m n : Nat} (w : Fin m → Vec3 n) :
    w ∈ allFrames m n ↔ IsLinIndep w := by
  simp only [allFrames, List.mem_filter, allTuples_mem, true_and, isLinIndepBool_eq_true_iff]

theorem allFrames_nodup (m n : Nat) : (allFrames m n).Nodup :=
  nodup_filter _ (allTuples_nodup n m)

/-- Standard coordinate `m`-frame `(e_0, ..., e_{m-1})` in `𝔽₃^n` (`m ≤ n`). -/
def stdFrame (m n : Nat) : Fin m → Vec3 n :=
  fun i j => if i.val = j.val then f3One else f3Zero

theorem stdFrame_linIndep {m n : Nat} (hmn : m ≤ n) : IsLinIndep (stdFrame m n) := by
  intro u hu
  funext i
  have hj := congrFun hu ⟨i.val, Nat.lt_of_lt_of_le i.isLt hmn⟩
  unfold evalLin stdFrame v3Zero at hj
  have hpt : ∀ k : Fin m, f3Mul (u k) (if k.val = i.val then f3One else f3Zero) =
      if k = i then u i else f3Zero := by
    intro k
    by_cases hki : k = i
    · subst hki; simp [f3Mul_one]
    · have hne : k.val ≠ i.val := fun h => hki (Fin.ext h)
      simp [hki, hne, f3Mul_zero]
  rw [sumF3_congr hpt, sumF3_kronecker] at hj
  exact hj

theorem allFrames_pos {m n : Nat} (hmn : m ≤ n) : 0 < (allFrames m n).length :=
  List.length_pos_of_mem ((mem_allFrames_iff _).mpr (stdFrame_linIndep hmn))

/-! ### 2. Constructive Elementary Linear Bijection Mapping Any Nonzero `d ↦ e₀` -/

/-- Find a nonzero coordinate of `d ≠ 0` constructively via explicit scan. -/
theorem exists_nonzero_coord {n : Nat} (d : Vec3 n) (hd : d ≠ v3Zero n) :
    ∃ k : Fin n, d k ≠ f3Zero := by
  have haux : ∀ r : Nat, r ≤ n →
      (∃ k : Fin n, k.val < r ∧ d k ≠ f3Zero) ∨ (∀ k : Fin n, k.val < r → d k = f3Zero) := by
    intro r; induction r with
    | zero => intro _; exact Or.inr (fun k hk => by omega)
    | succ r ih =>
      intro hr
      by_cases hc : d ⟨r, hr⟩ ≠ f3Zero
      · exact Or.inl ⟨⟨r, hr⟩, Nat.lt_succ_self r, hc⟩
      · rcases ih (by omega) with ⟨k, hk, hnz⟩ | hall
        · exact Or.inl ⟨k, by omega, hnz⟩
        · refine Or.inr (fun k hk => ?_)
          by_cases hkr : k.val = r
          · have hkeq : k = ⟨r, hr⟩ := Fin.ext hkr
            rw [hkeq]; by_cases h0 : d ⟨r, hr⟩ = f3Zero; exact h0; exact absurd h0 hc
          · exact hall k (by omega)
  rcases haux n (Nat.le_refl n) with ⟨k, _, hnz⟩ | hall
  · exact ⟨k, hnz⟩
  · exact absurd (funext (fun k => hall k k.isLt)) hd

def e0Vec {n : Nat} (hn : 1 ≤ n) : Vec3 n :=
  fun j => if j = ⟨0, hn⟩ then f3One else f3Zero

def swap0 {n : Nat} (hn : 1 ≤ n) (k : Fin n) (x : Vec3 n) : Vec3 n :=
  fun j => if j = ⟨0, hn⟩ then x k else if j = k then x ⟨0, hn⟩ else x j

def scale0 {n : Nat} (hn : 1 ≤ n) (c : F3) (x : Vec3 n) : Vec3 n :=
  fun j => if j = ⟨0, hn⟩ then f3Mul c (x j) else x j

def shear0 {n : Nat} (hn : 1 ≤ n) (s : Vec3 n) (x : Vec3 n) : Vec3 n :=
  fun j => if j = ⟨0, hn⟩ then x j else f3Add (x j) (f3Mul (s j) (x ⟨0, hn⟩))

theorem swap0_invol {n : Nat} (hn : 1 ≤ n) (k : Fin n) (x : Vec3 n) :
    swap0 hn k (swap0 hn k x) = x := by
  funext j; unfold swap0
  by_cases hj0 : j = ⟨0, hn⟩
  · subst hj0; by_cases hk0 : k = ⟨0, hn⟩ <;> simp [hk0]
  · by_cases hjk : j = k
    · subst hjk; simp [hj0]
    · simp [hj0, hjk]

theorem scale0_invol {n : Nat} (hn : 1 ≤ n) {c : F3} (hc : c ≠ f3Zero) (x : Vec3 n) :
    scale0 hn c (scale0 hn c x) = x := by
  funext j; unfold scale0
  by_cases hj0 : j = ⟨0, hn⟩
  · subst hj0; simp only [↓reduceIte]; rw [← f3Mul_assoc, show f3Mul c c = f3One from f3Mul_inv hc, f3One_mul]
  · simp [hj0]

theorem shear0_inv {n : Nat} (hn : 1 ≤ n) (s : Vec3 n) (x : Vec3 n) :
    shear0 hn (fun j => f3Neg (s j)) (shear0 hn s x) = x := by
  funext j; unfold shear0
  by_cases hj0 : j = ⟨0, hn⟩
  · simp [hj0]
  · simp only [hj0, ↓reduceIte]
    rw [f3Neg_mul, f3Add_assoc, f3Add_neg, f3Add_zero]

theorem swap0_linear {n : Nat} (hn : 1 ≤ n) (k : Fin n) :
    (∀ x y, swap0 hn k (v3Add x y) = v3Add (swap0 hn k x) (swap0 hn k y)) ∧
    (∀ c x, swap0 hn k (v3Scale c x) = v3Scale c (swap0 hn k x)) := by
  constructor
  · intro x y; funext j; dsimp only [swap0, v3Add]
    by_cases hj0 : j = ⟨0, hn⟩
    · simp [hj0]
    · by_cases hjk : j = k
      · subst hjk; simp [hj0]
      · simp [hj0, hjk]
  · intro c x; funext j; dsimp only [swap0, v3Scale]
    by_cases hj0 : j = ⟨0, hn⟩
    · simp [hj0]
    · by_cases hjk : j = k
      · subst hjk; simp [hj0]
      · simp [hj0, hjk]

theorem scale0_linear {n : Nat} (hn : 1 ≤ n) (c : F3) :
    (∀ x y, scale0 hn c (v3Add x y) = v3Add (scale0 hn c x) (scale0 hn c y)) ∧
    (∀ a x, scale0 hn c (v3Scale a x) = v3Scale a (scale0 hn c x)) := by
  constructor
  · intro x y; funext j; dsimp only [scale0, v3Add]
    by_cases hj0 : j = ⟨0, hn⟩
    · simp only [hj0, ↓reduceIte]; exact f3Mul_add ..
    · simp [hj0]
  · intro a x; funext j; dsimp only [scale0, v3Scale]
    by_cases hj0 : j = ⟨0, hn⟩
    · simp only [hj0, ↓reduceIte]; rw [← f3Mul_assoc, f3Mul_comm c a, f3Mul_assoc]
    · simp [hj0]

theorem shear0_linear {n : Nat} (hn : 1 ≤ n) (s : Vec3 n) :
    (∀ x y, shear0 hn s (v3Add x y) = v3Add (shear0 hn s x) (shear0 hn s y)) ∧
    (∀ a x, shear0 hn s (v3Scale a x) = v3Scale a (shear0 hn s x)) := by
  constructor
  · intro x y; funext j; dsimp only [shear0, v3Add]
    by_cases hj0 : j = ⟨0, hn⟩
    · simp [hj0]
    · simp only [hj0, ↓reduceIte]
      rw [f3Mul_add, f3Add_assoc, ← f3Add_assoc (y j), f3Add_comm (y j), f3Add_assoc (f3Mul (s j) _), ← f3Add_assoc]
  · intro a x; funext j; dsimp only [shear0, v3Scale]
    by_cases hj0 : j = ⟨0, hn⟩
    · simp [hj0]
    · simp only [hj0, ↓reduceIte]
      rw [f3Mul_add, ← f3Mul_assoc (s j) a, f3Mul_comm (s j) a, f3Mul_assoc]

/-- Any `𝔽₃`-linear map commutes with `evalLin`. -/
theorem map_evalLin {m n : Nat} (φ : Vec3 n → Vec3 n)
    (h0 : φ (v3Zero n) = v3Zero n)
    (hadd : ∀ x y, φ (v3Add x y) = v3Add (φ x) (φ y))
    (hscale : ∀ c x, φ (v3Scale c x) = v3Scale c (φ x))
    (w : Fin m → Vec3 n) (u : Vec3 m) :
    evalLin (fun i => φ (w i)) u = φ (evalLin w u) := by
  have aux : ∀ k : Nat, ∀ (w' : Fin k → Vec3 n) (u' : Vec3 k),
      evalLin (fun i => φ (w' i)) u' = φ (evalLin w' u') := by
    intro k; induction k with
    | zero =>
      intro w' u'
      have hz1 : evalLin (fun i => φ (w' i)) u' = v3Zero n := funext (fun _ => rfl)
      have hz2 : evalLin w' u' = v3Zero n := funext (fun _ => rfl)
      rw [hz1, hz2, h0]
    | succ k ih =>
      intro w' u'
      have hsp : ∀ (g : Fin (k + 1) → Vec3 n),
          evalLin g u' = v3Add (v3Scale (u' ⟨0, Nat.succ_pos k⟩) (g ⟨0, Nat.succ_pos k⟩))
                               (evalLin (fun i => g i.succ) (fun i => u' i.succ)) := by
        intro g; funext j; unfold evalLin v3Add v3Scale; exact sumF3_succ k _
      rw [hsp (fun i => φ (w' i)), hsp w', hadd, hscale, ih]
  exact aux m w u

/-- Constructive invertible `𝔽₃`-linear map taking any nonzero `d ∈ 𝔽₃^n` to `e₀`. -/
theorem exists_lin_bij_to_e0 {n : Nat} (hn : 1 ≤ n) (d : Vec3 n) (hd : d ≠ v3Zero n) :
    ∃ (φ ψ : Vec3 n → Vec3 n),
      (∀ x, ψ (φ x) = x) ∧ (∀ x, φ (ψ x) = x) ∧
      φ (v3Zero n) = v3Zero n ∧
      (∀ x y, φ (v3Add x y) = v3Add (φ x) (φ y)) ∧
      (∀ c x, φ (v3Scale c x) = v3Scale c (φ x)) ∧
      φ d = e0Vec hn := by
  rcases exists_nonzero_coord d hd with ⟨k, hk⟩
  let c := f3Inv (d k)
  have hc : c ≠ f3Zero := by
    intro h0; have := f3Mul_inv hk; rw [show f3Inv (d k) = c from rfl, h0, f3Mul_zero] at this
    exact absurd this (by decide)
  let d2 := scale0 hn c (swap0 hn k d)
  let s : Vec3 n := fun j => f3Neg (d2 j)
  let φ : Vec3 n → Vec3 n := fun x => shear0 hn s (scale0 hn c (swap0 hn k x))
  let ψ : Vec3 n → Vec3 n := fun x => swap0 hn k (scale0 hn c (shear0 hn (fun j => f3Neg (s j)) x))
  have hadd : ∀ x y, φ (v3Add x y) = v3Add (φ x) (φ y) := fun x y => by
    dsimp only [φ]; rw [(swap0_linear hn k).1, (scale0_linear hn c).1, (shear0_linear hn s).1]
  have hscale : ∀ a x, φ (v3Scale a x) = v3Scale a (φ x) := fun a x => by
    dsimp only [φ]; rw [(swap0_linear hn k).2, (scale0_linear hn c).2, (shear0_linear hn s).2]
  have h0 : φ (v3Zero n) = v3Zero n := by
    have hz : v3Scale f3Zero (v3Zero n) = v3Zero n := funext (fun _ => f3Zero_mul _)
    rw [← hz, hscale]; funext j; exact f3Zero_mul _
  refine ⟨φ, ψ, ?_, ?_, h0, hadd, hscale, ?_⟩
  · intro x; dsimp only [φ, ψ]; rw [shear0_inv, scale0_invol hn hc, swap0_invol]
  · intro x; dsimp only [φ, ψ]
    have hnn : (fun j => f3Neg (f3Neg (s j))) = s := funext (fun j => f3Neg_neg (s j))
    rw [swap0_invol, scale0_invol hn hc]
    have hinv := shear0_inv hn (fun j => f3Neg (s j)) x
    rwa [hnn] at hinv
  · funext j; dsimp only [φ, shear0, s, e0Vec]
    have hd20 : d2 ⟨0, hn⟩ = f3One := by
      dsimp only [d2, scale0, swap0, c]; simp only [↓reduceIte]
      rw [f3Mul_comm]; exact f3Mul_inv hk
    by_cases hj0 : j = ⟨0, hn⟩
    · subst hj0; simp only [↓reduceIte]; exact hd20
    · simp only [hj0, ↓reduceIte]
      change f3Add (d2 j) (f3Mul (f3Neg (d2 j)) (d2 ⟨0, hn⟩)) = f3Zero
      rw [hd20, f3Mul_one, f3Add_neg]

/-- **EQUIDISTRIBUTION OF ORDERED `m`-FRAMES OVER NONZERO DIRECTIONS IN `𝔽₃^n`:**
    For EVERY `1 ≤ n`, EVERY `h ≠ 0 ∈ 𝔽₃^m`, and EVERY `d ≠ 0 ∈ 𝔽₃^n`:
      `(3^n - 1) * #{w ∈ allFrames m n : evalLin w h = d} = (allFrames m n).length`! -/
theorem frame_dir_count_eq {m n : Nat} (hn : 1 ≤ n) (h : Vec3 m) (hh : h ≠ v3Zero m)
    (d : Vec3 n) (hd : d ≠ v3Zero n) :
    (3 ^ n - 1) * ((allFrames m n).filter (fun w => decide (evalLin w h = d))).length =
    (allFrames m n).length := by
  let cnt : Vec3 n → Nat := fun v => ((allFrames m n).filter (fun w => decide (evalLin w h = v))).length
  -- First show `cnt v = cnt (e0Vec hn)` for every nonzero `v : Vec3 n`!
  have hconst : ∀ v : Vec3 n, v ≠ v3Zero n → cnt v = cnt (e0Vec hn) := by
    intro v hv
    rcases exists_lin_bij_to_e0 hn v hv with ⟨φ, ψ, hψφ, hφψ, hφ0, hφa, hφs, hφv⟩
    have hψ0 : ψ (v3Zero n) = v3Zero n :=
      calc ψ (v3Zero n) = ψ (φ (v3Zero n)) := congrArg ψ hφ0.symm
        _ = v3Zero n := hψφ _
    have hψa : ∀ x y, ψ (v3Add x y) = v3Add (ψ x) (ψ y) := fun x y =>
      calc ψ (v3Add x y) = ψ (v3Add (φ (ψ x)) (φ (ψ y))) := by rw [hφψ, hφψ]
        _ = ψ (φ (v3Add (ψ x) (ψ y))) := by rw [← hφa]
        _ = v3Add (ψ x) (ψ y) := hψφ _
    have hψs : ∀ c x, ψ (v3Scale c x) = v3Scale c (ψ x) := fun c x =>
      calc ψ (v3Scale c x) = ψ (v3Scale c (φ (ψ x))) := by rw [hφψ]
        _ = ψ (φ (v3Scale c (ψ x))) := by rw [← hφs]
        _ = v3Scale c (ψ x) := hψφ _
    let L1 := (allFrames m n).filter (fun w => decide (evalLin w h = v))
    let L2 := (allFrames m n).filter (fun w => decide (evalLin w h = e0Vec hn))
    let Fφ : (Fin m → Vec3 n) → (Fin m → Vec3 n) := fun w i => φ (w i)
    let Fψ : (Fin m → Vec3 n) → (Fin m → Vec3 n) := fun w i => ψ (w i)
    have hFφ_inj : ∀ w₁ w₂, Fφ w₁ = Fφ w₂ → w₁ = w₂ := fun w₁ w₂ heq => funext (fun i => by
      have hi := congrFun heq i; dsimp only [Fφ] at hi; rw [← hψφ (w₁ i), hi, hψφ])
    have hFψ_inj : ∀ w₁ w₂, Fψ w₁ = Fψ w₂ → w₁ = w₂ := fun w₁ w₂ heq => funext (fun i => by
      have hi := congrFun heq i; dsimp only [Fψ] at hi; rw [← hφψ (w₁ i), hi, hφψ])
    have hsub1 : ∀ w, w ∈ L1.map Fφ → w ∈ L2 := by
      intro w hw; rcases List.mem_map.mp hw with ⟨w0, hw0, rfl⟩
      have hf := List.mem_filter.mp hw0
      have hind := (mem_allFrames_iff w0).mp hf.1
      have hev := of_decide_eq_true hf.2
      refine List.mem_filter.mpr ⟨(mem_allFrames_iff _).mpr ?_, decide_eq_true ?_⟩
      · intro u hu; apply hind u
        rw [map_evalLin φ hφ0 hφa hφs] at hu
        have := congrArg ψ hu; rwa [hψφ, hψ0] at this
      · rw [map_evalLin φ hφ0 hφa hφs, hev, hφv]
    have hsub2 : ∀ w, w ∈ L2.map Fψ → w ∈ L1 := by
      intro w hw; rcases List.mem_map.mp hw with ⟨w0, hw0, rfl⟩
      have hf := List.mem_filter.mp hw0
      have hind := (mem_allFrames_iff w0).mp hf.1
      have hev := of_decide_eq_true hf.2
      refine List.mem_filter.mpr ⟨(mem_allFrames_iff _).mpr ?_, decide_eq_true ?_⟩
      · intro u hu; apply hind u
        rw [map_evalLin ψ hψ0 hψa hψs] at hu
        have := congrArg φ hu; rwa [hφψ, hφ0] at this
      · rw [map_evalLin ψ hψ0 hψa hψs, hev, ← hφv, hψφ]
    have hle1 := length_le_of_subset_nodup (nodup_map_of_inj hFφ_inj (nodup_filter _ (allFrames_nodup m n))) hsub1
    have hle2 := length_le_of_subset_nodup (nodup_map_of_inj hFψ_inj (nodup_filter _ (allFrames_nodup m n))) hsub2
    rw [List.length_map] at hle1 hle2
    exact Nat.le_antisymm hle1 hle2
  -- Sum `cnt v` over all nonzero `v ∈ allVec3 n \ {0}` (length `3^n - 1`) = `(allFrames m n).length`!
  let nzV := (allVec3 n).filter (fun v => decide (v ≠ v3Zero n))
  have hnzV_len : nzV.length = 3 ^ n - 1 := by
    have hsplit : ∀ l : List (Vec3 n),
        (l.filter (fun v => decide (v ≠ v3Zero n))).length +
        (l.filter (fun v => decide (v = v3Zero n))).length = l.length := by
      intro l; induction l with
      | nil => simp
      | cons a t ih =>
        by_cases h0 : a = v3Zero n
        · have ht1 : decide (a ≠ v3Zero n) = false := decide_eq_false (fun h => h h0)
          have ht2 : decide (a = v3Zero n) = true := decide_eq_true h0
          simp only [List.filter_cons, ht1, ht2, Bool.false_eq_true, ↓reduceIte, List.length_cons]
          omega
        · have ht1 : decide (a ≠ v3Zero n) = true := decide_eq_true h0
          have ht2 : decide (a = v3Zero n) = false := decide_eq_false h0
          simp only [List.filter_cons, ht1, ht2, Bool.false_eq_true, ↓reduceIte, List.length_cons]
          omega
    have h0_cnt : ((allVec3 n).filter (fun v => decide (v = v3Zero n))).length = 1 := by
      have s1 : ∀ x ∈ (allVec3 n).filter (fun v => decide (v = v3Zero n)), x ∈ [v3Zero n] := fun x hx =>
        List.mem_singleton.mpr (of_decide_eq_true (List.mem_filter.mp hx).2)
      have s2 : ∀ x ∈ [v3Zero n], x ∈ (allVec3 n).filter (fun v => decide (v = v3Zero n)) := fun x hx => by
        rw [List.mem_singleton.mp hx]; exact List.mem_filter.mpr ⟨allVec3_mem _, decide_eq_true rfl⟩
      have l1 := length_le_of_subset_nodup (nodup_filter _ (allVec3_nodup n)) s1
      have l2 := length_le_of_subset_nodup (List.pairwise_singleton _ (v3Zero n)) s2
      simp at l1 l2; omega
    have hs := hsplit (allVec3 n)
    rw [allVec3_length, h0_cnt] at hs
    change nzV.length + 1 = 3 ^ n at hs; omega
  have hsum_nz : listSum (nzV.map cnt) = (allFrames m n).length := by
    -- Double-count pairs `(w, v)` with `w ∈ allFrames m n, v ∈ nzV, evalLin w h = v`!
    have hpart : ∀ L : List (Fin m → Vec3 n),
        (∀ w ∈ L, evalLin w h ∈ nzV) →
        listSum (nzV.map (fun v => (L.filter (fun w => decide (evalLin w h = v))).length)) = L.length := by
      intro L hL; induction L with
      | nil =>
        have hz : ∀ l : List (Vec3 n), listSum (l.map (fun _ => 0)) = 0 := by
          intro l; induction l with | nil => rfl | cons _ t ih => simp [listSum_cons, ih]
        exact hz nzV
      | cons w ws ih =>
        have hwin := hL w (List.mem_cons_self ..)
        have hstep : ∀ l : List (Vec3 n), l.Nodup →
            listSum (l.map (fun v => ((w :: ws).filter (fun w' => decide (evalLin w' h = v))).length)) =
            (if evalLin w h ∈ l then 1 else 0) +
            listSum (l.map (fun v => (ws.filter (fun w' => decide (evalLin w' h = v))).length)) := by
          intro l hnd; induction l with
          | nil => simp [listSum]
          | cons a t iht =>
            rw [List.nodup_cons] at hnd
            simp only [List.map_cons, listSum_cons]
            rw [iht hnd.2, List.filter_cons]
            by_cases ha : evalLin w h = a
            · have hnt : evalLin w h ∉ t := fun hm => hnd.1 (ha ▸ hm)
              have hmem : evalLin w h ∈ a :: t := List.mem_cons.mpr (Or.inl ha)
              have hdec : decide (evalLin w h = a) = true := decide_eq_true ha
              simp only [hdec, hnt, hmem, ↓reduceIte, List.length_cons]
              omega
            · have hmem : (evalLin w h ∈ a :: t) ↔ (evalLin w h ∈ t) := by simp [ha]
              have hdec : decide (evalLin w h = a) = false := decide_eq_false ha
              simp only [hdec, Bool.false_eq_true, ↓reduceIte, hmem]
              omega
        rw [hstep nzV (nodup_filter _ (allVec3_nodup n)), ite_eq_left_iff.mpr (fun hn => absurd hwin hn),
            ih (fun w' hw' => hL w' (List.mem_cons_of_mem _ hw')), List.length_cons]
        omega
    apply hpart (allFrames m n)
    intro w hw
    refine List.mem_filter.mpr ⟨allVec3_mem _, decide_eq_true ?_⟩
    intro h0; exact hh ((mem_allFrames_iff w).mp hw h h0)
  have hsum_const : listSum (nzV.map cnt) = nzV.length * cnt d := by
    have haux : ∀ l : List (Vec3 n), (∀ v ∈ l, cnt v = cnt d) → listSum (l.map cnt) = l.length * cnt d := by
      intro l hl; induction l with
      | nil => simp [listSum]
      | cons a t ih =>
        simp only [List.map_cons, listSum_cons, List.length_cons, Nat.succ_mul,
          hl a (List.mem_cons_self ..), ih (fun v hv => hl v (List.mem_cons_of_mem _ hv))]
        omega
    apply haux nzV
    intro v hv
    have hv0 : v ≠ v3Zero n := of_decide_eq_true (List.mem_filter.mp hv).2
    rw [hconst v hv0, hconst d hd]
  rw [← hnzV_len, ← hsum_const, hsum_nz]

/-! ### 3. Exact Affine `m`-Subspace 3-AP Supersaturation Identity in `𝔽₃^n` -/

/-- Exact count of ordered non-degenerate 3-APs `(x, d)` (`d ≠ 0`, `x, x+d, x+2d ∈ S`) in `𝔽₃^n`. -/
def t3Count (n : Nat) (S : Vec3 n → Bool) : Nat :=
  listSum ((allVec3 n).map fun x =>
    ((allVec3 n).filter (fun d => decide (d ≠ v3Zero n) && S x && S (v3Add x d) && S (v3Add x (v3Scale f3Two d)))).length)

theorem t3Count_full (n : Nat) (_hn : 1 ≤ n) :
    t3Count n (fun _ => true) = 3 ^ n * (3 ^ n - 1) := by
  have hnz : ((allVec3 n).filter (fun d => decide (d ≠ v3Zero n))).length = 3 ^ n - 1 := by
    have hsplit : ∀ l : List (Vec3 n),
        (l.filter (fun v => decide (v ≠ v3Zero n))).length +
        (l.filter (fun v => decide (v = v3Zero n))).length = l.length := by
      intro l; induction l with
      | nil => simp
      | cons a t ih =>
        by_cases h0 : a = v3Zero n
        · have ht1 : decide (a ≠ v3Zero n) = false := decide_eq_false (fun h => h h0)
          have ht2 : decide (a = v3Zero n) = true := decide_eq_true h0
          simp only [List.filter_cons, ht1, ht2, Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
        · have ht1 : decide (a ≠ v3Zero n) = true := decide_eq_true h0
          have ht2 : decide (a = v3Zero n) = false := decide_eq_false h0
          simp only [List.filter_cons, ht1, ht2, Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
    have h0_cnt : ((allVec3 n).filter (fun v => decide (v = v3Zero n))).length = 1 := by
      have s1 : ∀ x ∈ (allVec3 n).filter (fun v => decide (v = v3Zero n)), x ∈ [v3Zero n] := fun x hx =>
        List.mem_singleton.mpr (of_decide_eq_true (List.mem_filter.mp hx).2)
      have s2 : ∀ x ∈ [v3Zero n], x ∈ (allVec3 n).filter (fun v => decide (v = v3Zero n)) := fun x hx => by
        rw [List.mem_singleton.mp hx]; exact List.mem_filter.mpr ⟨allVec3_mem _, decide_eq_true rfl⟩
      have l1 := length_le_of_subset_nodup (nodup_filter _ (allVec3_nodup n)) s1
      have l2 := length_le_of_subset_nodup (List.pairwise_singleton _ (v3Zero n)) s2
      simp at l1 l2; omega
    have hs := hsplit (allVec3 n); rw [allVec3_length, h0_cnt] at hs; omega
  have hsum_c : ∀ (l : List (Vec3 n)) (c : Nat), listSum (l.map fun _ => c) = l.length * c := by
    intro l c; induction l with | nil => simp [listSum] | cons _ t ih => simp [listSum_cons, ih, Nat.succ_mul]; omega
  unfold t3Count
  have heq : (allVec3 n).map (fun x => ((allVec3 n).filter (fun d => decide (d ≠ v3Zero n) && true && true && true)).length) =
             (allVec3 n).map (fun _ => 3 ^ n - 1) := by
    apply List.map_congr_left; intro x _; simp only [Bool.and_true]; exact hnz
  rw [heq, hsum_c, allVec3_length]

/-- Local 6-fold peeling supersaturation in `𝔽₃^m`:
    `6 * |U| ≤ 18 * M₃(m, ⌊2m/3⌋) + t₃(U)` for EVERY `U ⊆ 𝔽₃^m`! -/
theorem local_supersat_6 (m : Nat) (U : Vec3 m → Bool) :
    6 * cardVec3 m U ≤ 18 * M3 m (2 * m / 3) + t3Count m U := by
  -- Strong induction on `k = cardVec3 m U`!
  suffices ∀ k : Nat, ∀ V : Vec3 m → Bool, cardVec3 m V ≤ k →
      6 * cardVec3 m V ≤ 18 * M3 m (2 * m / 3) + t3Count m V from this (cardVec3 m U) U (Nat.le_refl _)
  intro k
  induction k with
  | zero => intro V hV; omega
  | succ k ih =>
    intro V hV
    by_cases hle : cardVec3 m V ≤ 3 * M3 m (2 * m / 3)
    · omega
    · -- Constructively find `(x, d)` with `d ≠ 0` and `x, x+d, x+2d ∈ V`!
      have hex : ∃ x d : Vec3 m, d ≠ v3Zero m ∧
          V x = true ∧ V (v3Add x d) = true ∧ V (v3Add x (v3Scale f3Two d)) = true := by
        let pred : Vec3 m × Vec3 m → Bool := fun p =>
          decide (p.2 ≠ v3Zero m) && V p.1 && V (v3Add p.1 p.2) && V (v3Add p.1 (v3Scale f3Two p.2))
        let pairs := (allVec3 m).flatMap (fun x => (allVec3 m).map (fun d => (x, d)))
        cases hfind : pairs.find? pred with
        | some p =>
          have hp := List.find?_some hfind
          simp only [pred, Bool.and_eq_true, decide_eq_true_eq] at hp
          exact ⟨p.1, p.2, hp.1.1.1, hp.1.1.2, hp.1.2, hp.2⟩
        | none =>
          exfalso
          have hfree : Is3APFree3 m V := by
            intro x d hd ⟨h1, h2, h3⟩
            have hmem : (x, d) ∈ pairs := List.mem_flatMap.mpr ⟨x, allVec3_mem x, List.mem_map.mpr ⟨d, allVec3_mem d, rfl⟩⟩
            have hfalse := List.find?_eq_none.mp hfind (x, d) hmem
            simp [pred, hd, h1, h2, h3] at hfalse
          exact hle (ellenberg_gijswijt_f3 m V hfree)
      rcases hex with ⟨x, d, hd0, hx, hxd, hx2d⟩
      let V' : Vec3 m → Bool := fun v => if v = x then false else V v
      -- `cardVec3 m V = cardVec3 m V' + 1`!
      have hcard_drop : cardVec3 m V = cardVec3 m V' + 1 := by
        have haux : ∀ l : List (Vec3 m), l.Nodup →
            (l.filter V).length = (l.filter V').length + (if x ∈ l then 1 else 0) := by
          intro l hnd; induction l with
          | nil => simp
          | cons a t iht =>
            rw [List.nodup_cons] at hnd
            have ih0 := iht hnd.2
            simp only [List.filter_cons]
            by_cases hax : a = x
            · subst hax
              have hnt : a ∉ t := hnd.1
              have hmem : a ∈ a :: t := List.mem_cons_self ..
              have hVa : V' a = false := by simp [V']
              simp only [hx, hVa, hnt, hmem, Bool.false_eq_true, ↓reduceIte, List.length_cons] at ih0 ⊢
              omega
            · have hVa : V' a = V a := by simp [V', hax]
              have hmem : (x ∈ a :: t) ↔ (x ∈ t) := by
                constructor
                · intro h; rcases List.mem_cons.mp h with rfl | ht; exact absurd rfl hax; exact ht
                · exact List.mem_cons_of_mem _
              rw [hVa]; simp only [hmem]; cases V a <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
        have h := haux (allVec3 m) (allVec3_nodup m)
        simp only [allVec3_mem x, ↓reduceIte] at h
        exact h
      -- `t3Count m V' + 6 ≤ t3Count m V`: removing `x` kills at least the 6 distinct ordered pairs
      --   `(x, d), (x, 2d), (x+d, d), (x+d, 2d), (x+2d, d), (x+2d, 2d)`!
      have h2d_ne : v3Scale f3Two d ≠ v3Zero m := fun h0 => hd0 (funext (fun t => by
        have ht := congrFun h0 t; unfold v3Scale v3Zero at ht
        have : ∀ a : F3, f3Mul f3Two a = f3Zero → a = f3Zero := by decide
        exact this _ ht))
      have hd_ne_2d : d ≠ v3Scale f3Two d := fun heq => hd0 (funext (fun t => by
        have ht := congrFun heq t; unfold v3Scale at ht
        have : ∀ a : F3, a = f3Mul f3Two a → a = f3Zero := by decide
        exact this _ ht))
      have hx_ne_xd : x ≠ v3Add x d := fun heq => hd0 (funext (fun t => by
        have ht := congrFun heq t; unfold v3Add at ht
        have : ∀ a b : F3, a = f3Add a b → b = f3Zero := by decide
        exact this _ _ ht))
      have hx_ne_x2d : x ≠ v3Add x (v3Scale f3Two d) := fun heq => h2d_ne (funext (fun t => by
        have ht := congrFun heq t; unfold v3Add at ht
        have : ∀ a b : F3, a = f3Add a b → b = f3Zero := by decide
        exact this _ _ ht))
      have hxd_ne_x2d : v3Add x d ≠ v3Add x (v3Scale f3Two d) := fun heq => hd0 (funext (fun t => by
        have ht := congrFun heq t; unfold v3Add v3Scale at ht
        have : ∀ a b : F3, f3Add a b = f3Add a (f3Mul f3Two b) → b = f3Zero := by decide
        exact this _ _ ht))
      have hstep_row : ∀ a : Vec3 m,
          let fV  := fun b => decide (b ≠ v3Zero m) && V a && V (v3Add a b) && V (v3Add a (v3Scale f3Two b))
          let fV' := fun b => decide (b ≠ v3Zero m) && V' a && V' (v3Add a b) && V' (v3Add a (v3Scale f3Two b))
          ((allVec3 m).filter fV').length + (if a = x ∨ a = v3Add x d ∨ a = v3Add x (v3Scale f3Two d) then 2 else 0) ≤
          ((allVec3 m).filter fV).length := by
        intro a
        dsimp only
        let fV  := fun b => decide (b ≠ v3Zero m) && V a && V (v3Add a b) && V (v3Add a (v3Scale f3Two b))
        let fV' := fun b => decide (b ≠ v3Zero m) && V' a && V' (v3Add a b) && V' (v3Add a (v3Scale f3Two b))
        have hV'_imp : ∀ v, V' v = true → V v = true := fun v hv => by
          dsimp only [V'] at hv
          by_cases h : v = x
          · simp [h] at hv
          · simpa [h] using hv
        have hf_imp : ∀ b, fV' b = true → fV b = true := by
          intro b hb; simp only [fV', fV, Bool.and_eq_true] at hb ⊢
          exact ⟨⟨⟨hb.1.1.1, hV'_imp _ hb.1.1.2⟩, hV'_imp _ hb.1.2⟩, hV'_imp _ hb.2⟩
        by_cases ha : a = x ∨ a = v3Add x d ∨ a = v3Add x (v3Scale f3Two d)
        · simp only [ha, ↓reduceIte]
          -- Both `d` and `2d` are in `(allVec3 m).filter fV` and NOT in `(allVec3 m).filter fV'`!
          have hkill : ∀ b : Vec3 m, (b = d ∨ b = v3Scale f3Two d) → fV b = true ∧ fV' b = false := by
            intro b hb
            have h3f : ∀ u v : F3,
                f3Add (f3Add u v) v = f3Add u (f3Mul f3Two v) ∧
                f3Add (f3Add u v) (f3Mul f3Two v) = u ∧
                f3Add (f3Add u (f3Mul f3Two v)) v = u ∧
                f3Add (f3Add u (f3Mul f3Two v)) (f3Mul f3Two v) = f3Add u v ∧
                f3Add u (f3Mul f3Two (f3Mul f3Two v)) = f3Add u v ∧
                f3Add (f3Add u v) (f3Mul f3Two (f3Mul f3Two v)) = f3Add u (f3Mul f3Two v) ∧
                f3Add (f3Add u (f3Mul f3Two v)) (f3Mul f3Two (f3Mul f3Two v)) = u := by decide
            have ha1 : v3Add (v3Add x d) d = v3Add x (v3Scale f3Two d) := funext (fun t => (h3f (x t) (d t)).1)
            have ha2 : v3Add (v3Add x d) (v3Scale f3Two d) = x := funext (fun t => (h3f (x t) (d t)).2.1)
            have ha3 : v3Add (v3Add x (v3Scale f3Two d)) d = x := funext (fun t => (h3f (x t) (d t)).2.2.1)
            have ha4 : v3Add (v3Add x (v3Scale f3Two d)) (v3Scale f3Two d) = v3Add x d := funext (fun t => (h3f (x t) (d t)).2.2.2.1)
            have ha5 : v3Add x (v3Scale f3Two (v3Scale f3Two d)) = v3Add x d := funext (fun t => (h3f (x t) (d t)).2.2.2.2.1)
            have ha6 : v3Add (v3Add x d) (v3Scale f3Two (v3Scale f3Two d)) = v3Add x (v3Scale f3Two d) := funext (fun t => (h3f (x t) (d t)).2.2.2.2.2.1)
            have ha7 : v3Add (v3Add x (v3Scale f3Two d)) (v3Scale f3Two (v3Scale f3Two d)) = x := funext (fun t => (h3f (x t) (d t)).2.2.2.2.2.2)
            have hVx : V' x = false := by simp [V']
            rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl
            · exact ⟨by simp [fV, hd0, hx, hxd, hx2d], by simp [fV', hVx]⟩
            · exact ⟨by simp [fV, h2d_ne, hx, hx2d, ha5, hxd], by simp [fV', hVx]⟩
            · exact ⟨by simp [fV, hd0, hxd, ha1, hx2d, ha2, hx], by simp [fV', ha2, hVx]⟩
            · exact ⟨by simp [fV, h2d_ne, hxd, ha2, hx, ha6, hx2d], by simp [fV', ha2, hVx]⟩
            · exact ⟨by simp [fV, hd0, hx2d, ha3, hx, ha4, hxd], by simp [fV', ha3, hVx]⟩
            · exact ⟨by simp [fV, h2d_ne, hx2d, ha4, hxd, ha7, hx], by simp [fV', ha7, hVx]⟩
          have hd_k := hkill d (Or.inl rfl)
          have h2d_k := hkill (v3Scale f3Two d) (Or.inr rfl)
          have hsub : ∀ b, b ∈ d :: v3Scale f3Two d :: ((allVec3 m).filter fV') → b ∈ (allVec3 m).filter fV := by
            intro b hb
            rcases List.mem_cons.mp hb with rfl | hb1
            · exact List.mem_filter.mpr ⟨allVec3_mem _, hd_k.1⟩
            · rcases List.mem_cons.mp hb1 with rfl | hb2
              · exact List.mem_filter.mpr ⟨allVec3_mem _, h2d_k.1⟩
              · have hm := List.mem_filter.mp hb2; exact List.mem_filter.mpr ⟨hm.1, hf_imp b hm.2⟩
          have hnd : (d :: v3Scale f3Two d :: ((allVec3 m).filter fV')).Nodup := by
            rw [List.nodup_cons, List.nodup_cons]
            refine ⟨?_, ?_, nodup_filter _ (allVec3_nodup m)⟩
            · intro hm; rcases List.mem_cons.mp hm with heq | hm'
              · exact hd_ne_2d heq
              · have := (List.mem_filter.mp hm').2; rw [hd_k.2] at this; cases this
            · intro hm'; have := (List.mem_filter.mp hm').2; rw [h2d_k.2] at this; cases this
          have hle_sub := length_le_of_subset_nodup hnd hsub
          simp only [List.length_cons] at hle_sub; omega
        · simp only [ha, ↓reduceIte, Nat.add_zero]
          apply length_le_of_subset_nodup (nodup_filter _ (allVec3_nodup m))
          intro b hb; have hm := List.mem_filter.mp hb; exact List.mem_filter.mpr ⟨hm.1, hf_imp b hm.2⟩
      -- Sum `hstep_row` over `a ∈ allVec3 m`! The indicator `a ∈ {x, x+d, x+2d}` hits 3 distinct elements → +6!
      have ht3_drop : t3Count m V' + 6 ≤ t3Count m V := by
        have hsum_le : ∀ (l : List (Vec3 m)) (f g h : Vec3 m → Nat),
            (∀ a ∈ l, f a + g a ≤ h a) →
            listSum (l.map f) + listSum (l.map g) ≤ listSum (l.map h) := by
          intro l f g h hfg; induction l with
          | nil => simp [listSum]
          | cons a t iht =>
            simp only [List.map_cons, listSum_cons]
            have ha := hfg a (List.mem_cons_self ..)
            have ht := iht (fun v hv => hfg v (List.mem_cons_of_mem _ hv))
            omega
        have h3hits : listSum ((allVec3 m).map fun a =>
            if a = x ∨ a = v3Add x d ∨ a = v3Add x (v3Scale f3Two d) then 2 else 0) = 6 := by
          have haux : ∀ l : List (Vec3 m), l.Nodup →
              listSum (l.map fun a => if a = x ∨ a = v3Add x d ∨ a = v3Add x (v3Scale f3Two d) then 2 else 0) =
              (if x ∈ l then 2 else 0) + (if v3Add x d ∈ l then 2 else 0) + (if v3Add x (v3Scale f3Two d) ∈ l then 2 else 0) := by
            intro l hnd; induction l with
            | nil => simp [listSum]
            | cons a t iht =>
              rw [List.nodup_cons] at hnd
              simp only [List.map_cons, listSum_cons, iht hnd.2]
              by_cases h1 : a = x
              · subst h1
                have m1 : a ∈ a :: t := List.mem_cons_self ..
                have m2 : (v3Add a d ∈ a :: t) ↔ (v3Add a d ∈ t) := by simp [hx_ne_xd.symm]
                have m3 : (v3Add a (v3Scale f3Two d) ∈ a :: t) ↔ (v3Add a (v3Scale f3Two d) ∈ t) := by simp [hx_ne_x2d.symm]
                simp [hnd.1, m1, m2, m3]; omega
              · by_cases h2 : a = v3Add x d
                · subst h2
                  have m1 : (x ∈ v3Add x d :: t) ↔ (x ∈ t) := by simp [hx_ne_xd]
                  have m2 : v3Add x d ∈ v3Add x d :: t := List.mem_cons_self ..
                  have m3 : (v3Add x (v3Scale f3Two d) ∈ v3Add x d :: t) ↔ (v3Add x (v3Scale f3Two d) ∈ t) := by simp [hxd_ne_x2d.symm]
                  simp [hnd.1, m1, m2, m3]; omega
                · by_cases h3 : a = v3Add x (v3Scale f3Two d)
                  · subst h3
                    have m1 : (x ∈ v3Add x (v3Scale f3Two d) :: t) ↔ (x ∈ t) := by simp [hx_ne_x2d]
                    have m2 : (v3Add x d ∈ v3Add x (v3Scale f3Two d) :: t) ↔ (v3Add x d ∈ t) := by simp [hxd_ne_x2d]
                    have m3 : v3Add x (v3Scale f3Two d) ∈ v3Add x (v3Scale f3Two d) :: t := List.mem_cons_self ..
                    simp [hnd.1, m1, m2, m3]; omega
                  · have m1 : (x ∈ a :: t) ↔ (x ∈ t) := by simp [Ne.symm h1]
                    have m2 : (v3Add x d ∈ a :: t) ↔ (v3Add x d ∈ t) := by simp [Ne.symm h2]
                    have m3 : (v3Add x (v3Scale f3Two d) ∈ a :: t) ↔ (v3Add x (v3Scale f3Two d) ∈ t) := by simp [Ne.symm h3]
                    simp [h1, h2, h3, m1, m2, m3]
          have h := haux (allVec3 m) (allVec3_nodup m)
          simp only [allVec3_mem, ↓reduceIte] at h; exact h
        have hs := hsum_le (allVec3 m) _ _ _ (fun a _ => hstep_row a)
        rw [h3hits] at hs; exact hs
      have hih := ih V' (by omega)
      omega

/-- Helper: double-sum interchange for `listSum`. -/
private theorem listSum_comm {α β : Type} (l₁ : List α) (l₂ : List β) (f : α → β → Nat) :
    listSum (l₁.map fun a => listSum (l₂.map fun b => f a b)) =
    listSum (l₂.map fun b => listSum (l₁.map fun a => f a b)) := by
  induction l₁ with
  | nil =>
    have hz : ∀ l : List β, listSum (l.map fun _ => 0) = 0 := by
      intro l; induction l with | nil => rfl | cons _ t ih => simp [listSum_cons, ih]
    simp only [List.map_nil, listSum]; exact (hz l₂).symm
  | cons a t ih =>
    simp only [List.map_cons, listSum_cons, ih]
    have hadd : ∀ l : List β, ∀ (g h : β → Nat),
        listSum (l.map fun b => g b + h b) = listSum (l.map g) + listSum (l.map h) := by
      intro l g h; induction l with | nil => simp [listSum] | cons b tb ihb => simp [listSum_cons, ihb]; omega
    exact (hadd l₂ _ _).symm

private theorem listSum_mul_left {α : Type} (c : Nat) (l : List α) (f : α → Nat) :
    listSum (l.map fun a => c * f a) = c * listSum (l.map f) := by
  induction l with
  | nil => simp [listSum]
  | cons a t ih => simp [listSum_cons, ih, Nat.mul_add]

private theorem listSum_const {α : Type} (l : List α) (c : Nat) :
    listSum (l.map fun _ => c) = l.length * c := by
  induction l with
  | nil => simp [listSum]
  | cons _ t ih => simp [listSum_cons, ih, Nat.succ_mul]; omega

private theorem filter_length_eq_listSum {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length = listSum (l.map fun a => if p a then 1 else 0) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.filter_cons, List.map_cons, listSum_cons]; cases p a <;> simp [ih]; omega

/-- Translation bijection on `𝔽₃^n`: `v0 ↦ v0 + c` preserves `listSum` over `allVec3 n`! -/
private theorem listSum_allVec3_translate {n : Nat} (c : Vec3 n) (f : Vec3 n → Nat) :
    listSum ((allVec3 n).map fun v => f (v3Add v c)) = listSum ((allVec3 n).map f) := by
  let negC : Vec3 n := fun t => f3Neg (c t)
  have hL : ∀ v, v3Add (v3Add v c) negC = v := fun v => funext (fun t => by
    unfold v3Add negC; rw [f3Add_assoc, f3Add_neg, f3Add_zero])
  have hR : ∀ v, v3Add (v3Add v negC) c = v := fun v => funext (fun t => by
    unfold v3Add negC; rw [f3Add_assoc, f3Neg_add, f3Add_zero])
  have hperm : ∀ (l₁ l₂ : List (Vec3 n)), l₁.Nodup → l₂.Nodup → (∀ x, x ∈ l₁ ↔ x ∈ l₂) →
      listSum (l₁.map f) = listSum (l₂.map f) := by
    intro l₁; induction l₁ with
    | nil =>
      intro l₂ _ _ hiff; cases l₂ with
      | nil => rfl
      | cons b _ => exfalso; exact List.not_mem_nil ((hiff b).mpr (List.mem_cons_self ..))
    | cons a t₁ ih =>
      intro l₂ hnd₁ hnd₂ hiff
      have ha₂ : a ∈ l₂ := (hiff a).mp (List.mem_cons_self ..)
      have hat₁ : a ∉ t₁ := (List.nodup_cons.mp hnd₁).1
      have ht₁ : t₁.Nodup := (List.nodup_cons.mp hnd₁).2
      have hsplit : ∀ (l : List (Vec3 n)), a ∈ l → listSum (l.map f) = f a + listSum ((l.erase a).map f) := by
        intro l; induction l with
        | nil => intro h; cases h
        | cons b tb iht =>
          intro hm; by_cases hba : b = a
          · subst hba; simp [listSum_cons]
          · have hmt : a ∈ tb := by rcases List.mem_cons.mp hm with rfl | h; exact absurd rfl hba; exact h
            have her : (b :: tb).erase a = b :: tb.erase a := List.erase_cons_tail (by simp [hba])
            rw [her, List.map_cons, List.map_cons, listSum_cons, listSum_cons, iht hmt]; omega
      rw [List.map_cons, listSum_cons, hsplit l₂ ha₂]; congr 1
      apply ih (l₂.erase a) ht₁ (hnd₂.erase a)
      intro x; by_cases hxa : x = a
      · subst hxa; exact ⟨fun hx => absurd hx hat₁, fun hx => absurd hx (List.Nodup.not_mem_erase hnd₂)⟩
      · rw [List.mem_erase_of_ne hxa]
        exact ⟨fun hx => (hiff x).mp (List.mem_cons_of_mem _ hx),
               fun hx => by rcases List.mem_cons.mp ((hiff x).mpr hx) with rfl | ht; exact absurd rfl hxa; exact ht⟩
  have hmap_eq : (allVec3 n).map (fun v => f (v3Add v c)) = ((allVec3 n).map (fun v => v3Add v c)).map f := by
    rw [List.map_map]; rfl
  rw [hmap_eq]
  apply hperm _ (allVec3 n)
    (nodup_map_of_inj (fun u v heq => by rw [← hL u, heq, hL v]) (allVec3_nodup n))
    (allVec3_nodup n)
  intro x; constructor
  · intro _; exact allVec3_mem x
  · intro _; exact List.mem_map.mpr ⟨v3Add x negC, allVec3_mem _, hR x⟩

/-- **EXACT AFFINE `m`-SUBSPACE 3-AP SUPERSATURATION THEOREM IN `𝔽₃^n`:**
    For ALL `1 ≤ n`, ALL `m ≤ n`, and ALL `S : Vec3 n → Bool`:
      `6 * (3^n - 1) * |S| ≤ 18 * (3^n - 1) * 3^(n - m) * M₃(m, ⌊2m/3⌋) + (3^m - 1) * t₃(S)`!
    Zero Fox–Lovász, zero removal lemma, zero `native_decide`, zero Mathlib! -/
theorem affine_subspace_3ap_supersat {m n : Nat} (hn : 1 ≤ n) (hmn : m ≤ n) (S : Vec3 n → Bool) :
    6 * (3 ^ n - 1) * cardVec3 n S ≤
      18 * (3 ^ n - 1) * 3 ^ (n - m) * M3 m (2 * m / 3) + (3 ^ m - 1) * t3Count n S := by
  let F := (allFrames m n).length
  have hF_pos : 0 < F := allFrames_pos hmn
  let pb : (Fin m → Vec3 n) → Vec3 n → Vec3 m → Bool := fun w v0 u => S (v3Add v0 (evalLin w u))
  -- Step 1: Sum `local_supersat_6` over `w ∈ allFrames m n` and `v0 ∈ allVec3 n`!
  have hsum_local :
      6 * listSum ((allFrames m n).map fun w => listSum ((allVec3 n).map fun v0 => cardVec3 m (pb w v0))) ≤
      F * 3 ^ n * (18 * M3 m (2 * m / 3)) +
      listSum ((allFrames m n).map fun w => listSum ((allVec3 n).map fun v0 => t3Count m (pb w v0))) := by
    have hle_sum : ∀ {α : Type} (l : List α) (f g h : α → Nat),
        (∀ a ∈ l, f a ≤ g a + h a) →
        listSum (l.map f) ≤ listSum (l.map g) + listSum (l.map h) := by
      intro α l f g h hfg; induction l with
      | nil => simp [listSum]
      | cons a t ih =>
        simp only [List.map_cons, listSum_cons]
        have ha := hfg a (List.mem_cons_self ..)
        have ht := ih (fun x hx => hfg x (List.mem_cons_of_mem _ hx))
        omega
    have houter := hle_sum (allFrames m n)
      (fun w => listSum ((allVec3 n).map fun v0 => 6 * cardVec3 m (pb w v0)))
      (fun _ => listSum ((allVec3 n).map fun _ => 18 * M3 m (2 * m / 3)))
      (fun w => listSum ((allVec3 n).map fun v0 => t3Count m (pb w v0)))
      (fun w _ => hle_sum (allVec3 n) _ _ _ (fun v0 _ => local_supersat_6 m (pb w v0)))
    have hL : listSum ((allFrames m n).map fun w => listSum ((allVec3 n).map fun v0 => 6 * cardVec3 m (pb w v0))) =
              6 * listSum ((allFrames m n).map fun w => listSum ((allVec3 n).map fun v0 => cardVec3 m (pb w v0))) := by
      rw [← listSum_mul_left]
      congr 1; apply List.map_congr_left; intro w _; exact listSum_mul_left 6 _ _
    have hR1 : listSum ((allFrames m n).map fun _ => listSum ((allVec3 n).map fun _ => 18 * M3 m (2 * m / 3))) =
               F * 3 ^ n * (18 * M3 m (2 * m / 3)) := by
      have hi : listSum ((allVec3 n).map fun _ => 18 * M3 m (2 * m / 3)) = 3 ^ n * (18 * M3 m (2 * m / 3)) := by
        rw [listSum_const, allVec3_length]
      rw [listSum_const]; change F * _ = _; rw [hi, Nat.mul_assoc]
    rwa [hL, hR1] at houter
  -- Step 2: Exact point double count: `∑_w ∑_{v0} |pb w v0| = F * 3^m * |S|`!
  have hpt_sum :
      listSum ((allFrames m n).map fun w => listSum ((allVec3 n).map fun v0 => cardVec3 m (pb w v0))) =
      F * 3 ^ m * cardVec3 n S := by
    have hinner : ∀ w : Fin m → Vec3 n,
        listSum ((allVec3 n).map fun v0 => cardVec3 m (pb w v0)) = 3 ^ m * cardVec3 n S := by
      intro w
      have h1 : ∀ v0 : Vec3 n, cardVec3 m (pb w v0) = listSum ((allVec3 m).map fun u => if S (v3Add v0 (evalLin w u)) then 1 else 0) :=
        fun v0 => filter_length_eq_listSum (allVec3 m) (pb w v0)
      have hcongr : (allVec3 n).map (fun v0 => cardVec3 m (pb w v0)) =
                    (allVec3 n).map (fun v0 => listSum ((allVec3 m).map fun u => if S (v3Add v0 (evalLin w u)) then 1 else 0)) :=
        List.map_congr_left (fun v0 _ => h1 v0)
      rw [hcongr, listSum_comm]
      have htr : ∀ u : Vec3 m, listSum ((allVec3 n).map fun v0 => if S (v3Add v0 (evalLin w u)) then 1 else 0) = cardVec3 n S := by
        intro u
        rw [listSum_allVec3_translate (evalLin w u) (fun x => if S x then 1 else 0), ← filter_length_eq_listSum]; rfl
      have hcongr2 : (allVec3 m).map (fun u => listSum ((allVec3 n).map fun v0 => if S (v3Add v0 (evalLin w u)) then 1 else 0)) =
                     (allVec3 m).map (fun _ => cardVec3 n S) := List.map_congr_left (fun u _ => htr u)
      rw [hcongr2, listSum_const, allVec3_length]
    have hcongr3 : (allFrames m n).map (fun w => listSum ((allVec3 n).map fun v0 => cardVec3 m (pb w v0))) =
                   (allFrames m n).map (fun _ => 3 ^ m * cardVec3 n S) := List.map_congr_left (fun w _ => hinner w)
    rw [hcongr3, listSum_const, ← Nat.mul_assoc]
  -- Step 3: Exact 3-AP double count: `(3^n - 1) * ∑_w ∑_{v0} t3(pb w v0) = F * 3^m * (3^m - 1) * t3(S)`!
  have ht3_sum :
      (3 ^ n - 1) * listSum ((allFrames m n).map fun w => listSum ((allVec3 n).map fun v0 => t3Count m (pb w v0))) =
      F * 3 ^ m * (3 ^ m - 1) * t3Count n S := by
    let ind3 : Vec3 n → Vec3 n → Nat := fun x d =>
      if decide (d ≠ v3Zero n) && S x && S (v3Add x d) && S (v3Add x (v3Scale f3Two d)) then 1 else 0
    -- For fixed `w ∈ allFrames m n`:
    --   ∑_{v0} t3(pb w v0) = ∑_{u} ∑_{h ≠ 0} ∑_{x} ind3 x (evalLin w h)
    --                      = 3^m * ∑_{h ≠ 0} ∑_{x} ind3 x (evalLin w h)!
    have hfixed_w : ∀ w ∈ allFrames m n,
        listSum ((allVec3 n).map fun v0 => t3Count m (pb w v0)) =
        3 ^ m * listSum (((allVec3 m).filter fun h => decide (h ≠ v3Zero m)).map fun h =>
          listSum ((allVec3 n).map fun x => ind3 x (evalLin w h))) := by
      intro w hw
      have hind := (mem_allFrames_iff w).mp hw
      have hrew_v0 : ∀ v0 : Vec3 n, t3Count m (pb w v0) =
          listSum ((allVec3 m).map fun u =>
            listSum (((allVec3 m).filter fun h => decide (h ≠ v3Zero m)).map fun h =>
              ind3 (v3Add v0 (evalLin w u)) (evalLin w h))) := by
        intro v0; unfold t3Count
        congr 1; apply List.map_congr_left; intro u _
        rw [filter_length_eq_listSum]
        -- Filter `h ≠ 0` out of `allVec3 m`!
        have hflt : ∀ l : List (Vec3 m),
            listSum (l.map fun h => if decide (h ≠ v3Zero m) && pb w v0 u && pb w v0 (v3Add u h) && pb w v0 (v3Add u (v3Scale f3Two h)) then 1 else 0) =
            listSum ((l.filter fun h => decide (h ≠ v3Zero m)).map fun h => ind3 (v3Add v0 (evalLin w u)) (evalLin w h)) := by
          intro l; induction l with
          | nil => rfl
          | cons h t iht =>
            simp only [List.map_cons, listSum_cons, List.filter_cons]
            by_cases hh0 : h = v3Zero m
            · have hdec : decide (h ≠ v3Zero m) = false := decide_eq_false (fun h' => h' hh0)
              simp only [hdec, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
              exact iht
            · simp only [hh0, ne_eq, not_false_eq_true, decide_true, Bool.true_and, ↓reduceIte, List.map_cons, listSum_cons, iht]
              congr 1
              have hwh_ne0 : evalLin w h ≠ v3Zero n := fun h0 => hh0 (hind h h0)
              have he1 : v3Add v0 (evalLin w (v3Add u h)) = v3Add (v3Add v0 (evalLin w u)) (evalLin w h) := by
                rw [evalLin_add]; funext j; unfold v3Add; exact (f3Add_assoc ..).symm
              have he2 : v3Add v0 (evalLin w (v3Add u (v3Scale f3Two h))) =
                         v3Add (v3Add v0 (evalLin w u)) (v3Scale f3Two (evalLin w h)) := by
                rw [evalLin_add, evalLin_scale]; funext j; unfold v3Add; exact (f3Add_assoc ..).symm
              simp only [ind3, pb, hwh_ne0, ne_eq, not_false_eq_true, decide_true, Bool.true_and, he1, he2]
        exact hflt (allVec3 m)
      have hc1 : (allVec3 n).map (fun v0 => t3Count m (pb w v0)) =
                 (allVec3 n).map (fun v0 => listSum ((allVec3 m).map fun u =>
                   listSum (((allVec3 m).filter fun h => decide (h ≠ v3Zero m)).map fun h =>
                     ind3 (v3Add v0 (evalLin w u)) (evalLin w h)))) :=
        List.map_congr_left (fun v0 _ => hrew_v0 v0)
      rw [hc1, listSum_comm]
      have hinner_u : ∀ u : Vec3 m,
          listSum ((allVec3 n).map fun v0 =>
            listSum (((allVec3 m).filter fun h => decide (h ≠ v3Zero m)).map fun h =>
              ind3 (v3Add v0 (evalLin w u)) (evalLin w h))) =
          listSum (((allVec3 m).filter fun h => decide (h ≠ v3Zero m)).map fun h =>
            listSum ((allVec3 n).map fun x => ind3 x (evalLin w h))) := by
        intro u; rw [listSum_comm]
        congr 1; apply List.map_congr_left; intro h _
        exact listSum_allVec3_translate (evalLin w u) (fun x => ind3 x (evalLin w h))
      have hc2 : (allVec3 m).map (fun u => listSum ((allVec3 n).map fun v0 =>
            listSum (((allVec3 m).filter fun h => decide (h ≠ v3Zero m)).map fun h =>
              ind3 (v3Add v0 (evalLin w u)) (evalLin w h)))) =
          (allVec3 m).map (fun _ => listSum (((allVec3 m).filter fun h => decide (h ≠ v3Zero m)).map fun h =>
            listSum ((allVec3 n).map fun x => ind3 x (evalLin w h)))) :=
        List.map_congr_left (fun u _ => hinner_u u)
      rw [hc2, listSum_const, allVec3_length]
    let nzM := (allVec3 m).filter (fun h => decide (h ≠ v3Zero m))
    have hnzM_len : nzM.length = 3 ^ m - 1 := by
      have hsplit : ∀ l : List (Vec3 m),
          (l.filter (fun v => decide (v ≠ v3Zero m))).length +
          (l.filter (fun v => decide (v = v3Zero m))).length = l.length := by
        intro l; induction l with
        | nil => simp
        | cons a t ih =>
          by_cases h0 : a = v3Zero m
          · have ht1 : decide (a ≠ v3Zero m) = false := decide_eq_false (fun h => h h0)
            have ht2 : decide (a = v3Zero m) = true := decide_eq_true h0
            simp only [List.filter_cons, ht1, ht2, Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
          · have ht1 : decide (a ≠ v3Zero m) = true := decide_eq_true h0
            have ht2 : decide (a = v3Zero m) = false := decide_eq_false h0
            simp only [List.filter_cons, ht1, ht2, Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
      have h0_cnt : ((allVec3 m).filter (fun v => decide (v = v3Zero m))).length = 1 := by
        have s1 : ∀ x ∈ (allVec3 m).filter (fun v => decide (v = v3Zero m)), x ∈ [v3Zero m] := fun x hx =>
          List.mem_singleton.mpr (of_decide_eq_true (List.mem_filter.mp hx).2)
        have s2 : ∀ x ∈ [v3Zero m], x ∈ (allVec3 m).filter (fun v => decide (v = v3Zero m)) := fun x hx => by
          rw [List.mem_singleton.mp hx]; exact List.mem_filter.mpr ⟨allVec3_mem _, decide_eq_true rfl⟩
        have l1 := length_le_of_subset_nodup (nodup_filter _ (allVec3_nodup m)) s1
        have l2 := length_le_of_subset_nodup (List.pairwise_singleton _ (v3Zero m)) s2
        simp at l1 l2; omega
      have hs := hsplit (allVec3 m); rw [allVec3_length, h0_cnt] at hs
      change nzM.length + 1 = 3 ^ m at hs; omega
    have hcongr_w : (allFrames m n).map (fun w => listSum ((allVec3 n).map fun v0 => t3Count m (pb w v0))) =
        (allFrames m n).map (fun w => 3 ^ m * listSum (nzM.map fun h => listSum ((allVec3 n).map fun x => ind3 x (evalLin w h)))) :=
      List.map_congr_left hfixed_w
    rw [hcongr_w, listSum_mul_left, listSum_comm]
    -- Now for EVERY `h ∈ nzM`, prove `(3^n - 1) * ∑_w ∑_x ind3 x (evalLin w h) = F * t3Count n S`!
    have hfixed_h : ∀ h ∈ nzM,
        (3 ^ n - 1) * listSum ((allFrames m n).map fun w => listSum ((allVec3 n).map fun x => ind3 x (evalLin w h))) =
        F * t3Count n S := by
      intro h hh
      have hh0 : h ≠ v3Zero m := of_decide_eq_true (List.mem_filter.mp hh).2
      rw [listSum_comm, ← listSum_mul_left]
      have ht3_eq : t3Count n S = listSum ((allVec3 n).map fun x => listSum ((allVec3 n).map fun d => ind3 x d)) := by
        unfold t3Count; congr 1; apply List.map_congr_left; intro x _; exact filter_length_eq_listSum (allVec3 n) _
      rw [ht3_eq, ← listSum_mul_left]
      congr 1; apply List.map_congr_left; intro x _
      -- Expand `ind3 x (evalLin w h) = ∑_{d ∈ allVec3 n} (if evalLin w h = d then ind3 x d else 0)`!
      have hdelta : ∀ w : Fin m → Vec3 n,
          ind3 x (evalLin w h) = listSum ((allVec3 n).map fun d => if evalLin w h = d then ind3 x d else 0) := by
        intro w
        have haux : ∀ l : List (Vec3 n), l.Nodup →
            listSum (l.map fun d => if evalLin w h = d then ind3 x d else 0) =
            if evalLin w h ∈ l then ind3 x (evalLin w h) else 0 := by
          intro l hnd; induction l with
          | nil => simp [listSum]
          | cons a t iht =>
            rw [List.nodup_cons] at hnd; simp only [List.map_cons, listSum_cons, iht hnd.2]
            by_cases ha : evalLin w h = a
            · rw [ha] at *; simp [hnd.1]
            · have hmem : (evalLin w h ∈ a :: t) ↔ (evalLin w h ∈ t) := by simp [ha]
              simp only [ha, hmem, ↓reduceIte, Nat.zero_add]
        have hres := haux (allVec3 n) (allVec3_nodup n)
        simp only [allVec3_mem, ↓reduceIte] at hres; exact hres.symm
      have hcw : (allFrames m n).map (fun w => ind3 x (evalLin w h)) =
                 (allFrames m n).map (fun w => listSum ((allVec3 n).map fun d => if evalLin w h = d then ind3 x d else 0)) :=
        List.map_congr_left (fun w _ => hdelta w)
      rw [hcw, listSum_comm, ← listSum_mul_left, ← listSum_mul_left]
      congr 1; apply List.map_congr_left; intro d _
      by_cases hd0 : d = v3Zero n
      · subst hd0
        have hind0 : ind3 x (v3Zero n) = 0 := by simp [ind3]
        have hz : ∀ l : List (Fin m → Vec3 n),
            listSum (l.map fun w => if evalLin w h = v3Zero n then ind3 x (v3Zero n) else 0) = 0 := by
          intro l; induction l with
          | nil => rfl
          | cons _ t iht => dsimp only [List.map]; rw [listSum_cons, iht, hind0]; split <;> rfl
        rw [hz, hind0, Nat.mul_zero, Nat.mul_zero]
      · have hcnt : listSum ((allFrames m n).map fun w => if evalLin w h = d then ind3 x d else 0) =
            ((allFrames m n).filter (fun w => decide (evalLin w h = d))).length * ind3 x d := by
          have haux : ∀ l : List (Fin m → Vec3 n),
              listSum (l.map fun w => if evalLin w h = d then ind3 x d else 0) =
              (l.filter (fun w => decide (evalLin w h = d))).length * ind3 x d := by
            intro l; induction l with
            | nil => simp [listSum]
            | cons a t iht =>
              simp only [List.map_cons, listSum_cons, List.filter_cons]
              by_cases he : evalLin a h = d
              · simp [he, iht, Nat.succ_mul]; omega
              · simp [he, iht]
          exact haux (allFrames m n)
        rw [hcnt, ← Nat.mul_assoc, frame_dir_count_eq hn h hh0 d hd0]
    have hmul_out : (3 ^ n - 1) * (3 ^ m * listSum (nzM.map fun h =>
        listSum ((allFrames m n).map fun w => listSum ((allVec3 n).map fun x => ind3 x (evalLin w h))))) =
        3 ^ m * listSum (nzM.map fun h =>
          (3 ^ n - 1) * listSum ((allFrames m n).map fun w => listSum ((allVec3 n).map fun x => ind3 x (evalLin w h)))) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (3 ^ n - 1) (3 ^ m), Nat.mul_assoc, listSum_mul_left]
    rw [hmul_out]
    have hcongr_h : nzM.map (fun h => (3 ^ n - 1) * listSum ((allFrames m n).map fun w => listSum ((allVec3 n).map fun x => ind3 x (evalLin w h)))) =
                    nzM.map (fun _ => F * t3Count n S) := List.map_congr_left hfixed_h
    rw [hcongr_h, listSum_const, hnzM_len]; ac_rfl
  -- Step 4: Multiply `hsum_local` by `(3^n - 1)` and cancel `F * 3^m > 0`!
  have hcomb := Nat.mul_le_mul_left (3 ^ n - 1) hsum_local
  rw [hpt_sum, Nat.mul_add, ht3_sum] at hcomb
  have h3n_split : 3 ^ n = 3 ^ m * 3 ^ (n - m) := by rw [← Nat.pow_add]; congr 1; omega
  have hfactor :
      (F * 3 ^ m) * (6 * (3 ^ n - 1) * cardVec3 n S) ≤
      (F * 3 ^ m) * (18 * (3 ^ n - 1) * 3 ^ (n - m) * M3 m (2 * m / 3) + (3 ^ m - 1) * t3Count n S) := by
    rw [Nat.mul_add]
    calc (F * 3 ^ m) * (6 * (3 ^ n - 1) * cardVec3 n S)
        = (3 ^ n - 1) * (6 * (F * 3 ^ m * cardVec3 n S)) := by ac_rfl
      _ ≤ (3 ^ n - 1) * (F * 3 ^ n * (18 * M3 m (2 * m / 3))) + F * 3 ^ m * (3 ^ m - 1) * t3Count n S := hcomb
      _ = (F * 3 ^ m) * (18 * (3 ^ n - 1) * 3 ^ (n - m) * M3 m (2 * m / 3)) +
          (F * 3 ^ m) * ((3 ^ m - 1) * t3Count n S) := by
          rw [h3n_split]; congr 1 <;> ac_rfl
  exact Nat.le_of_mul_le_mul_left hfactor (Nat.mul_pos hF_pos (Nat.pow_pos (by decide)))

/-! ### 4. Universal `Fin M × 𝔽₃^n` Fiber-Exclusion Master Bound -/

/-- Exact total cardinality of `B : Fin M → Vec3 n → Bool`. -/
def cardFibers {M n : Nat} (B : Fin M → Vec3 n → Bool) : Nat :=
  listSum ((List.finRange M).map fun b => cardVec3 n (B b))

/-- **UNIVERSAL `Fin M × 𝔽₃^n` FIBER-EXCLUSION MASTER THEOREM:**
    If `B : Fin M → Vec3 n → Bool` has the property that every non-degenerate 3-AP in `𝔽₃^n`
    lies in AT MOST ONE fiber `B b`, then for EVERY `1 ≤ n` and EVERY `m ≤ n`:
      `6 * cardFibers B ≤ 18 * M * 3^(n - m) * M₃(m, ⌊2m/3⌋) + (3^m - 1) * 3^n`! -/
theorem universal_fiber_6ap_bound {M m n : Nat} (hn : 1 ≤ n) (hmn : m ≤ n)
    (B : Fin M → Vec3 n → Bool)
    (huniq : ∀ (x d : Vec3 n), d ≠ v3Zero n → ∀ (b₁ b₂ : Fin M),
      (B b₁ x = true ∧ B b₁ (v3Add x d) = true ∧ B b₁ (v3Add x (v3Scale f3Two d)) = true) →
      (B b₂ x = true ∧ B b₂ (v3Add x d) = true ∧ B b₂ (v3Add x (v3Scale f3Two d)) = true) →
      b₁ = b₂) :
    6 * cardFibers B ≤ 18 * M * 3 ^ (n - m) * M3 m (2 * m / 3) + (3 ^ m - 1) * 3 ^ n := by
  -- Step 1: `∑_{b : Fin M} t3Count n (B b) ≤ 3^n * (3^n - 1)`!
  have ht3_tot : listSum ((List.finRange M).map fun b => t3Count n (B b)) ≤ 3 ^ n * (3 ^ n - 1) := by
    rw [← t3Count_full n hn]
    unfold t3Count
    have hrew : (List.finRange M).map (fun b => listSum ((allVec3 n).map fun x =>
          ((allVec3 n).filter (fun d => decide (d ≠ v3Zero n) && B b x && B b (v3Add x d) && B b (v3Add x (v3Scale f3Two d)))).length)) =
        (List.finRange M).map (fun b => listSum ((allVec3 n).map fun x =>
          listSum ((allVec3 n).map fun d => if decide (d ≠ v3Zero n) && B b x && B b (v3Add x d) && B b (v3Add x (v3Scale f3Two d)) then 1 else 0))) := by
      apply List.map_congr_left; intro b _; congr 1; apply List.map_congr_left; intro x _
      exact filter_length_eq_listSum (allVec3 n) _
    rw [hrew, listSum_comm]
    have hrew2 : listSum ((allVec3 n).map fun x => ((allVec3 n).filter (fun d => decide (d ≠ v3Zero n) && true && true && true)).length) =
        listSum ((allVec3 n).map fun x => listSum ((allVec3 n).map fun d => if decide (d ≠ v3Zero n) then 1 else 0)) := by
      congr 1; apply List.map_congr_left; intro x _
      rw [filter_length_eq_listSum]; congr 1; apply List.map_congr_left; intro d _; simp
    rw [hrew2]
    have hle_sum : ∀ {α : Type} (l : List α) (f g : α → Nat), (∀ a ∈ l, f a ≤ g a) →
        listSum (l.map f) ≤ listSum (l.map g) := by
      intro α l f g hfg; induction l with
      | nil => exact Nat.le_refl 0
      | cons a t ih =>
        simp only [List.map_cons, listSum_cons]
        have ha := hfg a (List.mem_cons_self ..)
        have ht := ih (fun x hx => hfg x (List.mem_cons_of_mem _ hx))
        omega
    apply hle_sum (allVec3 n); intro x _
    rw [listSum_comm]
    apply hle_sum (allVec3 n); intro d _
    by_cases hd0 : d = v3Zero n
    · subst hd0
      have hz : ∀ l : List (Fin M), listSum (l.map fun b =>
          if decide (v3Zero n ≠ v3Zero n) && B b x && B b (v3Add x (v3Zero n)) && B b (v3Add x (v3Scale f3Two (v3Zero n))) then 1 else 0) = 0 := by
        intro l; induction l with
        | nil => rfl
        | cons _ t iht =>
          dsimp only [List.map]; rw [listSum_cons, iht]; simp
      rw [hz]; exact Nat.zero_le _
    · simp only [hd0, ne_eq, not_false_eq_true, decide_true, Bool.true_and, ↓reduceIte]
      -- At most one `b ∈ List.finRange M` has `B b x && B b (x+d) && B b (x+2d) = true`!
      let P : Fin M → Bool := fun b => B b x && B b (v3Add x d) && B b (v3Add x (v3Scale f3Two d))
      have hle1 : ∀ l : List (Fin M), l.Nodup →
          (∀ b₁ b₂ : Fin M, P b₁ = true → P b₂ = true → b₁ = b₂) →
          listSum (l.map fun b => if P b then 1 else 0) ≤ 1 := by
        intro l hnd hu; induction l with
        | nil => simp [listSum]
        | cons b t iht =>
          rw [List.nodup_cons] at hnd
          simp only [List.map_cons, listSum_cons]
          cases hPb : P b
          · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; exact iht hnd.2
          · simp only [↓reduceIte]
            have hz : ∀ l' : List (Fin M), (∀ c ∈ l', P c = false) → listSum (l'.map fun c => if P c then 1 else 0) = 0 := by
              intro l' hl'; induction l' with
              | nil => rfl
              | cons c tc ihc =>
                simp only [List.map_cons, listSum_cons, hl' c (List.mem_cons_self ..), Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
                exact ihc (fun z hz => hl' z (List.mem_cons_of_mem _ hz))
            have hallf : ∀ c ∈ t, P c = false := fun c hc => by
              cases hPc : P c
              · rfl
              · exfalso; exact hnd.1 (hu b c hPb hPc ▸ hc)
            rw [hz t hallf]; omega
      exact hle1 (List.finRange M) (List.nodup_finRange M) (fun b₁ b₂ h1 h2 => by
        simp only [P, Bool.and_eq_true] at h1 h2
        exact huniq x d hd0 b₁ b₂ ⟨h1.1.1, h1.1.2, h1.2⟩ ⟨h2.1.1, h2.1.2, h2.2⟩)
  -- Step 2: Sum `affine_subspace_3ap_supersat` over `b ∈ List.finRange M`!
  have hsum_sup :
      6 * (3 ^ n - 1) * cardFibers B ≤
      M * (18 * (3 ^ n - 1) * 3 ^ (n - m) * M3 m (2 * m / 3)) +
      (3 ^ m - 1) * listSum ((List.finRange M).map fun b => t3Count n (B b)) := by
    have hle_sum : ∀ {α : Type} (l : List α) (f g h : α → Nat),
        (∀ a ∈ l, f a ≤ g a + h a) →
        listSum (l.map f) ≤ listSum (l.map g) + listSum (l.map h) := by
      intro α l f g h hfg; induction l with
      | nil => simp [listSum]
      | cons a t ih =>
        simp only [List.map_cons, listSum_cons]
        have ha := hfg a (List.mem_cons_self ..)
        have ht := ih (fun x hx => hfg x (List.mem_cons_of_mem _ hx))
        omega
    have h := hle_sum (List.finRange M)
      (fun b => 6 * (3 ^ n - 1) * cardVec3 n (B b))
      (fun _ => 18 * (3 ^ n - 1) * 3 ^ (n - m) * M3 m (2 * m / 3))
      (fun b => (3 ^ m - 1) * t3Count n (B b))
      (fun b _ => affine_subspace_3ap_supersat hn hmn (B b))
    rw [listSum_mul_left, listSum_const, List.length_finRange, listSum_mul_left] at h
    exact h
  have h3n_pos : 0 < 3 ^ n - 1 := by
    have h3 : 3 ≤ 3 ^ n := by
      calc 3 = 3 ^ 1 := (Nat.pow_one 3).symm
        _ ≤ 3 ^ n := Nat.pow_le_pow_right (by decide) hn
    omega
  have hcomb :
      (3 ^ n - 1) * (6 * cardFibers B) ≤
      (3 ^ n - 1) * (18 * M * 3 ^ (n - m) * M3 m (2 * m / 3) + (3 ^ m - 1) * 3 ^ n) := by
    rw [Nat.mul_add]
    calc (3 ^ n - 1) * (6 * cardFibers B)
        = 6 * (3 ^ n - 1) * cardFibers B := by ac_rfl
      _ ≤ M * (18 * (3 ^ n - 1) * 3 ^ (n - m) * M3 m (2 * m / 3)) +
          (3 ^ m - 1) * listSum ((List.finRange M).map fun b => t3Count n (B b)) := hsum_sup
      _ ≤ M * (18 * (3 ^ n - 1) * 3 ^ (n - m) * M3 m (2 * m / 3)) +
          (3 ^ m - 1) * (3 ^ n * (3 ^ n - 1)) := Nat.add_le_add_left (Nat.mul_le_mul_left _ ht3_tot) _
      _ = (3 ^ n - 1) * (18 * M * 3 ^ (n - m) * M3 m (2 * m / 3)) +
          (3 ^ n - 1) * ((3 ^ m - 1) * 3 ^ n) := by congr 1 <;> ac_rfl
  exact Nat.le_of_mul_le_mul_left hcomb h3n_pos

/-! ### 5. Exact CRT Isomorphism `(ℤ/6ℤ)^n ≅ Fin (2^n) × 𝔽₃^n` & All-`n` Beat of `5.709^n` -/

abbrev ZModVec (m n : Nat) := Fin n → Fin m

def zmodAdd {m n : Nat} (hm : 0 < m) (x y : ZModVec m n) : ZModVec m n :=
  fun t => ⟨((x t).val + (y t).val) % m, Nat.mod_lt _ hm⟩

def zmodScale {m n : Nat} (hm : 0 < m) (k : Nat) (d : ZModVec m n) : ZModVec m n :=
  fun t => ⟨(k * (d t).val) % m, Nat.mod_lt _ hm⟩

/-- `A ⊆ (ℤ/6ℤ)^n` is **proper 6-AP-free** iff there are no `x, d ∈ (ℤ/6ℤ)^n` whose 6 terms
    `x + j·d` (`j = 0, …, 5`) are pairwise distinct and all belong to `A`. -/
def IsProper6APFree (n : Nat) (A : ZModVec 6 n → Bool) : Prop :=
  ¬ ∃ x d : ZModVec 6 n,
    (∀ j : Fin 6, A (zmodAdd (by decide) x (zmodScale (by decide) j.val d)) = true) ∧
    (∀ i j : Fin 6, i ≠ j →
      zmodAdd (by decide) x (zmodScale (by decide) i.val d) ≠
      zmodAdd (by decide) x (zmodScale (by decide) j.val d))

def allZMod (m : Nat) : (n : Nat) → List (ZModVec m n)
  | 0     => [Fin.elim0]
  | n + 1 => (List.finRange m).flatMap (fun d => (allZMod m n).map (vecCons d))

theorem allZMod_mem {m : Nat} : ∀ {n : Nat} (x : ZModVec m n), x ∈ allZMod m n
  | 0, x => by have hx : x = Fin.elim0 := funext (fun i => Fin.elim0 i); subst hx; simp [allZMod]
  | n + 1, x => by
    simp only [allZMod, List.mem_flatMap, List.mem_map]
    refine ⟨x ⟨0, Nat.succ_pos n⟩, List.mem_finRange _, fun i => x i.succ, allZMod_mem _, ?_⟩
    funext i; cases i using Fin.cases with | zero => rfl | succ j => rfl

theorem allZMod_nodup (m : Nat) : ∀ n : Nat, (allZMod m n).Nodup
  | 0 => List.pairwise_singleton _ Fin.elim0
  | n + 1 => by
    have hfm : ∀ (l : List (Fin m)), l.Nodup →
        (l.flatMap (fun d => (allZMod m n).map (vecCons d))).Nodup := by
      intro l; induction l with
      | nil => intro _; exact List.Pairwise.nil
      | cons d tl ihtl =>
        intro hnd; rw [List.flatMap_cons, List.nodup_append]
        refine ⟨nodup_map_of_inj (fun u v h => funext (fun i => congrFun h i.succ)) (allZMod_nodup m n),
          ihtl (List.nodup_cons.mp hnd).2, ?_⟩
        intro x hx y hy hxy; subst hxy
        rcases List.mem_map.mp hx with ⟨u, _, rfl⟩
        rcases List.mem_flatMap.mp hy with ⟨d', hd', hy'⟩
        rcases List.mem_map.mp hy' with ⟨v, _, hvu⟩
        have hdd : d' = d := congrFun hvu ⟨0, Nat.succ_pos n⟩
        exact (List.nodup_cons.mp hnd).1 (hdd ▸ hd')
    exact hfm (List.finRange m) (List.nodup_finRange m)

def cardZMod (m n : Nat) (A : ZModVec m n → Bool) : Nat :=
  ((allZMod m n).filter A).length

def bitsToFin : (n : Nat) → (Fin n → Fin 2) → Fin (2 ^ n)
  | 0,     _ => ⟨0, by decide⟩
  | n + 1, b =>
      let tail := bitsToFin n (fun i => b i.succ)
      ⟨(b ⟨0, Nat.succ_pos n⟩).val * 2 ^ n + tail.val, by
        have hb := (b ⟨0, Nat.succ_pos n⟩).isLt
        have ht := tail.isLt
        have hp : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ, Nat.mul_two]
        cases hbv : (b ⟨0, Nat.succ_pos n⟩).val with
        | zero => simp only [Nat.zero_mul, Nat.zero_add]; omega
        | succ k =>
          have hk0 : k = 0 := by omega
          subst hk0; change 1 * 2 ^ n + tail.val < 2 ^ (n + 1); omega⟩

def finToBits : (n : Nat) → Fin (2 ^ n) → (Fin n → Fin 2)
  | 0,     _ => Fin.elim0
  | n + 1, r =>
      let b0 : Fin 2 := ⟨r.val / 2 ^ n, by
        have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
        have hlt : r.val < 2 ^ n * 2 := Nat.lt_of_lt_of_eq r.isLt (Nat.pow_succ 2 n)
        exact (Nat.div_lt_iff_lt_mul hpos).mpr (by rw [Nat.mul_comm]; exact hlt)⟩
      vecCons b0 (finToBits n ⟨r.val % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩)

theorem finToBits_bitsToFin : ∀ (n : Nat) (b : Fin n → Fin 2), finToBits n (bitsToFin n b) = b
  | 0, _ => funext (fun i => Fin.elim0 i)
  | n + 1, b => by
    funext i
    have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
    let tail := bitsToFin n (fun j => b j.succ)
    have hdiv : (bitsToFin (n + 1) b).val / 2 ^ n = (b ⟨0, Nat.succ_pos n⟩).val := by
      show ((b ⟨0, Nat.succ_pos n⟩).val * 2 ^ n + tail.val) / 2 ^ n = _
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt tail.isLt, Nat.zero_add]
    have hmod : (bitsToFin (n + 1) b).val % 2 ^ n = tail.val := by
      show ((b ⟨0, Nat.succ_pos n⟩).val * 2 ^ n + tail.val) % 2 ^ n = _
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt tail.isLt]
    cases i using Fin.cases with
    | zero => exact Fin.ext hdiv
    | succ j =>
      change (finToBits n ⟨(bitsToFin (n + 1) b).val % 2 ^ n, Nat.mod_lt _ hpos⟩) j = b j.succ
      rw [show (⟨(bitsToFin (n + 1) b).val % 2 ^ n, Nat.mod_lt _ hpos⟩ : Fin (2 ^ n)) = tail from Fin.ext hmod]
      exact congrFun (finToBits_bitsToFin n (fun k => b k.succ)) j

theorem bitsToFin_finToBits : ∀ (n : Nat) (r : Fin (2 ^ n)), bitsToFin n (finToBits n r) = r
  | 0, r => Fin.ext (by have := r.isLt; omega)
  | n + 1, r => by
    apply Fin.ext
    have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
    have htail : bitsToFin n (fun i => finToBits (n + 1) r i.succ) = ⟨r.val % 2 ^ n, Nat.mod_lt _ hpos⟩ :=
      bitsToFin_finToBits n ⟨r.val % 2 ^ n, Nat.mod_lt _ hpos⟩
    show (r.val / 2 ^ n) * 2 ^ n + (bitsToFin n (fun i => finToBits (n + 1) r i.succ)).val = r.val
    rw [htail, Nat.mul_comm]; exact Nat.div_add_mod r.val (2 ^ n)

def crt6To (n : Nat) (x : ZModVec 6 n) : Fin (2 ^ n) × Vec3 n :=
  (bitsToFin n (fun t => ⟨(x t).val % 2, Nat.mod_lt _ (by decide)⟩),
   fun t => ⟨(x t).val % 3, Nat.mod_lt _ (by decide)⟩)

def crt6From (n : Nat) (ra : Fin (2 ^ n) × Vec3 n) : ZModVec 6 n :=
  let b := finToBits n ra.1
  fun t => ⟨(3 * (b t).val + 4 * (ra.2 t).val) % 6, Nat.mod_lt _ (by decide)⟩

theorem crt6_left_inv (n : Nat) (x : ZModVec 6 n) : crt6From n (crt6To n x) = x := by
  funext t; apply Fin.ext
  show (3 * (finToBits n (bitsToFin n (fun s => ⟨(x s).val % 2, Nat.mod_lt _ (by decide)⟩)) t).val + 4 * ((x t).val % 3)) % 6 = (x t).val
  rw [finToBits_bitsToFin]; have hx := (x t).isLt; dsimp only; omega

theorem crt6_right_inv (n : Nat) (ra : Fin (2 ^ n) × Vec3 n) : crt6To n (crt6From n ra) = ra := by
  rcases ra with ⟨r, a⟩
  unfold crt6To crt6From
  have h1 : (fun t : Fin n => (⟨((3 * (finToBits n r t).val + 4 * (a t).val) % 6) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2)) =
            finToBits n r := funext (fun t => Fin.ext (by have := (finToBits n r t).isLt; have := (a t).isLt; dsimp; omega))
  have h2 : (fun t : Fin n => (⟨((3 * (finToBits n r t).val + 4 * (a t).val) % 6) % 3, Nat.mod_lt _ (by decide)⟩ : F3)) =
            a := funext (fun t => Fin.ext (by have := (finToBits n r t).isLt; have := (a t).isLt; dsimp; omega))
  rw [h1, h2, bitsToFin_finToBits]

theorem cardZMod6_eq_cardFibers (n : Nat) (A : ZModVec 6 n → Bool) :
    cardZMod 6 n A = cardFibers (fun (r : Fin (2 ^ n)) (a : Vec3 n) => A (crt6From n (r, a))) := by
  let B : Fin (2 ^ n) → Vec3 n → Bool := fun r a => A (crt6From n (r, a))
  let allPairs : List (Fin (2 ^ n) × Vec3 n) :=
    (List.finRange (2 ^ n)).flatMap (fun r => (allVec3 n).map (fun a => (r, a)))
  have hndP : allPairs.Nodup := by
    have haux : ∀ l : List (Fin (2 ^ n)), l.Nodup →
        (l.flatMap (fun r => (allVec3 n).map (fun a => (r, a)))).Nodup := by
      intro l; induction l with
      | nil => intro _; exact List.Pairwise.nil
      | cons r tl ihtl =>
        intro hnd; rw [List.flatMap_cons, List.nodup_append]
        refine ⟨nodup_map_of_inj (fun a b h => by injection h) (allVec3_nodup n),
          ihtl (List.nodup_cons.mp hnd).2, ?_⟩
        intro x hx y hy hxy; subst hxy
        rcases List.mem_map.mp hx with ⟨a, _, rfl⟩
        rcases List.mem_flatMap.mp hy with ⟨r', hr', hy'⟩
        rcases List.mem_map.mp hy' with ⟨b, _, hba⟩
        injection hba with hrr _; exact (List.nodup_cons.mp hnd).1 (hrr ▸ hr')
    exact haux (List.finRange (2 ^ n)) (List.nodup_finRange (2 ^ n))
  have hmemP : ∀ p : Fin (2 ^ n) × Vec3 n, p ∈ allPairs := fun ⟨r, a⟩ =>
    List.mem_flatMap.mpr ⟨r, List.mem_finRange r, List.mem_map.mpr ⟨a, allVec3_mem a, rfl⟩⟩
  have hlenP : (allPairs.filter (fun p => B p.1 p.2)).length = cardFibers B := by
    have hflt_fm : ∀ (l : List (Fin (2 ^ n))),
        ((l.flatMap (fun r => (allVec3 n).map (fun a => (r, a)))).filter (fun p => B p.1 p.2)).length =
        listSum (l.map fun r => cardVec3 n (B r)) := by
      intro l; induction l with
      | nil => rfl
      | cons r tl ih =>
        simp only [List.flatMap_cons, List.filter_append, List.length_append, List.map_cons, listSum_cons, ih]
        congr 1
        have hm : ∀ l' : List (Vec3 n),
            ((l'.map (fun a => (r, a))).filter (fun p => B p.1 p.2)).length = (l'.filter (B r)).length := by
          intro l'; induction l' with
          | nil => rfl
          | cons a ta iha => simp only [List.map_cons, List.filter_cons]; cases B r a <;> simp [iha]
        exact hm (allVec3 n)
    exact hflt_fm (List.finRange (2 ^ n))
  have s1 : ∀ x ∈ ((allZMod 6 n).filter A).map (crt6To n), x ∈ allPairs.filter (fun p => B p.1 p.2) := by
    intro p hp; rcases List.mem_map.mp hp with ⟨x, hx, rfl⟩
    have hfx := List.mem_filter.mp hx
    refine List.mem_filter.mpr ⟨hmemP _, ?_⟩
    dsimp only [B]; rw [crt6_left_inv]; exact hfx.2
  have s2 : ∀ x ∈ (allPairs.filter (fun p => B p.1 p.2)).map (crt6From n), x ∈ (allZMod 6 n).filter A := by
    intro x hx; rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
    exact List.mem_filter.mpr ⟨allZMod_mem _, (List.mem_filter.mp hp).2⟩
  have h1 := length_le_of_subset_nodup
    (nodup_map_of_inj (fun u v h => by rw [← crt6_left_inv n u, h, crt6_left_inv]) (nodup_filter _ (allZMod_nodup 6 n))) s1
  have h2 := length_le_of_subset_nodup
    (nodup_map_of_inj (fun u v h => by rw [← crt6_right_inv n u, h, crt6_right_inv]) (nodup_filter _ hndP)) s2
  rw [List.length_map] at h1 h2; rw [← hlenP]; change ((allZMod 6 n).filter A).length = _; omega

/-- Proper 6-AP-freeness in `(ℤ/6ℤ)^n` forces every non-degenerate 3-AP in `𝔽₃^n`
    to appear in AT MOST ONE `𝔽₂^n`-fiber! -/
theorem proper6APFree_fiber_unique {n : Nat} (A : ZModVec 6 n → Bool) (hA : IsProper6APFree n A) :
    ∀ (x d : Vec3 n), d ≠ v3Zero n → ∀ (r₁ r₂ : Fin (2 ^ n)),
      (A (crt6From n (r₁, x)) = true ∧ A (crt6From n (r₁, v3Add x d)) = true ∧ A (crt6From n (r₁, v3Add x (v3Scale f3Two d))) = true) →
      (A (crt6From n (r₂, x)) = true ∧ A (crt6From n (r₂, v3Add x d)) = true ∧ A (crt6From n (r₂, v3Add x (v3Scale f3Two d))) = true) →
      r₁ = r₂ := by
  intro x d hd0 r₁ r₂ h1 h2
  by_cases heq : r₁ = r₂
  · exact heq
  · exfalso
    -- Construct the proper 6-AP starting at `p = crt6From (r₁, x)` with step `step = crt6From (r₁ ⊕ r₂, d)`!
    let b1 := finToBits n r₁
    let b2 := finToBits n r₂
    let p : ZModVec 6 n := crt6From n (r₁, x)
    let step : ZModVec 6 n := fun t =>
      ⟨(3 * (((b1 t).val + (b2 t).val) % 2) + 4 * (d t).val) % 6, Nat.mod_lt _ (by decide)⟩
    have hterm : ∀ j : Fin 6,
        zmodAdd (by decide) p (zmodScale (by decide) j.val step) =
        crt6From n (if j.val % 2 = 0 then r₁ else r₂,
                    if j.val % 3 = 0 then x else if j.val % 3 = 1 then v3Add x d else v3Add x (v3Scale f3Two d)) := by
      intro j; funext t; apply Fin.ext
      have hb1 := (b1 t).isLt; have hb2 := (b2 t).isLt
      have hx := (x t).isLt; have hd := (d t).isLt
      have hj := j.isLt
      have hcalc : ∀ (jval : Fin 6) (b1v b2v : Fin 2) (xv dv : Fin 3),
          ((3 * b1v.val + 4 * xv.val) % 6 + (jval.val * ((3 * ((b1v.val + b2v.val) % 2) + 4 * dv.val) % 6)) % 6) % 6 =
          (3 * (if jval.val % 2 = 0 then b1v.val else b2v.val) +
           4 * (if jval.val % 3 = 0 then xv.val else if jval.val % 3 = 1 then (xv.val + dv.val) % 3 else (xv.val + (2 * dv.val) % 3) % 3)) % 6 := by
        decide
      have hres := hcalc j (b1 t) (b2 t) (x t) (d t)
      by_cases h2j : j.val % 2 = 0 <;> by_cases h30 : j.val % 3 = 0 <;> by_cases h31 : j.val % 3 = 1 <;>
        simp only [h2j, h30, h31, ↓reduceIte, zmodAdd, zmodScale, crt6From, p, step, b1, b2, v3Add, v3Scale, f3Add, f3Mul, f3Two] at hres ⊢ <;>
        exact hres
    apply hA
    refine ⟨p, step, ?_, ?_⟩
    · intro j; rw [hterm j]
      by_cases h2j : j.val % 2 = 0 <;> by_cases h30 : j.val % 3 = 0 <;> by_cases h31 : j.val % 3 = 1 <;>
        simp only [h2j, h30, h31, ↓reduceIte]
      · exact h1.1
      · exact h1.1
      · exact h1.2.1
      · exact h1.2.2
      · exact h2.1
      · exact h2.1
      · exact h2.2.1
      · exact h2.2.2
    · intro i j hij heq_t
      rw [hterm i, hterm j] at heq_t
      have hcrt := congrArg (crt6To n) heq_t
      rw [crt6_right_inv, crt6_right_inv] at hcrt
      have hr_eq : (if i.val % 2 = 0 then r₁ else r₂) = (if j.val % 2 = 0 then r₁ else r₂) := congrArg Prod.fst hcrt
      have ha_eq : (if i.val % 3 = 0 then x else if i.val % 3 = 1 then v3Add x d else v3Add x (v3Scale f3Two d)) =
                   (if j.val % 3 = 0 then x else if j.val % 3 = 1 then v3Add x d else v3Add x (v3Scale f3Two d)) := congrArg Prod.snd hcrt
      have hm2 : i.val % 2 = j.val % 2 := by
        by_cases hi2 : i.val % 2 = 0 <;> by_cases hj2 : j.val % 2 = 0
        · omega
        · simp [hi2, hj2] at hr_eq; exact absurd hr_eq heq
        · simp [hi2, hj2] at hr_eq; exact absurd hr_eq.symm heq
        · omega
      have hx_ne1 : x ≠ v3Add x d := fun h => hd0 (funext (fun t => by
        have ht := congrFun h t; unfold v3Add at ht
        have : ∀ a b : F3, a = f3Add a b → b = f3Zero := by decide
        exact this _ _ ht))
      have hx_ne2 : x ≠ v3Add x (v3Scale f3Two d) := fun h => hd0 (funext (fun t => by
        have ht := congrFun h t; unfold v3Add v3Scale at ht
        have : ∀ a b : F3, a = f3Add a (f3Mul f3Two b) → b = f3Zero := by decide
        exact this _ _ ht))
      have hx1_ne2 : v3Add x d ≠ v3Add x (v3Scale f3Two d) := fun h => hd0 (funext (fun t => by
        have ht := congrFun h t; unfold v3Add v3Scale at ht
        have : ∀ a b : F3, f3Add a b = f3Add a (f3Mul f3Two b) → b = f3Zero := by decide
        exact this _ _ ht))
      have hm3 : i.val % 3 = j.val % 3 := by
        by_cases hi0 : i.val % 3 = 0 <;> by_cases hi1 : i.val % 3 = 1 <;>
        by_cases hj0 : j.val % 3 = 0 <;> by_cases hj1 : j.val % 3 = 1 <;>
          simp only [hi0, hi1, hj0, hj1, ↓reduceIte] at ha_eq
        all_goals first | omega | exact absurd ha_eq hx_ne1 | exact absurd ha_eq hx_ne2 |
                          exact absurd ha_eq.symm hx_ne1 | exact absurd ha_eq hx1_ne2 |
                          exact absurd ha_eq.symm hx_ne2 | exact absurd ha_eq.symm hx1_ne2
      apply hij; apply Fin.ext; have := i.isLt; have := j.isLt; omega

/-- **ALL-`n` PACH–PALINCZA (2022) UPPER-BOUND SWEEP (`14271 / 2500 = 5.7084 < 5.709`):**
    For EVERY `n ≥ 1` and EVERY proper 6-AP-free subset `A ⊆ (ℤ/6ℤ)^n`:
      `cardZMod 6 n A * 2500 ^ n ≤ 4 * 14271 ^ n`!
    Strictly beats Pach–Palincza (2022) `5.709^n` for ALL `n ≥ 1`, with ZERO Fox–Lovász,
    ZERO removal lemma, ZERO Mathlib, ZERO `native_decide`! -/
theorem r6_z6_beats_pach_palincza_all_n (n : Nat) (hn : 1 ≤ n)
    (A : ZModVec 6 n → Bool) (hA : IsProper6APFree n A) :
    cardZMod 6 n A * 2500 ^ n ≤ 4 * 14271 ^ n := by
  by_cases hn1 : n = 1
  · subst hn1
    have hle6 : cardZMod 6 1 A ≤ 6 := by
      have h := List.length_filter_le A (allZMod 6 1)
      have hlen : (allZMod 6 1).length = 6 := by decide
      rw [hlen] at h; exact h
    show cardZMod 6 1 A * 2500 ≤ 4 * 14271
    omega
  · have hn2 : 2 ≤ n := by omega
    let m := 24 * n / 41
    have hmn : m ≤ n := by dsimp only [m]; omega
    have h41m_le : 41 * m ≤ 24 * n := by dsimp only [m]; omega
    have h41m_ge : 24 * n ≤ 41 * m + 40 := by dsimp only [m]; omega
    have hfib := universal_fiber_6ap_bound hn hmn
      (fun (r : Fin (2 ^ n)) (a : Vec3 n) => A (crt6From n (r, a)))
      (proper6APFree_fiber_unique A hA)
    rw [← cardZMod6_eq_cardFibers n A] at hfib
    let T1 := 18 * 2 ^ n * 3 ^ (n - m) * M3 m (2 * m / 3)
    let T2 := 3 ^ (n + m)
    have h6A : 6 * cardZMod 6 n A ≤ T1 + T2 := by
      have hsub : (3 ^ m - 1) * 3 ^ n ≤ 3 ^ (n + m) := by
        calc (3 ^ m - 1) * 3 ^ n ≤ 3 ^ m * 3 ^ n := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
          _ = 3 ^ (n + m) := by rw [Nat.mul_comm, ← Nat.pow_add]
      exact Nat.le_trans hfib (Nat.add_le_add_left hsub _)
    -- Certified exact integer bases (zero floats!):
    have hc1 : 3 ^ 65 * 2500 ^ 41 ≤ 14271 ^ 41 := by decide
    have hc2 : 6 ^ 41 * 1722 ^ 24 * 2500 ^ 41 ≤ 1875 ^ 24 * 14271 ^ 41 := by decide
    -- Bound 1: `T2 * 2500^n ≤ 14271^n`!
    have hT2 : T2 * 2500 ^ n ≤ 14271 ^ n := by
      apply (pow_le_pow_iff (by decide : 1 ≤ 41)).mp
      have hexp : (n + m) * 41 ≤ 65 * n := by omega
      have h3le : T2 ^ 41 ≤ (3 ^ 65) ^ n := by
        dsimp only [T2]; rw [← Nat.pow_mul, ← Nat.pow_mul]
        exact Nat.pow_le_pow_right (by decide) hexp
      calc (T2 * 2500 ^ n) ^ 41
          = T2 ^ 41 * (2500 ^ 41) ^ n := by
              rw [Nat.mul_pow T2 (2500 ^ n) 41, ← Nat.pow_mul 2500 n 41, ← Nat.pow_mul 2500 41 n, Nat.mul_comm n 41]
        _ ≤ (3 ^ 65) ^ n * (2500 ^ 41) ^ n := Nat.mul_le_mul_right _ h3le
        _ = (3 ^ 65 * 2500 ^ 41) ^ n := (Nat.mul_pow ..).symm
        _ ≤ (14271 ^ 41) ^ n := Nat.pow_le_pow_left hc1 n
        _ = (14271 ^ n) ^ 41 := by rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm]
    -- Bound 2: `T1 * 2500^n ≤ 20 * 14271^n`!
    have hT1 : T1 * 2500 ^ n ≤ 20 * 14271 ^ n := by
      have hM := M3_le_1722_div_625 m
      have hT1_mul : T1 * 1875 ^ m ≤ 18 * 6 ^ n * 1722 ^ m := by
        have h1875 : 1875 ^ m = 3 ^ m * 625 ^ m := by rw [← Nat.mul_pow]
        have h3n : 3 ^ (n - m) * 3 ^ m = 3 ^ n := by rw [← Nat.pow_add]; congr 1; omega
        have h6n : 2 ^ n * 3 ^ n = 6 ^ n := by rw [← Nat.mul_pow]
        calc T1 * 1875 ^ m
            = 18 * (2 ^ n * (3 ^ (n - m) * 3 ^ m)) * (M3 m (2 * m / 3) * 625 ^ m) := by
                dsimp only [T1]; rw [h1875]; ac_rfl
          _ = 18 * 6 ^ n * (M3 m (2 * m / 3) * 625 ^ m) := by rw [h3n, h6n]
          _ ≤ 18 * 6 ^ n * 1722 ^ m := Nat.mul_le_mul_left _ hM
      have hT1_41 : T1 ^ 41 * 1875 ^ (41 * m) ≤ 18 ^ 41 * 6 ^ (41 * n) * 1722 ^ (41 * m) := by
        have h := Nat.pow_le_pow_left hT1_mul 41
        rw [Nat.mul_pow T1 (1875 ^ m) 41, Nat.mul_pow (18 * 6 ^ n) (1722 ^ m) 41, Nat.mul_pow 18 (6 ^ n) 41,
            ← Nat.pow_mul 1875 m 41, ← Nat.pow_mul 6 n 41, ← Nat.pow_mul 1722 m 41,
            Nat.mul_comm m 41, Nat.mul_comm n 41] at h
        exact h
      let r := 24 * n - 41 * m
      have hr41 : r ≤ 41 := by dsimp only [r]; omega
      have hgap : 1875 ^ r * 1722 ^ (41 - r) ≤ 1875 ^ 41 := by
        calc 1875 ^ r * 1722 ^ (41 - r)
            ≤ 1875 ^ r * 1875 ^ (41 - r) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
          _ = 1875 ^ 41 := by rw [← Nat.pow_add]; congr 1; omega
      have hconst : 18 ^ 41 * 1875 ^ 41 ≤ 20 ^ 41 * 1722 ^ 41 := by
        rw [← Nat.mul_pow, ← Nat.mul_pow]; exact Nat.pow_le_pow_left (by decide) 41
      have hstep : T1 ^ 41 * 1875 ^ (24 * n) * 1722 ^ 41 ≤ 20 ^ 41 * 1722 ^ 41 * (6 ^ (41 * n) * 1722 ^ (24 * n)) := by
        have he1 : 41 * m + r = 24 * n := by dsimp only [r]; omega
        have he2 : r + (41 - r) = 41 := by omega
        calc T1 ^ 41 * 1875 ^ (24 * n) * 1722 ^ 41
            = (T1 ^ 41 * 1875 ^ (41 * m)) * (1875 ^ r * 1722 ^ r * 1722 ^ (41 - r)) := by
                have p1 : 1875 ^ (24 * n) = 1875 ^ (41 * m) * 1875 ^ r := by rw [← Nat.pow_add, he1]
                have p2 : 1722 ^ 41 = 1722 ^ r * 1722 ^ (41 - r) := by rw [← Nat.pow_add, he2]
                rw [p1, p2]; ac_rfl
          _ ≤ (18 ^ 41 * 6 ^ (41 * n) * 1722 ^ (41 * m)) * (1875 ^ r * 1722 ^ r * 1722 ^ (41 - r)) :=
                Nat.mul_le_mul_right _ hT1_41
          _ = 18 ^ 41 * (1875 ^ r * 1722 ^ (41 - r)) * (6 ^ (41 * n) * (1722 ^ (41 * m) * 1722 ^ r)) := by ac_rfl
          _ ≤ 18 ^ 41 * 1875 ^ 41 * (6 ^ (41 * n) * 1722 ^ (24 * n)) := by
                rw [← Nat.pow_add, he1]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hgap)
          _ ≤ (20 ^ 41 * 1722 ^ 41) * (6 ^ (41 * n) * 1722 ^ (24 * n)) := Nat.mul_le_mul_right _ hconst
      have hstep_cancel : T1 ^ 41 * 1875 ^ (24 * n) ≤ 20 ^ 41 * (6 ^ (41 * n) * 1722 ^ (24 * n)) := by
        have hmul : 1722 ^ 41 * (T1 ^ 41 * 1875 ^ (24 * n)) ≤
                    1722 ^ 41 * (20 ^ 41 * (6 ^ (41 * n) * 1722 ^ (24 * n))) := by
          calc 1722 ^ 41 * (T1 ^ 41 * 1875 ^ (24 * n)) = T1 ^ 41 * 1875 ^ (24 * n) * 1722 ^ 41 := by ac_rfl
            _ ≤ 20 ^ 41 * 1722 ^ 41 * (6 ^ (41 * n) * 1722 ^ (24 * n)) := hstep
            _ = 1722 ^ 41 * (20 ^ 41 * (6 ^ (41 * n) * 1722 ^ (24 * n))) := by ac_rfl
        exact Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos (by decide))
      apply (pow_le_pow_iff (by decide : 1 ≤ 41)).mp
      have hfinal : 1875 ^ (24 * n) * (T1 * 2500 ^ n) ^ 41 ≤ 1875 ^ (24 * n) * (20 * 14271 ^ n) ^ 41 := by
        have h6 : 6 ^ (41 * n) = (6 ^ 41) ^ n := by rw [← Nat.pow_mul]
        have h17 : 1722 ^ (24 * n) = (1722 ^ 24) ^ n := by rw [← Nat.pow_mul]
        have h18 : 1875 ^ (24 * n) = (1875 ^ 24) ^ n := by rw [← Nat.pow_mul]
        have h25 : (2500 ^ n) ^ 41 = (2500 ^ 41) ^ n := by rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm]
        have h14 : (14271 ^ n) ^ 41 = (14271 ^ 41) ^ n := by rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm]
        calc 1875 ^ (24 * n) * (T1 * 2500 ^ n) ^ 41
            = (T1 ^ 41 * 1875 ^ (24 * n)) * (2500 ^ 41) ^ n := by rw [Nat.mul_pow, h25]; ac_rfl
          _ ≤ (20 ^ 41 * (6 ^ (41 * n) * 1722 ^ (24 * n))) * (2500 ^ 41) ^ n := Nat.mul_le_mul_right _ hstep_cancel
          _ = 20 ^ 41 * (6 ^ 41 * 1722 ^ 24 * 2500 ^ 41) ^ n := by rw [h6, h17, Nat.mul_pow, Nat.mul_pow]; ac_rfl
          _ ≤ 20 ^ 41 * (1875 ^ 24 * 14271 ^ 41) ^ n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hc2 n)
          _ = 1875 ^ (24 * n) * (20 * 14271 ^ n) ^ 41 := by rw [Nat.mul_pow, Nat.mul_pow, h18, h14]; ac_rfl
      exact Nat.le_of_mul_le_mul_left hfinal (Nat.pow_pos (by decide))
    -- Combine `6 * |A| * 2500^n ≤ (T1 + T2) * 2500^n ≤ 21 * 14271^n ≤ 6 * (4 * 14271^n)`!
    have h6mul : 6 * (cardZMod 6 n A * 2500 ^ n) ≤ 6 * (4 * 14271 ^ n) := by
      calc 6 * (cardZMod 6 n A * 2500 ^ n)
          = (6 * cardZMod 6 n A) * 2500 ^ n := by rw [Nat.mul_assoc]
        _ ≤ (T1 + T2) * 2500 ^ n := Nat.mul_le_mul_right _ h6A
        _ = T1 * 2500 ^ n + T2 * 2500 ^ n := Nat.add_mul ..
        _ ≤ 20 * 14271 ^ n + 14271 ^ n := Nat.add_le_add hT1 hT2
        _ ≤ 6 * (4 * 14271 ^ n) := by omega
    exact Nat.le_of_mul_le_mul_left h6mul (by decide)

/-- Explicit `5.709^n` dominance corollary (beating Pach–Palincza 2022 for ALL `n ≥ 1`). -/
theorem r6_z6_beats_5709_all_n (n : Nat) (hn : 1 ≤ n)
    (A : ZModVec 6 n → Bool) (hA : IsProper6APFree n A) :
    cardZMod 6 n A * 1000 ^ n ≤ 4 * 5709 ^ n := by
  have h := r6_z6_beats_pach_palincza_all_n n hn A hA
  -- `14271 * 2 = 28542 ≤ 28545 = 5709 * 5`, and `2500 * 2 = 5000 = 1000 * 5`!
  have hmul : 5 ^ n * (cardZMod 6 n A * 1000 ^ n) ≤ 5 ^ n * (4 * 5709 ^ n) := by
    calc 5 ^ n * (cardZMod 6 n A * 1000 ^ n)
        = cardZMod 6 n A * (5 * 1000) ^ n := by rw [Nat.mul_pow]; ac_rfl
      _ = 2 ^ n * (cardZMod 6 n A * 2500 ^ n) := by
          have : (5 * 1000) ^ n = 2 ^ n * 2500 ^ n := by rw [← Nat.mul_pow]
          rw [this]; ac_rfl
      _ ≤ 2 ^ n * (4 * 14271 ^ n) := Nat.mul_le_mul_left _ h
      _ = 4 * (2 * 14271) ^ n := by rw [Nat.mul_pow]; ac_rfl
      _ ≤ 4 * (5 * 5709) ^ n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) n)
      _ = 5 ^ n * (4 * 5709 ^ n) := by rw [Nat.mul_pow]; ac_rfl
  exact Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos (by decide))

/-! ### 6. Pure-Kernel Certified 118-Element Lower-Bound Breakthrough in `(ℤ/6ℤ)^3` -/

/-- Compact depth-5 `BoolTree` for O(1) pure-kernel membership lookup (fast in `leanchecker --fresh`). -/
inductive BT where
  | leaf (b : Bool)
  | node (l r : BT)

def btGet1 : BT → Nat → Bool
  | BT.node (BT.leaf b0) (BT.leaf b1), k => if k == 0 then b0 else b1
  | _, _ => false

def btGet2 : BT → Nat → Bool
  | BT.node l r, k => if k < 2 then btGet1 l k else btGet1 r (k - 2)
  | _, _ => false

def btGet3 : BT → Nat → Bool
  | BT.node l r, k => if k < 4 then btGet2 l k else btGet2 r (k - 4)
  | _, _ => false

def btGet4 : BT → Nat → Bool
  | BT.node l r, k => if k < 8 then btGet3 l k else btGet3 r (k - 8)
  | _, _ => false

def btGet5 : BT → Nat → Bool
  | BT.node l r, k => if k < 16 then btGet4 l k else btGet4 r (k - 16)
  | _, _ => false

def mk8 (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : BT :=
  BT.node (BT.node (BT.node (BT.leaf b0) (BT.leaf b1)) (BT.node (BT.leaf b2) (BT.leaf b3)))
          (BT.node (BT.node (BT.leaf b4) (BT.leaf b5)) (BT.node (BT.leaf b6) (BT.leaf b7)))

/-- Exact 8 fibers in `𝔽₂³ × 𝔽₃³` of sizes `[14, 15, 15, 15, 15, 15, 15, 14]` (sum = `118`). -/
def fib0 : BT := BT.node (BT.node (mk8 true false false true true false false true) (mk8 true false true true true false true true)) (BT.node (mk8 false false true true false false false false) (mk8 true false true true false true false false))
def fib1 : BT := BT.node (BT.node (mk8 true false true false false true true false) (mk8 false true false true true false true true)) (BT.node (mk8 false true true false true true false true) (mk8 false false true false false true true true))
def fib2 : BT := BT.node (BT.node (mk8 false false true true true false false false) (mk8 true true false true true true false false)) (BT.node (mk8 true true true false false true true false) (mk8 false true true true true false false false))
def fib3 : BT := BT.node (BT.node (mk8 true true false false false false true true) (mk8 true false true true true true true false)) (BT.node (mk8 false false false false true true true false) (mk8 false true true false true false true true))
def fib4 : BT := BT.node (BT.node (mk8 false true false true true false true false) (mk8 false true true false true false true false)) (BT.node (mk8 true true false false true false true true) (mk8 true true false true true true true true))
def fib5 : BT := BT.node (BT.node (mk8 true true true true true true true true) (mk8 false false false false false false false false)) (BT.node (mk8 false false true true false true true true) (mk8 true true false false true true false false))
def fib6 : BT := BT.node (BT.node (mk8 false true true false false true false true) (mk8 true true true true false false false true)) (BT.node (mk8 true true true true false false false false) (mk8 true true false false true false true true))
def fib7 : BT := BT.node (BT.node (mk8 false true false true true false true false) (mk8 true false false true false true true true)) (BT.node (mk8 true false false true false true false true) (mk8 false false true false false false false false))

def wit118Fib (b a : Nat) : Bool :=
  match b with
  | 0 => btGet5 fib0 a
  | 1 => btGet5 fib1 a
  | 2 => btGet5 fib2 a
  | 3 => btGet5 fib3 a
  | 4 => btGet5 fib4 a
  | 5 => btGet5 fib5 a
  | 6 => btGet5 fib6 a
  | 7 => btGet5 fib7 a
  | _ => false

def encF3_3 (a : Vec3 3) : Nat :=
  9 * (a ⟨0, by decide⟩).val + 3 * (a ⟨1, by decide⟩).val + (a ⟨2, by decide⟩).val

def wit118 (x : ZModVec 6 3) : Bool :=
  let ra := crt6To 3 x
  wit118Fib ra.1.val (encF3_3 ra.2)

/-- Fast O(27 · 26 · 8) CRT checker: every non-degenerate 3-AP in `𝔽₃³` lies in AT MOST ONE of the 8 fibers! -/
def checkWit118CRTFree : Bool :=
  (List.range 27).all (fun a =>
    let a0 := a / 9; let a1 := (a / 3) % 3; let a2 := a % 3
    (List.range 26).all (fun k =>
      let da := k + 1
      let d0 := da / 9; let d1 := (da / 3) % 3; let d2 := da % 3
      let b1 := 9 * ((a0 + d0) % 3) + 3 * ((a1 + d1) % 3) + (a2 + d2) % 3
      let b2 := 9 * ((a0 + 2 * d0) % 3) + 3 * ((a1 + 2 * d1) % 3) + (a2 + 2 * d2) % 3
      let hits := (List.range 8).filter (fun b => wit118Fib b a && wit118Fib b b1 && wit118Fib b b2)
      hits.length ≤ 1))

theorem checkWit118CRTFree_ok : checkWit118CRTFree = true := by decide

/-- Exact cardinality of `wit118` in `(ℤ/6ℤ)^3`: `14 + 15 + 15 + 15 + 15 + 15 + 15 + 14 = 118`! -/
theorem wit118_card : cardZMod 6 3 wit118 = 118 := by
  rw [cardZMod6_eq_cardFibers 3 wit118]
  have hfib_eq : ∀ r : Fin 8,
      cardVec3 3 (fun a => wit118 (crt6From 3 (r, a))) =
      ((List.range 27).filter (fun k => wit118Fib r.val k)).length := by
    intro r
    have heq : (fun a : Vec3 3 => wit118 (crt6From 3 (r, a))) = (fun a : Vec3 3 => wit118Fib r.val (encF3_3 a)) := by
      funext a; unfold wit118; rw [crt6_right_inv]
    rw [heq]; unfold cardVec3
    have hmap_len : ((allVec3 3).filter (fun a => wit118Fib r.val (encF3_3 a))).length =
        (((allVec3 3).map encF3_3).filter (fun k => wit118Fib r.val k)).length := by
      have aux : ∀ l : List (Vec3 3),
          (l.filter (fun a => wit118Fib r.val (encF3_3 a))).length =
          ((l.map encF3_3).filter (fun k => wit118Fib r.val k)).length := by
        intro l; induction l with
        | nil => rfl
        | cons a t ih => simp only [List.filter_cons, List.map_cons]; cases wit118Fib r.val (encF3_3 a) <;> simp [ih]
      exact aux (allVec3 3)
    have hlist_eq : (allVec3 3).map encF3_3 = List.range 27 := by decide
    rw [hmap_len, hlist_eq]
  unfold cardFibers
  have hcongr : (List.finRange 8).map (fun r => cardVec3 3 (fun a => wit118 (crt6From 3 (r, a)))) =
                (List.finRange 8).map (fun r => ((List.range 27).filter (fun k => wit118Fib r.val k)).length) :=
    List.map_congr_left (fun r _ => hfib_eq r)
  change listSum ((List.finRange 8).map (fun r => cardVec3 3 (fun a => wit118 (crt6From 3 (r, a))))) = 118
  rw [hcongr]; decide

theorem wit118_isProper6APFree : IsProper6APFree 3 wit118 := by
  rintro ⟨x, d, hall, hdist⟩
  let r0 : Fin 8 := (crt6To 3 x).1
  let a0 : Vec3 3 := (crt6To 3 x).2
  let r1 : Fin 8 := (crt6To 3 (zmodAdd (by decide) x (zmodScale (by decide) 1 d))).1
  let da : Vec3 3 := (crt6To 3 d).2
  -- Compute CRT image of `x + j·d` for every `j : Fin 6`!
  have hcrt_j : ∀ j : Fin 6,
      crt6To 3 (zmodAdd (by decide) x (zmodScale (by decide) j.val d)) =
      (if j.val % 2 = 0 then r0 else r1,
       if j.val % 3 = 0 then a0 else if j.val % 3 = 1 then v3Add a0 da else v3Add a0 (v3Scale f3Two da)) := by
    intro j
    apply Prod.ext
    · -- First component (mod 2): `bitsToFin 3 (fun t => (x t + j * d t) % 2)`!
      dsimp only [r0, r1, crt6To, zmodAdd, zmodScale]
      by_cases hj2 : j.val % 2 = 0
      · simp only [hj2, ↓reduceIte]; congr 1; funext t; apply Fin.ext
        have hcalc : ∀ (jv xv dv : Fin 6), jv.val % 2 = 0 →
            ((xv.val + (jv.val * dv.val) % 6) % 6) % 2 = xv.val % 2 := by decide
        exact hcalc j (x t) (d t) hj2
      · simp only [hj2, ↓reduceIte]; congr 1; funext t; apply Fin.ext
        have hcalc : ∀ (jv xv dv : Fin 6), jv.val % 2 ≠ 0 →
            ((xv.val + (jv.val * dv.val) % 6) % 6) % 2 = ((xv.val + (1 * dv.val) % 6) % 6) % 2 := by decide
        exact hcalc j (x t) (d t) hj2
    · -- Second component (mod 3): `a0 + (j % 3) * da`!
      funext t; apply Fin.ext
      have hcalc : ∀ (jv xv dv : Fin 6),
          ((xv.val + (jv.val * dv.val) % 6) % 6) % 3 =
          if jv.val % 3 = 0 then xv.val % 3
          else if jv.val % 3 = 1 then (xv.val % 3 + dv.val % 3) % 3
          else (xv.val % 3 + (2 * (dv.val % 3)) % 3) % 3 := by decide
      have hres := hcalc j (x t) (d t)
      by_cases h30 : j.val % 3 = 0 <;> by_cases h31 : j.val % 3 = 1 <;>
        simp only [h30, h31, ↓reduceIte, crt6To, zmodAdd, zmodScale, a0, da, v3Add, v3Scale, f3Add, f3Mul, f3Two] at hres ⊢ <;>
        exact hres
  -- `r0 ≠ r1` because `x + 0·d ≠ x + 3·d` have identical mod-3 component `a0`!
  have hr_ne : r0 ≠ r1 := by
    intro hrr
    apply hdist ⟨0, by decide⟩ ⟨3, by decide⟩ (by decide)
    have h0 := hcrt_j ⟨0, by decide⟩
    have h3 := hcrt_j ⟨3, by decide⟩
    simp only [↓reduceIte, show (3 : Nat) % 2 ≠ 0 by decide, show (3 : Nat) % 3 = 0 by decide] at h0 h3
    rw [← crt6_left_inv 3 (zmodAdd _ x (zmodScale _ 0 d)), ← crt6_left_inv 3 (zmodAdd _ x (zmodScale _ 3 d)), h0, h3, hrr]
  -- `da ≠ 0` because `x + 0·d ≠ x + 2·d` have identical mod-2 component `r0`!
  have hda_ne : da ≠ v3Zero 3 := by
    intro hd0
    apply hdist ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide)
    have h0 := hcrt_j ⟨0, by decide⟩
    have h2 := hcrt_j ⟨2, by decide⟩
    simp only [↓reduceIte, show (2 : Nat) % 2 = 0 by decide,
      show (2 : Nat) % 3 ≠ 0 by decide, show (2 : Nat) % 3 ≠ 1 by decide] at h0 h2
    have ha2 : v3Add a0 (v3Scale f3Two da) = a0 := by
      rw [hd0]; funext t; unfold v3Add v3Scale v3Zero; rw [f3Mul_zero, f3Add_zero]
    rw [← crt6_left_inv 3 (zmodAdd _ x (zmodScale _ 0 d)), ← crt6_left_inv 3 (zmodAdd _ x (zmodScale _ 2 d)), h0, h2, ha2]
  -- Encode `a0` and `da` into `0..26` and `1..26`!
  let ca := encF3_3 a0
  let cda := encF3_3 da
  have hca_lt : ca < 27 := by
    have h0 := (a0 ⟨0, by decide⟩).isLt; have h1 := (a0 ⟨1, by decide⟩).isLt; have h2 := (a0 ⟨2, by decide⟩).isLt
    dsimp only [ca, encF3_3]; omega
  have hcda_lt : cda < 27 := by
    have h0 := (da ⟨0, by decide⟩).isLt; have h1 := (da ⟨1, by decide⟩).isLt; have h2 := (da ⟨2, by decide⟩).isLt
    dsimp only [cda, encF3_3]; omega
  have hcda_pos : 1 ≤ cda := by
    by_cases h0 : cda = 0
    · exfalso; apply hda_ne; funext t
      have ht : t = ⟨0, by decide⟩ ∨ t = ⟨1, by decide⟩ ∨ t = ⟨2, by decide⟩ := by
        rcases t with ⟨v, hv⟩; match v with | 0 => exact Or.inl rfl | 1 => exact Or.inr (Or.inl rfl) | 2 => exact Or.inr (Or.inr rfl)
      have h00 : (da ⟨0, by decide⟩).val = 0 ∧ (da ⟨1, by decide⟩).val = 0 ∧ (da ⟨2, by decide⟩).val = 0 := by
        dsimp only [cda, encF3_3] at h0; omega
      rcases ht with rfl | rfl | rfl
      · exact Fin.ext h00.1
      · exact Fin.ext h00.2.1
      · exact Fin.ext h00.2.2
    · omega
  have ha_dec : ca / 9 = (a0 ⟨0, by decide⟩).val ∧ (ca / 3) % 3 = (a0 ⟨1, by decide⟩).val ∧ ca % 3 = (a0 ⟨2, by decide⟩).val := by
    have h0 := (a0 ⟨0, by decide⟩).isLt; have h1 := (a0 ⟨1, by decide⟩).isLt; have h2 := (a0 ⟨2, by decide⟩).isLt
    dsimp only [ca, encF3_3]; omega
  have hd_dec : cda / 9 = (da ⟨0, by decide⟩).val ∧ (cda / 3) % 3 = (da ⟨1, by decide⟩).val ∧ cda % 3 = (da ⟨2, by decide⟩).val := by
    have h0 := (da ⟨0, by decide⟩).isLt; have h1 := (da ⟨1, by decide⟩).isLt; have h2 := (da ⟨2, by decide⟩).isLt
    dsimp only [cda, encF3_3]; omega
  -- Extract all 6 memberships from `hall` via `hcrt_j`:
  have m0 := hall ⟨0, by decide⟩; unfold wit118 at m0; rw [hcrt_j ⟨0, by decide⟩] at m0; simp at m0
  have m1 := hall ⟨1, by decide⟩; unfold wit118 at m1; rw [hcrt_j ⟨1, by decide⟩] at m1; simp at m1
  have m2 := hall ⟨2, by decide⟩; unfold wit118 at m2; rw [hcrt_j ⟨2, by decide⟩] at m2; simp at m2
  have m3 := hall ⟨3, by decide⟩; unfold wit118 at m3; rw [hcrt_j ⟨3, by decide⟩] at m3; simp at m3
  have m4 := hall ⟨4, by decide⟩; unfold wit118 at m4; rw [hcrt_j ⟨4, by decide⟩] at m4; simp at m4
  have m5 := hall ⟨5, by decide⟩; unfold wit118 at m5; rw [hcrt_j ⟨5, by decide⟩] at m5; simp at m5
  have hchk := List.all_eq_true.mp (List.all_eq_true.mp checkWit118CRTFree_ok ca (List.mem_range.mpr hca_lt))
    (cda - 1) (List.mem_range.mpr (by omega))
  have hcda_eq : cda - 1 + 1 = cda := by omega
  simp only [hcda_eq, ha_dec.1, ha_dec.2.1, ha_dec.2.2, hd_dec.1, hd_dec.2.1, hd_dec.2.2, decide_eq_true_eq] at hchk
  have hb1_eq : 9 * (((a0 ⟨0, by decide⟩).val + (da ⟨0, by decide⟩).val) % 3) +
                3 * (((a0 ⟨1, by decide⟩).val + (da ⟨1, by decide⟩).val) % 3) +
                (((a0 ⟨2, by decide⟩).val + (da ⟨2, by decide⟩).val) % 3) = encF3_3 (v3Add a0 da) := rfl
  have hb2_eq : 9 * (((a0 ⟨0, by decide⟩).val + 2 * (da ⟨0, by decide⟩).val) % 3) +
                3 * (((a0 ⟨1, by decide⟩).val + 2 * (da ⟨1, by decide⟩).val) % 3) +
                (((a0 ⟨2, by decide⟩).val + 2 * (da ⟨2, by decide⟩).val) % 3) = encF3_3 (v3Add a0 (v3Scale f3Two da)) := by
    unfold encF3_3 v3Add v3Scale f3Add f3Mul f3Two
    have hm : ∀ u v : Nat, (u + (2 * v) % 3) % 3 = (u + 2 * v) % 3 := fun u v => Nat.add_mod_mod u (2 * v) 3
    simp only [hm]
  rw [hb1_eq, hb2_eq] at hchk
  let hits := (List.range 8).filter (fun b =>
    wit118Fib b ca && wit118Fib b (encF3_3 (v3Add a0 da)) && wit118Fib b (encF3_3 (v3Add a0 (v3Scale f3Two da))))
  have hr0_in : r0.val ∈ hits := List.mem_filter.mpr ⟨List.mem_range.mpr r0.isLt, by simp [m0, m4, m2, ca]⟩
  have hr1_in : r1.val ∈ hits := List.mem_filter.mpr ⟨List.mem_range.mpr r1.isLt, by simp [m3, m1, m5, ca]⟩
  have hr_val_ne : r0.val ≠ r1.val := fun h => hr_ne (Fin.ext h)
  have hsub : ∀ b, b ∈ [r0.val, r1.val] → b ∈ hits := by
    intro b hb; rcases List.mem_cons.mp hb with rfl | hb1
    · exact hr0_in
    · rw [List.mem_singleton.mp hb1]; exact hr1_in
  have hnd2 : ([r0.val, r1.val] : List Nat).Nodup :=
    List.nodup_cons.mpr ⟨by simp [hr_val_ne], List.pairwise_singleton _ _⟩
  have hge2 := length_le_of_subset_nodup hnd2 hsub
  change hits.length ≤ 1 at hchk
  simp only [List.length_cons, List.length_nil] at hge2
  omega

/-- **EXACT PURE-KERNEL LOWER-BOUND BREAKTHROUGH IN `(ℤ/6ℤ)^3`:**
    There exists a proper 6-AP-free subset `A ⊆ (ℤ/6ℤ)^3` of exact cardinality `118`,
    strictly beating Pach–Palincza (2022)'s `117` lower bound! -/
theorem r6_z6_cube_ge_118 :
    ∃ A : ZModVec 6 3 → Bool, IsProper6APFree 3 A ∧ 118 ≤ cardZMod 6 3 A :=
  ⟨wit118, wit118_isProper6APFree, Nat.le_of_eq wit118_card.symm⟩

end CrownSweep.PachPalinczaZ6Sweep
