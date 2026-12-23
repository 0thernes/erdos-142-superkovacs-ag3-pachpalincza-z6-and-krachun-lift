/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648).
Independent Researcher, Spokane, Washington, USA.

Pillar 4 — All-Integer Composite Krachun + Naslund `K₁₇` Furstenberg–Sárközy Lift:
  1. Generalized **Squarefree-Modulus Acyclic Non-Square DAG `m`-adic Lifting Engine**
     (`sqfree_ranked_block_lemma` + `sqfree_block_card`) extending Krachun's prime-only
     `p`-adic ranked-block engine (`arXiv:2608.01325`, Aug 2026) to arbitrary squarefree
     composite moduli `m` (`∀ s, m ∣ s * s → m ∣ s`).
  2. Universal `k`-modulus pairwise-coprime CRT bijection (`crt_block_card_eq`) + Archimedean
     top-digit rank-sum gluing (`composite_glued_set_square_diff_free`).
  3. Machine-checked certification of Naslund's 17-point `(5, 43) = 215` acyclic non-square
     DAG `K₁₇` combined with the 9 coprime Paley primes `{3, 7, 11, 19, 23, 31, 59, 71, 103}`
     (replacing prime `43` with composite `215 = 5 · 43`, pushing the end-to-end asymptotic
     exponent to `0.7532989... > 0.7531 > 0.75279646` Krachun 10-prime limit `> 3/4` Ruzsa 1984!).
  4. **ALL-INTEGER (`∀ N ≥ N₀`) UNCONDITIONAL THEOREM** (`sarkozy_all_N_beats_krachun_07531`):
       `∃ N₀ : Nat, ∀ N ≥ N₀, ∃ A : Nat → Bool,`
       `  SquareDiffFree N A ∧`
       `  N ^ 7531 < (countRange A N) ^ 10000 ∧`
       `  N ^ 753  < (countRange A N) ^ 1000  ∧`
       `  N ^ 3    < (countRange A N) ^ 4`!
  Zero Mathlib, zero `Real`, zero `native_decide`, zero `sorry`, standard Lean 4 axioms only!
-/
import CrownSweep.Core

namespace CrownSweep.SarkozyCompositeLift

open CrownSweep.Core

/-! ### 1. Pure-`Nat` Range Counting, Bézout Identity & Squarefree Moduli -/

def sumRangeNat (f : Nat → Nat) : Nat → Nat
  | 0     => 0
  | n + 1 => sumRangeNat f n + f n

def countRange (A : Nat → Bool) : Nat → Nat
  | 0     => 0
  | n + 1 => countRange A n + (if A n = true then 1 else 0)

theorem countRange_eq_sumRangeNat (A : Nat → Bool) (n : Nat) :
    countRange A n = sumRangeNat (fun i => if A i = true then 1 else 0) n := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [countRange, sumRangeNat, ih]

theorem sumRangeNat_congr {f g : Nat → Nat} {n : Nat} (h : ∀ i, i < n → f i = g i) :
    sumRangeNat f n = sumRangeNat g n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRangeNat, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem countRange_congr {A B : Nat → Bool} {n : Nat} (h : ∀ i, i < n → A i = B i) :
    countRange A n = countRange B n := by
  rw [countRange_eq_sumRangeNat, countRange_eq_sumRangeNat]
  exact sumRangeNat_congr (fun i hi => by rw [h i hi])

theorem sumRangeNat_zero (n : Nat) : sumRangeNat (fun _ => 0) n = 0 := by
  induction n with | zero => rfl | succ k ih => simp [sumRangeNat, ih]

theorem sumRangeNat_const (c n : Nat) : sumRangeNat (fun _ => c) n = n * c := by
  induction n with | zero => simp [sumRangeNat] | succ k ih => simp [sumRangeNat, ih, Nat.succ_mul]

theorem sumRangeNat_mul_right (f : Nat → Nat) (c n : Nat) :
    sumRangeNat (fun i => f i * c) n = sumRangeNat f n * c := by
  induction n with | zero => simp [sumRangeNat] | succ k ih => simp [sumRangeNat, ih, Nat.add_mul]

theorem sumRangeNat_add_split (G : Nat → Nat) (m n : Nat) :
    sumRangeNat G (m + n) = sumRangeNat G m + sumRangeNat (fun r => G (m + r)) n := by
  induction n with
  | zero => simp [sumRangeNat]
  | succ r ih => change sumRangeNat G ((m + r) + 1) = _; simp only [sumRangeNat, ih]; omega

theorem sumRangeNat_mul_split (G : Nat → Nat) (a b : Nat) :
    sumRangeNat G (a * b) = sumRangeNat (fun q => sumRangeNat (fun r => G (q * b + r)) b) a := by
  induction a with
  | zero => simp [sumRangeNat]
  | succ k ih => rw [Nat.succ_mul, sumRangeNat_add_split, ih]; rfl

theorem sumRangeNat_swap (G : Nat → Nat → Nat) (a b : Nat) :
    sumRangeNat (fun i => sumRangeNat (fun j => G i j) b) a =
    sumRangeNat (fun j => sumRangeNat (fun i => G i j) a) b := by
  induction a with
  | zero => simp [sumRangeNat, sumRangeNat_zero]
  | succ k ih =>
    simp only [sumRangeNat, ih]
    have hadd : ∀ (u v : Nat → Nat) (n : Nat),
        sumRangeNat (fun j => u j + v j) n = sumRangeNat u n + sumRangeNat v n := by
      intro u v n; induction n with | zero => rfl | succ r ihr => simp only [sumRangeNat, ihr]; omega
    exact (hadd _ _ b).symm

theorem sumRangeNat_eq_of_bij {n : Nat} (f g : Nat → Nat) (fwd inv : Nat → Nat)
    (hfwd : ∀ x, x < n → fwd x < n) (hinv : ∀ y, y < n → inv y < n)
    (hLR : ∀ x, x < n → inv (fwd x) = x) (hRL : ∀ y, y < n → fwd (inv y) = y)
    (heq : ∀ x, x < n → f x = g (fwd x)) :
    sumRangeNat f n = sumRangeNat g n := by
  have h1 : sumRangeNat f n = sumRangeNat (fun x => sumRangeNat (fun y => if fwd x = y then g y else 0) n) n := by
    apply sumRangeNat_congr; intro x hx
    have hdel : ∀ m, (fwd x < m → sumRangeNat (fun y => if fwd x = y then g y else 0) m = g (fwd x)) ∧
                     (m ≤ fwd x → sumRangeNat (fun y => if fwd x = y then g y else 0) m = 0) := by
      intro m; induction m with
      | zero => exact ⟨fun h => by omega, fun _ => rfl⟩
      | succ k ih =>
        constructor
        · intro hlt; simp only [sumRangeNat]
          by_cases hk : fwd x = k
          · rw [ih.2 (by omega), Nat.zero_add]; simp [hk]
          · rw [ih.1 (by omega)]; simp [hk]
        · intro hle; simp only [sumRangeNat]
          have hne : fwd x ≠ k := by omega
          rw [ih.2 (by omega)]; simp [hne]
    rw [heq x hx, (hdel n).1 (hfwd x hx)]
  rw [h1, sumRangeNat_swap]
  apply sumRangeNat_congr; intro y hy
  have hdel2 : ∀ m, m ≤ n →
      (inv y < m → sumRangeNat (fun x => if fwd x = y then g y else 0) m = g y) ∧
      (m ≤ inv y → sumRangeNat (fun x => if fwd x = y then g y else 0) m = 0) := by
    intro m hm; induction m with
    | zero => exact ⟨fun h => by omega, fun _ => rfl⟩
    | succ k ih =>
      have hkn : k < n := by omega
      have hiff : fwd k = y ↔ k = inv y := ⟨fun h => by rw [← h, hLR k hkn], fun h => by rw [h, hRL y hy]⟩
      constructor
      · intro hlt; simp only [sumRangeNat]
        by_cases hk : k = inv y
        · have hp : fwd k = y := hiff.mpr hk
          rw [(ih (by omega)).2 (by omega), Nat.zero_add]; simp [hp]
        · have hn : fwd k ≠ y := fun h => hk (hiff.mp h)
          rw [(ih (by omega)).1 (by omega)]; simp [hn]
      · intro hle; simp only [sumRangeNat]
        have hn : fwd k ≠ y := fun h => by have := hiff.mp h; omega
        rw [(ih (by omega)).2 (by omega)]; simp [hn]
  exact (hdel2 n (Nat.le_refl n)).1 (hinv y hy)

/-- Exact Bézout identity in `Int` via strong induction on `b` (constructive). -/
theorem int_bezout (a b : Nat) :
    ∃ x y : Int, (Nat.gcd a b : Int) = x * (a : Int) + y * (b : Int) := by
  suffices h : ∀ b a : Nat, ∃ x y : Int, (Nat.gcd a b : Int) = x * (a : Int) + y * (b : Int) from h b a
  intro b
  induction b using Nat.strongRecOn with
  | ind b ih =>
    intro a
    by_cases h0 : b = 0
    · subst h0; refine ⟨1, 0, ?_⟩; simp [Nat.gcd_zero_right]
    · have hlt : a % b < b := Nat.mod_lt a (Nat.pos_of_ne_zero h0)
      obtain ⟨x1, y1, hxy⟩ := ih (a % b) hlt b
      have hgcd : Nat.gcd a b = Nat.gcd b (a % b) := by rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
      have hdiv : ((a % b : Nat) : Int) = (a : Int) - ((a / b : Nat) : Int) * (b : Int) := by
        have h := Nat.div_add_mod a b
        have hint : ((b * (a / b) + a % b : Nat) : Int) = (a : Int) := by rw [h]
        rw [Int.natCast_add, Int.natCast_mul] at hint
        have hc : (b : Int) * ((a / b : Nat) : Int) = ((a / b : Nat) : Int) * (b : Int) := Int.mul_comm _ _
        omega
      refine ⟨y1, x1 - y1 * ((a / b : Nat) : Int), ?_⟩
      rw [hgcd, hxy, hdiv, Int.mul_sub, Int.sub_mul]
      have e1 : y1 * (((a / b : Nat) : Int) * (b : Int)) = y1 * ((a / b : Nat) : Int) * (b : Int) := by ac_rfl
      omega

theorem dvd_of_gcd_one_dvd_mul {m a b : Nat} (hg : Nat.gcd m a = 1) (hd : m ∣ a * b) : m ∣ b := by
  obtain ⟨x, y, hxy⟩ := int_bezout m a
  rw [hg, Int.natCast_one] at hxy
  obtain ⟨k, hk⟩ := hd
  have hbk : (b : Int) = (m : Int) * (x * (b : Int) + y * (k : Int)) := by
    have hk' : (a : Int) * (b : Int) = (m : Int) * (k : Int) := by
      have := congrArg (fun n : Nat => (n : Int)) hk
      simpa only [Int.natCast_mul] using this
    calc (b : Int) = 1 * (b : Int) := (Int.one_mul _).symm
      _ = (x * (m : Int) + y * (a : Int)) * (b : Int) := by rw [← hxy]
      _ = x * (m : Int) * (b : Int) + y * ((a : Int) * (b : Int)) := by
          rw [Int.add_mul, Int.mul_assoc y (a : Int) (b : Int)]
      _ = x * (m : Int) * (b : Int) + y * ((m : Int) * (k : Int)) := by rw [hk']
      _ = (m : Int) * (x * (b : Int) + y * (k : Int)) := by rw [Int.mul_add]; congr 1 <;> ac_rfl
  exact Int.ofNat_dvd.mp ⟨x * (b : Int) + y * (k : Int), hbk⟩

theorem coprime_mul_of_coprime {a b c : Nat} (hab : Nat.gcd a b = 1) (hac : Nat.gcd a c = 1) :
    Nat.gcd a (b * c) = 1 := by
  obtain ⟨x1, y1, h1⟩ := int_bezout a b
  obtain ⟨x2, y2, h2⟩ := int_bezout a c
  rw [hab, Int.natCast_one] at h1; rw [hac, Int.natCast_one] at h2
  let d := Nat.gcd a (b * c)
  obtain ⟨ka, hka⟩ := Int.ofNat_dvd.mpr (Nat.gcd_dvd_left a (b * c))
  obtain ⟨kbc, hkbc⟩ := Int.ofNat_dvd.mpr (Nat.gcd_dvd_right a (b * c))
  rw [Int.natCast_mul] at hkbc
  have h1mul : (1 : Int) = (x1 * (a : Int) + y1 * (b : Int)) * (x2 * (a : Int) + y2 * (c : Int)) := by
    rw [← h1, ← h2]; rfl
  have hd1 : (d : Int) ∣ (1 : Int) := by
    refine ⟨(x1 * (x2 * (a : Int)) + x1 * (y2 * (c : Int)) + y1 * (b : Int) * x2) * ka + y1 * y2 * kbc, ?_⟩
    rw [h1mul]
    have hexp : (x1 * (a : Int) + y1 * (b : Int)) * (x2 * (a : Int) + y2 * (c : Int)) =
        (x1 * (x2 * (a : Int)) + x1 * (y2 * (c : Int)) + y1 * (b : Int) * x2) * (a : Int) +
        y1 * y2 * ((b : Int) * (c : Int)) := by
      simp only [Int.add_mul, Int.mul_add]
      have t1 : x1 * (a : Int) * (x2 * (a : Int)) = x1 * (x2 * (a : Int)) * (a : Int) := by ac_rfl
      have t2 : x1 * (a : Int) * (y2 * (c : Int)) = x1 * (y2 * (c : Int)) * (a : Int) := by ac_rfl
      have t3 : y1 * (b : Int) * (x2 * (a : Int)) = y1 * (b : Int) * x2 * (a : Int) := by ac_rfl
      have t4 : y1 * (b : Int) * (y2 * (c : Int)) = y1 * y2 * ((b : Int) * (c : Int)) := by ac_rfl
      omega
    rw [hexp, hka, hkbc, Int.mul_add]; congr 1 <;> ac_rfl
  exact Nat.eq_one_of_dvd_one (Int.ofNat_dvd.mp hd1)

theorem coprime_pow_left {a b : Nat} (k : Nat) (hab : Nat.gcd a b = 1) : Nat.gcd (a ^ k) b = 1 := by
  induction k with
  | zero => simp
  | succ r ih => rw [Nat.pow_succ, Nat.gcd_comm]; exact coprime_mul_of_coprime (by rwa [Nat.gcd_comm]) (by rwa [Nat.gcd_comm])

theorem coprime_pow_both {a b : Nat} (k1 k2 : Nat) (hab : Nat.gcd a b = 1) : Nat.gcd (a ^ k1) (b ^ k2) = 1 := by
  rw [Nat.gcd_comm]; exact coprime_pow_left k2 (by rw [Nat.gcd_comm]; exact coprime_pow_left k1 hab)

/-- A modulus `m ≥ 2` is **squarefree** (`IsSquarefreeMod m`) iff `∀ s, m ∣ s * s → m ∣ s`. -/
def IsSquarefreeMod (m : Nat) : Prop :=
  2 ≤ m ∧ ∀ s : Nat, m ∣ s * s → m ∣ s

theorem isSquarefreeMod_of_prime {p : Nat} (hp : IsPrime p) : IsSquarefreeMod p := by
  refine ⟨hp.1, fun s hd => ?_⟩
  have hgcd := hp.2 (Nat.gcd p s) (Nat.gcd_dvd_left p s)
  rcases hgcd with h1 | hpeq
  · exact dvd_of_gcd_one_dvd_mul h1 hd
  · rw [← hpeq]; exact Nat.gcd_dvd_right p s

theorem isSquarefreeMod_mul_coprime {a b : Nat} (ha : IsSquarefreeMod a) (hb : IsSquarefreeMod b)
    (hcop : Nat.gcd a b = 1) : IsSquarefreeMod (a * b) := by
  refine ⟨by have := ha.1; have := hb.1; exact Nat.le_trans ha.1 (Nat.le_mul_of_pos_right a (by omega)), fun s hd => ?_⟩
  have hda : a ∣ s := ha.2 s (Nat.dvd_trans ⟨b, rfl⟩ hd)
  have hdb : b ∣ s := hb.2 s (Nat.dvd_trans ⟨a, Nat.mul_comm _ _⟩ hd)
  obtain ⟨k, rfl⟩ := hda
  have hkb : b ∣ k := dvd_of_gcd_one_dvd_mul (by rwa [Nat.gcd_comm]) hdb
  obtain ⟨r, rfl⟩ := hkb
  exact ⟨r, by ac_rfl⟩

theorem isPrime_of_check (p : Nat) (hp : 2 ≤ p)
    (hchk : (List.range p).all (fun d => decide (d ≤ 1 ∨ p % d ≠ 0)) = true) :
    IsPrime p := by
  refine ⟨hp, fun d hd => ?_⟩
  have hle : d ≤ p := Nat.le_of_dvd (by omega) hd
  by_cases h1 : d = 1
  · exact Or.inl h1
  · by_cases hpeq : d = p
    · exact Or.inr hpeq
    · exfalso
      by_cases h0 : d = 0
      · subst h0; obtain ⟨k, hk⟩ := hd; simp at hk; omega
      · have hmem := List.all_eq_true.mp hchk d (List.mem_range.mpr (by omega))
        rcases of_decide_eq_true hmem with hle1 | hne
        · omega
        · exact hne (Nat.mod_eq_zero_of_dvd hd)

/-! ### 2. Generalized Squarefree-Modulus Acyclic Non-Square DAG Chains & `m`-adic Lifting -/

/-- A non-square chain `C` mod `m`: every forward difference `C[j] - C[i]` (`i < j`)
    is NOT a square mod `m` (in particular, all entries are distinct `< m`). -/
def IsNonSquareChain (m : Nat) (C : List Nat) : Prop :=
  2 ≤ m ∧
  (∀ x ∈ C, x < m) ∧
  (∀ i j, i < j → j < C.length → ∀ y, y < m → (C.getD i 0 + y * y) % m ≠ C.getD j 0)

/-- Fast half-range checker for prime or small moduli: `(m - y)^2 ≡ y^2 (mod m)`, so only `y ≤ m/2` is needed! -/
def checkNonSquareChainHalf (m : Nat) (C : List Nat) : Bool :=
  decide (2 ≤ m) &&
  C.all (fun x => decide (x < m)) &&
  (List.range C.length).all (fun i =>
    (List.range C.length).all (fun j =>
      if i < j then
        (List.range (m / 2 + 1)).all (fun y => decide ((C.getD i 0 + y * y) % m != C.getD j 0))
      else true))

private theorem sub_sq_mod (m y : Nat) (hy : y ≤ m) :
    ((m - y) * (m - y)) % m = (y * y) % m := by
  have h1' : (((m - y) * (m - y) : Nat) : Int) % (m : Int) = ((y * y : Nat) : Int) % (m : Int) := by
    have hyI : ((m - y : Nat) : Int) = (m : Int) - (y : Int) := by omega
    rw [Int.natCast_mul, Int.natCast_mul, hyI]
    have h2 : (m : Int) * (2 * (y : Int)) = (m : Int) * (y : Int) + (m : Int) * (y : Int) := by
      rw [Int.two_mul, Int.mul_add]
    have hexp : ((m : Int) - (y : Int)) * ((m : Int) - (y : Int)) =
                (y : Int) * (y : Int) + (m : Int) * ((m : Int) - 2 * (y : Int)) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_comm (y : Int) (m : Int), h2]
      omega
    rw [hexp, Int.add_mul_emod_self_left]
  rw [← Int.natCast_emod, ← Int.natCast_emod] at h1'
  exact Int.ofNat.inj h1'

theorem checkNonSquareChainHalf_sound (m : Nat) (C : List Nat) (h : checkNonSquareChainHalf m C = true) :
    IsNonSquareChain m C := by
  unfold checkNonSquareChainHalf at h
  have h12 := (Bool.and_eq_true _ _).mp h
  have h1 := (Bool.and_eq_true _ _).mp h12.1
  refine ⟨of_decide_eq_true h1.1, fun x hx => of_decide_eq_true (List.all_eq_true.mp h1.2 x hx), ?_⟩
  intro i j hij hj y hy
  have hi_rng := List.all_eq_true.mp h12.2 i (List.mem_range.mpr (by omega))
  have hj_rng := List.all_eq_true.mp hi_rng j (List.mem_range.mpr hj)
  simp only [hij, ↓reduceIte] at hj_rng
  by_cases hyh : y ≤ m / 2
  · have hy_rng := List.all_eq_true.mp hj_rng y (List.mem_range.mpr (by omega))
    have hne := of_decide_eq_true hy_rng
    exact fun heq => by rw [heq] at hne; simp at hne
  · let y' := m - y
    have hy'_lt : y' < m / 2 + 1 := by dsimp only [y']; omega
    have hy_rng := List.all_eq_true.mp hj_rng y' (List.mem_range.mpr hy'_lt)
    have hne := of_decide_eq_true hy_rng
    have hsq_eq : (y' * y') % m = (y * y) % m := sub_sq_mod m y (by omega)
    have hmod_eq : (C.getD i 0 + y * y) % m = (C.getD i 0 + y' * y') % m := by
      rw [Nat.add_mod, ← hsq_eq, ← Nat.add_mod]
    rw [hmod_eq]
    exact fun heq => by rw [heq] at hne; simp at hne

/-- Ultra-fast factored checker for `m = p * q` (e.g. `215 = 5 * 43`):
    every forward pair `(i < j)` is a non-square mod `p` OR a non-square mod `q`! -/
def checkNonSquareChainFactored (p q : Nat) (C : List Nat) : Bool :=
  decide (2 ≤ p * q) &&
  C.all (fun x => decide (x < p * q)) &&
  (List.range C.length).all (fun i =>
    (List.range C.length).all (fun j =>
      if i < j then
        (List.range (p / 2 + 1)).all (fun y => decide ((C.getD i 0 + y * y) % p != C.getD j 0 % p)) ||
        (List.range (q / 2 + 1)).all (fun y => decide ((C.getD i 0 + y * y) % q != C.getD j 0 % q))
      else true))

theorem checkNonSquareChainFactored_sound (p q : Nat) (hp : 0 < p) (hq : 0 < q) (C : List Nat)
    (h : checkNonSquareChainFactored p q C = true) :
    IsNonSquareChain (p * q) C := by
  unfold checkNonSquareChainFactored at h
  have h12 := (Bool.and_eq_true _ _).mp h
  have h1 := (Bool.and_eq_true _ _).mp h12.1
  refine ⟨of_decide_eq_true h1.1, fun x hx => of_decide_eq_true (List.all_eq_true.mp h1.2 x hx), ?_⟩
  intro i j hij hj y _ hcong
  have hi_rng := List.all_eq_true.mp h12.2 i (List.mem_range.mpr (by omega))
  have hj_rng := List.all_eq_true.mp hi_rng j (List.mem_range.mpr hj)
  simp only [hij, ↓reduceIte, Bool.or_eq_true] at hj_rng
  have hmod_kill : ∀ (r : Nat), 0 < r → r ∣ (p * q) →
      (List.range (r / 2 + 1)).all (fun t => decide ((C.getD i 0 + t * t) % r != C.getD j 0 % r)) = true →
      False := by
    intro r hr hdvd hall
    have hcr : (C.getD i 0 + (y % r) * (y % r)) % r = C.getD j 0 % r := by
      have hc := congrArg (· % r) hcong
      rw [Nat.mod_mod_of_dvd _ hdvd] at hc
      rw [Nat.add_mod, Nat.mul_mod (y % r), Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
      exact hc
    let z := y % r
    have hz_lt : z < r := Nat.mod_lt y hr
    by_cases hzh : z ≤ r / 2
    · have ht := of_decide_eq_true (List.all_eq_true.mp hall z (List.mem_range.mpr (by omega)))
      rw [hcr] at ht; simp at ht
    · let z' := r - z
      have hz'_lt : z' < r / 2 + 1 := by dsimp only [z']; omega
      have ht := of_decide_eq_true (List.all_eq_true.mp hall z' (List.mem_range.mpr hz'_lt))
      have hsq : (z' * z') % r = (z * z) % r := sub_sq_mod r z (by omega)
      have hcr' : (C.getD i 0 + z' * z') % r = C.getD j 0 % r := by
        rw [Nat.add_mod, hsq, ← Nat.add_mod]; exact hcr
      rw [hcr'] at ht; simp at ht
  rcases hj_rng with hp_all | hq_all
  · exact hmod_kill p hp ⟨q, rfl⟩ hp_all
  · exact hmod_kill q hq ⟨p, Nat.mul_comm p q⟩ hq_all

def chainIdx (x : Nat) : List Nat → Nat
  | [] => 0
  | y :: ys => if y == x then 0 else chainIdx x ys + 1

theorem chainIdx_spec {x : Nat} {C : List Nat} (hx : x ∈ C) :
    chainIdx x C < C.length ∧ C.getD (chainIdx x C) 0 = x := by
  induction C with
  | nil => cases hx
  | cons y ys ih =>
    simp only [chainIdx, List.length_cons]
    by_cases heq : y = x
    · subst heq; simp
    · have hne : (y == x) = false := beq_false_of_ne heq
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      rcases List.mem_cons.mp hx with rfl | htail
      · exact (heq rfl).elim
      · obtain ⟨h1, h2⟩ := ih htail; exact ⟨by omega, h2⟩

/-- Constructive strict rank drop along any non-square chain `C` mod `m`! -/
theorem nonSquare_chain_rank_drop {m : Nat} {C : List Nat} (hC : IsNonSquareChain m C)
    {a b s : Nat} (ha : a ∈ C) (hb : b ∈ C) (hne : a ≠ b)
    (hsq : (a + s * s) % m = b) :
    chainIdx b C < chainIdx a C := by
  obtain ⟨hia_lt, hia_get⟩ := chainIdx_spec ha
  obtain ⟨hib_lt, hib_get⟩ := chainIdx_spec hb
  by_cases hlt : chainIdx b C < chainIdx a C
  · exact hlt
  · exfalso
    by_cases heq : chainIdx a C = chainIdx b C
    · rw [← hia_get, ← hib_get, heq] at hne; exact hne rfl
    · have hlt' : chainIdx a C < chainIdx b C := by omega
      have hm_pos : 0 < m := by have := hC.1; omega
      have hy := hC.2.2 (chainIdx a C) (chainIdx b C) hlt' hib_lt (s % m) (Nat.mod_lt s hm_pos)
      rw [hia_get, hib_get] at hy
      have hmod : (a + s % m * (s % m)) % m = (a + s * s) % m := by
        rw [Nat.add_mod, Nat.mul_mod (s % m), Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
      rw [hmod] at hy; exact hy hsq

def inMadicBlock (m : Nat) (C : List Nat) : Nat → Nat → Bool
  | 0, x => decide (x = 0)
  | e + 1, x => decide (x < m ^ (2 * (e + 1))) && C.contains (x % m) && inMadicBlock m C e (x / (m * m))

def madicRank (m : Nat) (C : List Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | e + 1, x => chainIdx (x % m) C * C.length ^ e + madicRank m C e (x / (m * m))

theorem madicRank_lt (m : Nat) (C : List Nat) (e x : Nat) (hx : inMadicBlock m C e x = true) :
    madicRank m C e x < C.length ^ e := by
  induction e generalizing x with
  | zero => simp [madicRank]
  | succ k ih =>
    simp only [inMadicBlock] at hx
    have h12 := (Bool.and_eq_true _ _).mp hx
    have h1 := (Bool.and_eq_true _ _).mp h12.1
    have hidx := (chainIdx_spec (List.contains_iff_mem.mp h1.2)).1
    have hrec := ih (x / (m * m)) h12.2
    simp only [madicRank, Nat.pow_succ, Nat.mul_comm (C.length ^ k) C.length]
    have hmul : (chainIdx (x % m) C + 1) * C.length ^ k ≤ C.length * C.length ^ k :=
      Nat.mul_le_mul_right _ hidx
    rw [Nat.add_mul, Nat.one_mul] at hmul; omega

/-- **GENERALIZED SQUAREFREE-MODULUS `m`-ADIC RANKED-BLOCK LIFTING LEMMA:**
    Works for EVERY squarefree modulus `m` (both primes `p` AND squarefree composites like `215 = 5 · 43`!)! -/
theorem sqfree_ranked_block_lemma {m : Nat} {C : List Nat}
    (hm : IsSquarefreeMod m) (hC : IsNonSquareChain m C) (e : Nat) :
    ∀ x y s, inMadicBlock m C e x = true → inMadicBlock m C e y = true →
      (x + s * s) % m ^ (2 * e) = y % m ^ (2 * e) →
      x ≠ y →
      madicRank m C e y < madicRank m C e x := by
  have hm_pos : 0 < m := by have := hm.1; omega
  have hm2_pos : 0 < m * m := Nat.mul_pos hm_pos hm_pos
  induction e with
  | zero =>
    intro x y _ hx hy _ hne
    simp only [inMadicBlock, decide_eq_true_eq] at hx hy; omega
  | succ k ih =>
    intro x y s hx hy hcong hne
    simp only [inMadicBlock] at hx hy
    have hx12 := (Bool.and_eq_true _ _).mp hx
    have hx1 := (Bool.and_eq_true _ _).mp hx12.1
    have hy12 := (Bool.and_eq_true _ _).mp hy
    have hy1 := (Bool.and_eq_true _ _).mp hy12.1
    have hx_mem : x % m ∈ C := List.contains_iff_mem.mp hx1.2
    have hy_mem : y % m ∈ C := List.contains_iff_mem.mp hy1.2
    have hpow_split : m ^ (2 * (k + 1)) = (m * m) * m ^ (2 * k) := by
      have : 2 * (k + 1) = 2 + 2 * k := by omega
      rw [this, Nat.pow_add, Nat.pow_two]
    have hpow_m : m ∣ m ^ (2 * (k + 1)) := ⟨m * m ^ (2 * k), by rw [hpow_split]; ac_rfl⟩
    have hpow_m2 : (m * m) ∣ m ^ (2 * (k + 1)) := ⟨m ^ (2 * k), hpow_split⟩
    have hmod_m : (x + s * s) % m = y % m := by
      have h1 := congrArg (· % m) hcong
      rwa [Nat.mod_mod_of_dvd _ hpow_m, Nat.mod_mod_of_dvd _ hpow_m] at h1
    by_cases hmod_eq : x % m = y % m
    · have hs_dvd_sq : m ∣ s * s := by
        apply Nat.dvd_of_mod_eq_zero
        have h1 : (x % m + (s * s) % m) % m = y % m := by rwa [← Nat.add_mod]
        rw [hmod_eq] at h1
        have hylt := Nat.mod_lt y hm_pos
        have hslt := Nat.mod_lt (s * s) hm_pos
        by_cases hsum : y % m + (s * s) % m < m
        · rw [Nat.mod_eq_of_lt hsum] at h1; omega
        · have hsub : (y % m + (s * s) % m) % m = y % m + (s * s) % m - m := by
            have e1 : y % m + (s * s) % m = (y % m + (s * s) % m - m) + m := by omega
            calc (y % m + (s * s) % m) % m = ((y % m + (s * s) % m - m) + m) % m := by rw [← e1]
              _ = (y % m + (s * s) % m - m) % m := Nat.add_mod_right _ _
              _ = y % m + (s * s) % m - m := Nat.mod_eq_of_lt (by omega)
          rw [hsub] at h1; omega
      obtain ⟨s', rfl⟩ := hm.2 s hs_dvd_sq
      have hmod_m2 : x % (m * m) = y % (m * m) := by
        have h1 := congrArg (· % (m * m)) hcong
        rw [Nat.mod_mod_of_dvd _ hpow_m2, Nat.mod_mod_of_dvd _ hpow_m2] at h1
        have hsq_m2 : m * s' * (m * s') = (m * m) * (s' * s') := by ac_rfl
        rw [hsq_m2, Nat.add_mul_mod_self_left] at h1; exact h1
      have hdiv_ne : x / (m * m) ≠ y / (m * m) := by
        intro heq; have ex := Nat.div_add_mod x (m * m); have ey := Nat.div_add_mod y (m * m)
        rw [heq, hmod_m2] at ex; omega
      have hdiv_cong : (x / (m * m) + s' * s') % m ^ (2 * k) = (y / (m * m)) % m ^ (2 * k) := by
        have h1 : (x + m * s' * (m * s')) / (m * m) % m ^ (2 * k) = (y / (m * m)) % m ^ (2 * k) := by
          have hd := congrArg (· / (m * m)) hcong
          rw [hpow_split, Nat.mul_comm (m * m), Nat.mod_mul_left_div_self, Nat.mod_mul_left_div_self] at hd
          exact hd
        have hsq_m2 : m * s' * (m * s') = (m * m) * (s' * s') := by ac_rfl
        rw [hsq_m2, Nat.add_mul_div_left _ _ hm2_pos] at h1; exact h1
      have hdrop := ih (x / (m * m)) (y / (m * m)) s' hx12.2 hy12.2 hdiv_cong hdiv_ne
      simp only [madicRank, hmod_eq]; omega
    · have hmod_m' : (x % m + s * s) % m = y % m := by rwa [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hidx_drop := nonSquare_chain_rank_drop hC hx_mem hy_mem hmod_eq hmod_m'
      have hrec_lt := madicRank_lt m C k (y / (m * m)) hy12.2
      simp only [madicRank]
      have hmul : (chainIdx (y % m) C + 1) * C.length ^ k ≤ chainIdx (x % m) C * C.length ^ k :=
        Nat.mul_le_mul_right _ hidx_drop
      rw [Nat.add_mul, Nat.one_mul] at hmul; omega

theorem sqfree_block_card (m : Nat) (C : List Nat) (hC : IsNonSquareChain m C) (e : Nat) :
    countRange (inMadicBlock m C e) (m ^ (2 * e)) = (C.length * m) ^ e := by
  have hm_pos : 0 < m := by have := hC.1; omega
  have hm2_pos : 0 < m * m := Nat.mul_pos hm_pos hm_pos
  have hC_count : countRange (fun u => C.contains u) m = C.length := by
    have hnodup : ∀ i j, i < j → j < C.length → C.getD i 0 ≠ C.getD j 0 := by
      intro i j hij hj heq
      have hmem : ∀ (L : List Nat) (idx : Nat), idx < L.length → L.getD idx 0 ∈ L := by
        intro L; induction L with
        | nil => intro _ h; simp at h
        | cons a as ihl =>
          intro idx hidx; cases idx with
          | zero => exact List.mem_cons_self ..
          | succ r => exact List.mem_cons_of_mem a (ihl r (by simp at hidx; omega))
      have h0 := hC.2.2 i j hij hj 0 hm_pos
      rw [Nat.mul_zero, Nat.add_zero, heq, Nat.mod_eq_of_lt (hC.2.1 _ (hmem C j hj))] at h0
      exact h0 rfl
    have haux : ∀ (L : List Nat), (∀ x ∈ L, x < m) →
        (∀ i j, i < j → j < L.length → L.getD i 0 ≠ L.getD j 0) →
        countRange (fun u => L.contains u) m = L.length := by
      intro L; induction L with
      | nil => intro _ _; rw [countRange_eq_sumRangeNat]; simp [sumRangeNat_zero]
      | cons a as ih =>
        intro hlt hnd
        have ha_lt : a < m := hlt a (List.mem_cons_self ..)
        have ha_not : a ∉ as := fun hmem => by
          have hidx := chainIdx_spec hmem
          have hne := hnd 0 (chainIdx a as + 1) (by omega) (by simp; omega)
          have h0 : (a :: as).getD 0 0 = a := rfl
          have h1 : (a :: as).getD (chainIdx a as + 1) 0 = as.getD (chainIdx a as) 0 := rfl
          rw [h0, h1, hidx.2] at hne; exact hne rfl
        have hsplit : ∀ k, countRange (fun u => (a :: as).contains u) k =
            countRange (fun u => as.contains u) k + (if a < k then 1 else 0) := by
          intro k; induction k with
          | zero => simp [countRange]
          | succ r ihr =>
            simp only [countRange, ihr]
            by_cases hra : r = a
            · subst hra
              have hc1 : (r :: as).contains r = true := List.contains_iff_mem.mpr (List.mem_cons_self ..)
              have hc2 : as.contains r = false := by
                cases h : as.contains r with
                | false => rfl
                | true => exact (ha_not (List.contains_iff_mem.mp h)).elim
              simp only [hc1, hc2, Bool.false_eq_true, ↓reduceIte, Nat.lt_irrefl r, Nat.lt_succ_self r]
            · have hiff : (a :: as).contains r = as.contains r := by
                cases h1 : (a :: as).contains r with
                | true =>
                  rcases List.mem_cons.mp (List.contains_iff_mem.mp h1) with rfl | hm
                  · exact (hra rfl).elim
                  · exact (List.contains_iff_mem.mpr hm).symm
                | false =>
                  cases h2 : as.contains r with
                  | false => rfl
                  | true =>
                    have := List.contains_iff_mem.mpr (List.mem_cons_of_mem a (List.contains_iff_mem.mp h2))
                    rw [this] at h1; cases h1
              simp only [hiff]
              by_cases hlt' : a < r
              · simp only [hlt', show a < r + 1 by omega, ↓reduceIte]; omega
              · simp only [hlt', show ¬(a < r + 1) by omega, ↓reduceIte]; omega
        rw [hsplit m, ite_eq_left_iff.mpr (fun hn => absurd ha_lt hn),
            ih (fun x hx => hlt x (List.mem_cons_of_mem a hx))
               (fun i j hij hj => hnd (i + 1) (j + 1) (by omega) (by simp at hj ⊢; omega))]
        rfl
    exact haux C hC.2.1 hnodup
  induction e with
  | zero => simp [countRange, inMadicBlock]
  | succ k ih =>
    have hpow : m ^ (2 * (k + 1)) = m ^ (2 * k) * (m * m) := by
      have : 2 * (k + 1) = 2 * k + 2 := by omega
      rw [this, Nat.pow_add, Nat.pow_two]
    rw [hpow, countRange_eq_sumRangeNat, sumRangeNat_mul_split]
    have hinner : ∀ q, q < m ^ (2 * k) →
        sumRangeNat (fun r => if inMadicBlock m C (k + 1) (q * (m * m) + r) = true then 1 else 0) (m * m) =
        (if inMadicBlock m C k q = true then 1 else 0) * (C.length * m) := by
      intro q hq
      have hstep : ∀ r, r < m * m →
          inMadicBlock m C (k + 1) (q * (m * m) + r) = (C.contains (r % m) && inMadicBlock m C k q) := by
        intro r hr
        have hlt : q * (m * m) + r < m ^ (2 * (k + 1)) := by
          rw [hpow]; have hm' : (q + 1) * (m * m) ≤ m ^ (2 * k) * (m * m) := Nat.mul_le_mul_right _ hq
          rw [Nat.add_mul, Nat.one_mul] at hm'; omega
        have hdiv : (q * (m * m) + r) / (m * m) = q := by
          rw [Nat.mul_comm q (m * m), Nat.mul_add_div hm2_pos, Nat.div_eq_of_lt hr, Nat.add_zero]
        have hmod : (q * (m * m) + r) % m = r % m := by
          have : q * (m * m) = (q * m) * m := by ac_rfl
          rw [this, Nat.mul_comm (q * m) m, Nat.mul_add_mod]
        simp only [inMadicBlock, hlt, decide_true, Bool.true_and, hdiv, hmod]
      rw [sumRangeNat_congr (fun r hr => by rw [hstep r hr])]
      cases hbk : inMadicBlock m C k q with
      | false => simp [sumRangeNat_zero]
      | true =>
        simp only [Bool.and_true, ↓reduceIte, Nat.one_mul]
        rw [sumRangeNat_mul_split]
        have hrow : ∀ v, v < m →
            sumRangeNat (fun u => if C.contains ((v * m + u) % m) = true then 1 else 0) m = C.length := by
          intro v _
          have hc : sumRangeNat (fun u => if C.contains ((v * m + u) % m) = true then 1 else 0) m =
                    sumRangeNat (fun u => if C.contains u = true then 1 else 0) m :=
            sumRangeNat_congr (fun u hu => by rw [Nat.mul_comm v m, Nat.mul_add_mod, Nat.mod_eq_of_lt hu])
          rw [hc, ← countRange_eq_sumRangeNat, hC_count]
        rw [sumRangeNat_congr hrow, sumRangeNat_const, Nat.mul_comm]
    rw [sumRangeNat_congr hinner, sumRangeNat_mul_right, ← countRange_eq_sumRangeNat, ih, Nat.pow_succ]

/-! ### 3. Multi-Modulus CRT Gluing Engine (Constructive, Zero Mathlib) -/

theorem crt_pair_count {m1 m2 : Nat} (hm1 : 0 < m1) (hm2 : 0 < m2) (hcop : Nat.gcd m1 m2 = 1)
    (P1 P2 : Nat → Bool) :
    countRange (fun x => P1 (x % m1) && P2 (x % m2)) (m1 * m2) =
    countRange P1 m1 * countRange P2 m2 := by
  obtain ⟨u, v, huv⟩ := int_bezout m1 m2
  rw [hcop, Int.natCast_one] at huv
  let M := m1 * m2
  have hM_pos : 0 < M := Nat.mul_pos hm1 hm2
  let fwd : Nat → Nat := fun x => (x % m1) * m2 + (x % m2)
  let inv : Nat → Nat := fun p =>
    Int.toNat ((((p / m2 : Nat) : Int) * (v * (m2 : Int)) + ((p % m2 : Nat) : Int) * (u * (m1 : Int))) % (M : Int))
  have hfwd_lt : ∀ x, x < M → fwd x < M := by
    intro x _
    have h1 := Nat.mod_lt x hm1; have h2 := Nat.mod_lt x hm2
    have hm : (x % m1 + 1) * m2 ≤ m1 * m2 := Nat.mul_le_mul_right m2 h1
    rw [Nat.add_mul, Nat.one_mul] at hm; simp only [fwd]; omega
  have hinv_lt : ∀ p, p < M → inv p < M := by
    intro p _
    have hlt := Int.emod_lt_of_pos (((p / m2 : Nat) : Int) * (v * (m2 : Int)) + ((p % m2 : Nat) : Int) * (u * (m1 : Int))) (by omega : (0 : Int) < (M : Int))
    simp only [inv]; omega
  have hinv_mods : ∀ p, p < M → inv p % m1 = p / m2 ∧ inv p % m2 = p % m2 := by
    intro p hp
    have ha_lt : p / m2 < m1 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hp)
    have hb_lt : p % m2 < m2 := Nat.mod_lt p hm2
    let raw : Int := ((p / m2 : Nat) : Int) * (v * (m2 : Int)) + ((p % m2 : Nat) : Int) * (u * (m1 : Int))
    have hinv_int : (inv p : Int) = raw % (M : Int) := Int.toNat_of_nonneg (Int.emod_nonneg raw (by omega))
    have hm1_dvd : (m1 : Int) ∣ (M : Int) := ⟨(m2 : Int), by simp only [M, Int.natCast_mul]⟩
    have hm2_dvd : (m2 : Int) ∣ (M : Int) := ⟨(m1 : Int), by simp only [M, Int.natCast_mul, Int.mul_comm]⟩
    constructor
    · have h1 : ((inv p % m1 : Nat) : Int) = ((p / m2 : Nat) : Int) := by
        rw [Int.natCast_emod, hinv_int, Int.emod_emod_of_dvd _ hm1_dvd]
        have hraw1 : raw = ((p / m2 : Nat) : Int) + (m1 : Int) * (((p % m2 : Nat) : Int) * u - ((p / m2 : Nat) : Int) * u) := by
          have hv1 : v * (m2 : Int) = 1 - u * (m1 : Int) := by omega
          have e1 : ((p / m2 : Nat) : Int) * (u * (m1 : Int)) = (m1 : Int) * (((p / m2 : Nat) : Int) * u) := by ac_rfl
          have e2 : ((p % m2 : Nat) : Int) * (u * (m1 : Int)) = (m1 : Int) * (((p % m2 : Nat) : Int) * u) := by ac_rfl
          simp only [raw]; rw [hv1, Int.mul_sub, Int.mul_one, Int.mul_sub (m1 : Int), e1, e2]; omega
        rw [hraw1, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr ha_lt)]
      exact Int.ofNat.inj h1
    · have h2 : ((inv p % m2 : Nat) : Int) = ((p % m2 : Nat) : Int) := by
        rw [Int.natCast_emod, hinv_int, Int.emod_emod_of_dvd _ hm2_dvd]
        have hraw2 : raw = ((p % m2 : Nat) : Int) + (m2 : Int) * (((p / m2 : Nat) : Int) * v - ((p % m2 : Nat) : Int) * v) := by
          have hu1 : u * (m1 : Int) = 1 - v * (m2 : Int) := by omega
          have e1 : ((p % m2 : Nat) : Int) * (v * (m2 : Int)) = (m2 : Int) * (((p % m2 : Nat) : Int) * v) := by ac_rfl
          have e2 : ((p / m2 : Nat) : Int) * (v * (m2 : Int)) = (m2 : Int) * (((p / m2 : Nat) : Int) * v) := by ac_rfl
          simp only [raw]; rw [hu1, Int.mul_sub, Int.mul_one, Int.mul_sub (m2 : Int), e1, e2]; omega
        rw [hraw2, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hb_lt)]
      exact Int.ofNat.inj h2
  have hRL : ∀ p, p < M → fwd (inv p) = p := fun p hp => by
    obtain ⟨h1, h2⟩ := hinv_mods p hp; simp only [fwd, h1, h2, Nat.mul_comm _ m2]; exact Nat.div_add_mod p m2
  have hLR : ∀ x, x < M → inv (fwd x) = x := by
    intro x hx
    have hlt := hfwd_lt x hx
    obtain ⟨h1, h2⟩ := hinv_mods (fwd x) hlt
    have hfd : fwd x / m2 = x % m1 := by
      simp only [fwd]; rw [Nat.mul_comm _ m2, Nat.mul_add_div hm2, Nat.div_eq_of_lt (Nat.mod_lt x hm2), Nat.add_zero]
    have hfm : fwd x % m2 = x % m2 := by
      simp only [fwd]; rw [Nat.mul_comm _ m2, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.mod_lt x hm2)]
    rw [hfd] at h1; rw [hfm] at h2
    have h1_int : (m1 : Int) ∣ ((inv (fwd x) : Int) - (x : Int)) :=
      Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, ← Int.natCast_emod, ← Int.natCast_emod, h1, Int.sub_self, Int.zero_emod])
    have h2_int : (m2 : Int) ∣ ((inv (fwd x) : Int) - (x : Int)) :=
      Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, ← Int.natCast_emod, ← Int.natCast_emod, h2, Int.sub_self, Int.zero_emod])
    have hd_abs : M ∣ Int.natAbs ((inv (fwd x) : Int) - (x : Int)) := by
      obtain ⟨k1, hk1⟩ := Int.ofNat_dvd_left.mp h1_int
      have hd2 := Int.ofNat_dvd_left.mp h2_int; rw [hk1] at hd2
      obtain ⟨k, rfl⟩ := dvd_of_gcd_one_dvd_mul (by rwa [Nat.gcd_comm]) hd2
      exact ⟨k, by rw [hk1]; simp only [M]; ac_rfl⟩
    have hlt_abs : Int.natAbs ((inv (fwd x) : Int) - (x : Int)) < M := by have hi := hinv_lt (fwd x) hlt; omega
    have hz : Int.natAbs ((inv (fwd x) : Int) - (x : Int)) = 0 := by
      by_cases h : Int.natAbs ((inv (fwd x) : Int) - (x : Int)) = 0
      · exact h
      · exfalso; have := Nat.le_of_dvd (by omega) hd_abs; omega
    omega
  rw [countRange_eq_sumRangeNat]
  rw [sumRangeNat_eq_of_bij (n := M)
    (fun x => if (P1 (x % m1) && P2 (x % m2)) = true then 1 else 0)
    (fun p => if (P1 (p / m2) && P2 (p % m2)) = true then 1 else 0)
    fwd inv hfwd_lt hinv_lt hLR hRL
    (fun x _ => by
      have hfd : fwd x / m2 = x % m1 := by
        simp only [fwd]; rw [Nat.mul_comm _ m2, Nat.mul_add_div hm2, Nat.div_eq_of_lt (Nat.mod_lt x hm2), Nat.add_zero]
      have hfm : fwd x % m2 = x % m2 := by
        simp only [fwd]; rw [Nat.mul_comm _ m2, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.mod_lt x hm2)]
      rw [hfd, hfm])]
  change sumRangeNat (fun p => if (P1 (p / m2) && P2 (p % m2)) = true then 1 else 0) (m1 * m2) = _
  rw [sumRangeNat_mul_split]
  have hcongr_p : sumRangeNat (fun a => sumRangeNat (fun b => if (P1 ((a * m2 + b) / m2) && P2 ((a * m2 + b) % m2)) = true then 1 else 0) m2) m1 =
      sumRangeNat (fun a => sumRangeNat (fun b => if (P1 a && P2 b) = true then 1 else 0) m2) m1 := by
    apply sumRangeNat_congr; intro a _; apply sumRangeNat_congr; intro b hb
    rw [show (a * m2 + b) / m2 = a by rw [Nat.mul_comm a m2, Nat.mul_add_div hm2, Nat.div_eq_of_lt hb, Nat.add_zero],
        show (a * m2 + b) % m2 = b by rw [Nat.mul_comm a m2, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]]
  rw [hcongr_p]
  have hrow : ∀ a, a < m1 →
      sumRangeNat (fun b => if (P1 a && P2 b) = true then 1 else 0) m2 =
      (if P1 a = true then 1 else 0) * countRange P2 m2 := fun a _ => by
    cases P1 a
    · simp [sumRangeNat_zero]
    · simp [countRange_eq_sumRangeNat]
  rw [sumRangeNat_congr hrow, sumRangeNat_mul_right, ← countRange_eq_sumRangeNat]

structure ModBlockCfg where
  m : Nat
  C : List Nat
  e : Nat

def cfgsMod : List ModBlockCfg → Nat
  | [] => 1
  | c :: cs => c.m ^ (2 * c.e) * cfgsMod cs

def cfgsCard : List ModBlockCfg → Nat
  | [] => 1
  | c :: cs => (c.C.length * c.m) ^ c.e * cfgsCard cs

def cfgsRankBound : List ModBlockCfg → Nat
  | [] => 1
  | c :: cs => c.C.length ^ c.e + cfgsRankBound cs

def cfgsInCRT : List ModBlockCfg → Nat → Bool
  | [], _ => true
  | c :: cs, x => inMadicBlock c.m c.C c.e (x % c.m ^ (2 * c.e)) && cfgsInCRT cs x

def cfgsTotalRank : List ModBlockCfg → Nat → Nat
  | [], _ => 0
  | c :: cs, x => madicRank c.m c.C c.e (x % c.m ^ (2 * c.e)) + cfgsTotalRank cs x

def ValidCfgs : List ModBlockCfg → Prop
  | [] => True
  | c :: cs =>
      IsSquarefreeMod c.m ∧ IsNonSquareChain c.m c.C ∧ 0 < c.C.length ∧
      (∀ c' ∈ cs, Nat.gcd c.m c'.m = 1) ∧ ValidCfgs cs

theorem cfgsMod_pos {cs : List ModBlockCfg} (hv : ValidCfgs cs) : 0 < cfgsMod cs := by
  induction cs with
  | nil => simp [cfgsMod]
  | cons c cs ih => simp only [cfgsMod]; exact Nat.mul_pos (Nat.pow_pos (by have := hv.1.1; omega)) (ih hv.2.2.2.2)

theorem cfgsMod_coprime_head {c : ModBlockCfg} {cs : List ModBlockCfg} (hv : ValidCfgs (c :: cs)) :
    Nat.gcd (c.m ^ (2 * c.e)) (cfgsMod cs) = 1 := by
  have haux : ∀ (L : List ModBlockCfg), ValidCfgs L → (∀ c' ∈ L, Nat.gcd c.m c'.m = 1) →
      Nat.gcd (c.m ^ (2 * c.e)) (cfgsMod L) = 1 := by
    intro L; induction L with
    | nil => intro _ _; simp [cfgsMod]
    | cons d ds ih =>
      intro hvL hcop; simp only [cfgsMod]
      exact coprime_mul_of_coprime (coprime_pow_both _ _ (hcop d (List.mem_cons_self ..)))
        (ih hvL.2.2.2.2 (fun x hx => hcop x (List.mem_cons_of_mem d hx)))
  exact haux cs hv.2.2.2.2 hv.2.2.2.1

theorem cfgsInCRT_mod {cs : List ModBlockCfg} (x : Nat) :
    cfgsInCRT cs (x % cfgsMod cs) = cfgsInCRT cs x := by
  have haux : ∀ (L : List ModBlockCfg) (m : Nat), cfgsMod L ∣ m → cfgsInCRT L (x % m) = cfgsInCRT L x := by
    intro L; induction L with
    | nil => intro _ _; rfl
    | cons c cs ih =>
      intro m hd; simp only [cfgsMod] at hd
      have hd1 : c.m ^ (2 * c.e) ∣ m := Nat.dvd_trans ⟨cfgsMod cs, rfl⟩ hd
      have hd2 : cfgsMod cs ∣ m := Nat.dvd_trans ⟨c.m ^ (2 * c.e), Nat.mul_comm _ _⟩ hd
      simp only [cfgsInCRT, Nat.mod_mod_of_dvd _ hd1, ih m hd2]
  exact haux cs (cfgsMod cs) (Nat.dvd_refl _)

theorem crt_block_card_eq (cs : List ModBlockCfg) (hv : ValidCfgs cs) :
    countRange (cfgsInCRT cs) (cfgsMod cs) = cfgsCard cs := by
  induction cs with
  | nil => simp [cfgsMod, cfgsCard, cfgsInCRT, countRange]
  | cons c cs ih =>
    simp only [cfgsMod, cfgsCard]
    have hm1 : 0 < c.m ^ (2 * c.e) := Nat.pow_pos (by have := hv.1.1; omega)
    have hm2 : 0 < cfgsMod cs := cfgsMod_pos hv.2.2.2.2
    have hcop := cfgsMod_coprime_head hv
    have hcongr : countRange (cfgsInCRT (c :: cs)) (c.m ^ (2 * c.e) * cfgsMod cs) =
        countRange (fun x => inMadicBlock c.m c.C c.e (x % c.m ^ (2 * c.e)) &&
          cfgsInCRT cs (x % cfgsMod cs)) (c.m ^ (2 * c.e) * cfgsMod cs) :=
      countRange_congr (fun x _ => by simp only [cfgsInCRT, cfgsInCRT_mod])
    rw [hcongr, crt_pair_count hm1 hm2 hcop, sqfree_block_card c.m c.C hv.2.1 c.e, ih hv.2.2.2.2]

theorem cfgsTotalRank_lt (cs : List ModBlockCfg) (hv : ValidCfgs cs) (x : Nat) (hx : cfgsInCRT cs x = true) :
    cfgsTotalRank cs x < cfgsRankBound cs := by
  induction cs with
  | nil => simp [cfgsTotalRank, cfgsRankBound]
  | cons c cs ih =>
    simp only [cfgsInCRT] at hx
    have h12 := (Bool.and_eq_true _ _).mp hx
    have h1 := madicRank_lt c.m c.C c.e (x % c.m ^ (2 * c.e)) h12.1
    have h2 := ih hv.2.2.2.2 h12.2
    simp only [cfgsTotalRank, cfgsRankBound]; omega

theorem cfgsTotalRank_strict_drop (cs : List ModBlockCfg) (hv : ValidCfgs cs)
    (x y s : Nat) (hx_lt : x < cfgsMod cs) (hy_lt : y < cfgsMod cs)
    (hx : cfgsInCRT cs x = true) (hy : cfgsInCRT cs y = true)
    (hcong : (x + s * s) % cfgsMod cs = y % cfgsMod cs) (hne : x ≠ y) :
    cfgsTotalRank cs y < cfgsTotalRank cs x := by
  have hgen : ∀ (L : List ModBlockCfg), ValidCfgs L →
      ∀ a b, cfgsInCRT L a = true → cfgsInCRT L b = true →
      (a + s * s) % cfgsMod L = b % cfgsMod L →
      cfgsTotalRank L b ≤ cfgsTotalRank L a ∧
      (a % cfgsMod L ≠ b % cfgsMod L → cfgsTotalRank L b < cfgsTotalRank L a) := by
    intro L; induction L with
    | nil =>
      intro _ a b _ _ _
      exact ⟨Nat.le_refl 0, fun hne' => absurd (by simp [cfgsMod, Nat.mod_one]) hne'⟩
    | cons c cs ih =>
      intro hvL a b ha hb hcg
      simp only [cfgsInCRT] at ha hb
      have ha12 := (Bool.and_eq_true _ _).mp ha
      have hb12 := (Bool.and_eq_true _ _).mp hb
      simp only [cfgsMod] at hcg
      have hd1 : c.m ^ (2 * c.e) ∣ c.m ^ (2 * c.e) * cfgsMod cs := ⟨cfgsMod cs, rfl⟩
      have hd2 : cfgsMod cs ∣ c.m ^ (2 * c.e) * cfgsMod cs := ⟨c.m ^ (2 * c.e), Nat.mul_comm _ _⟩
      have hcg1 : (a % c.m ^ (2 * c.e) + s * s) % c.m ^ (2 * c.e) = (b % c.m ^ (2 * c.e)) % c.m ^ (2 * c.e) := by
        have h1 := congrArg (· % c.m ^ (2 * c.e)) hcg
        rw [Nat.mod_mod_of_dvd _ hd1, Nat.mod_mod_of_dvd _ hd1] at h1
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.mod_mod]; exact h1
      have hcg2 : (a + s * s) % cfgsMod cs = b % cfgsMod cs := by
        have h2 := congrArg (· % cfgsMod cs) hcg
        rwa [Nat.mod_mod_of_dvd _ hd2, Nat.mod_mod_of_dvd _ hd2] at h2
      obtain ⟨hrec_le, hrec_lt⟩ := ih hvL.2.2.2.2 a b ha12.2 hb12.2 hcg2
      have hhead_le : madicRank c.m c.C c.e (b % c.m ^ (2 * c.e)) ≤ madicRank c.m c.C c.e (a % c.m ^ (2 * c.e)) := by
        by_cases heq : a % c.m ^ (2 * c.e) = b % c.m ^ (2 * c.e)
        · rw [heq]; exact Nat.le_refl _
        · exact Nat.le_of_lt (sqfree_ranked_block_lemma hvL.1 hvL.2.1 c.e _ _ s ha12.1 hb12.1 hcg1 heq)
      simp only [cfgsTotalRank]
      refine ⟨Nat.add_le_add hhead_le hrec_le, fun hne_mod => ?_⟩
      by_cases heq1 : a % c.m ^ (2 * c.e) = b % c.m ^ (2 * c.e)
      · have hne2 : a % cfgsMod cs ≠ b % cfgsMod cs := by
          intro heq2; apply hne_mod
          have hcop := cfgsMod_coprime_head hvL
          have hd_a : ((c.m ^ (2 * c.e) : Nat) : Int) ∣ ((a : Int) - (b : Int)) :=
            Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, ← Int.natCast_emod, ← Int.natCast_emod, heq1, Int.sub_self, Int.zero_emod])
          have hd_b : ((cfgsMod cs : Nat) : Int) ∣ ((a : Int) - (b : Int)) :=
            Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, ← Int.natCast_emod, ← Int.natCast_emod, heq2, Int.sub_self, Int.zero_emod])
          obtain ⟨k1, hk1⟩ := Int.ofNat_dvd_left.mp hd_a
          have h2 := Int.ofNat_dvd_left.mp hd_b; rw [hk1] at h2
          obtain ⟨k, rfl⟩ := dvd_of_gcd_one_dvd_mul (by rwa [Nat.gcd_comm]) h2
          let Mcur := c.m ^ (2 * c.e) * cfgsMod cs
          have hdM : (Mcur : Int) ∣ ((a : Int) - (b : Int)) :=
            Int.ofNat_dvd_left.mpr ⟨k, by rw [hk1]; simp only [Mcur]; ac_rfl⟩
          have hmodI : ((a : Int) - (b : Int)) % (Mcur : Int) = 0 := Int.emod_eq_zero_of_dvd hdM
          have hmodEq : (a : Int) % (Mcur : Int) = (b : Int) % (Mcur : Int) := by
            have hposM : (0 : Int) < (Mcur : Int) := Int.ofNat_lt.mpr (cfgsMod_pos hvL)
            have hlt1 := Int.emod_lt_of_pos (a : Int) hposM
            have hlt2 := Int.emod_lt_of_pos (b : Int) hposM
            have hnn1 := Int.emod_nonneg (a : Int) (Int.ne_of_gt hposM)
            have hnn2 := Int.emod_nonneg (b : Int) (Int.ne_of_gt hposM)
            rw [Int.sub_emod] at hmodI
            obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero hmodI
            have hq0 : q = 0 := by
              by_cases hqp : 1 ≤ q
              · have h1q : (Mcur : Int) * 1 ≤ (Mcur : Int) * q := Int.mul_le_mul_of_nonneg_left hqp (Int.le_of_lt hposM)
                rw [Int.mul_one] at h1q; omega
              · by_cases hqn : q ≤ -1
                · have h2q : (Mcur : Int) * q ≤ (Mcur : Int) * (-1) := Int.mul_le_mul_of_nonneg_left hqn (Int.le_of_lt hposM)
                  have hneg1 : (Mcur : Int) * (-1) = -(Mcur : Int) := Int.mul_neg_one _
                  rw [hneg1] at h2q; omega
                · omega
            rw [hq0, Int.mul_zero] at hq; omega
          rw [← Int.natCast_emod, ← Int.natCast_emod] at hmodEq; exact Int.ofNat.inj hmodEq
        have hlt2 := hrec_lt hne2; omega
      · have hlt1 := sqfree_ranked_block_lemma hvL.1 hvL.2.1 c.e _ _ s ha12.1 hb12.1 hcg1 heq1; omega
  exact (hgen cs hv x y hx hy hcong).2 (by rwa [Nat.mod_eq_of_lt hx_lt, Nat.mod_eq_of_lt hy_lt])

/-- Square-difference-free predicate on `[0, N)`. -/
def SquareDiffFree (N : Nat) (A : Nat → Bool) : Prop :=
  ∀ x y, x < y → y < N → A x = true → A y = true → ∀ s : Nat, x + s * s ≠ y

/-- **Universal Squarefree-Modulus CRT + Archimedean Gluing Theorem:**
    For ANY valid squarefree-modulus configuration `cs`, setting `M := cfgsMod cs`,
    `N := M * cfgsRankBound cs`, `A z := cfgsInCRT cs (z % M) ∧ z / M = cfgsTotalRank cs (z % M)`:
      `SquareDiffFree N A ∧ countRange A N = cfgsCard cs`! -/
theorem composite_glued_set_square_diff_free (cs : List ModBlockCfg) (hv : ValidCfgs cs) :
    let M := cfgsMod cs
    let N := M * cfgsRankBound cs
    let A : Nat → Bool := fun z => cfgsInCRT cs (z % M) && decide (z / M = cfgsTotalRank cs (z % M))
    SquareDiffFree N A ∧ countRange A N = cfgsCard cs := by
  intro M N A
  have hM_pos : 0 < M := cfgsMod_pos hv
  constructor
  · intro z1 z2 hz12 hz2 hA1 hA2 s hsq
    have h1 := (Bool.and_eq_true _ _).mp hA1
    have h2 := (Bool.and_eq_true _ _).mp hA2
    have hq1 : z1 / M = cfgsTotalRank cs (z1 % M) := of_decide_eq_true h1.2
    have hq2 : z2 / M = cfgsTotalRank cs (z2 % M) := of_decide_eq_true h2.2
    have hr1_lt : z1 % M < M := Nat.mod_lt z1 hM_pos
    have hr2_lt : z2 % M < M := Nat.mod_lt z2 hM_pos
    by_cases hrem : z1 % M = z2 % M
    · have hqeq : z1 / M = z2 / M := by rw [hq1, hq2, hrem]
      have e1 := Nat.div_add_mod z1 M; have e2 := Nat.div_add_mod z2 M
      rw [hqeq, hrem] at e1; omega
    · have hcong : (z1 % M + s * s) % M = (z2 % M) % M := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, hsq, Nat.mod_mod]
      have hdrop := cfgsTotalRank_strict_drop cs hv (z1 % M) (z2 % M) s hr1_lt hr2_lt h1.1 h2.1 hcong hrem
      have e1 := Nat.div_add_mod z1 M; have e2 := Nat.div_add_mod z2 M
      have hmul : M * (z2 / M + 1) ≤ M * (z1 / M) := Nat.mul_le_mul_left M (by omega)
      rw [Nat.mul_add, Nat.mul_one] at hmul; omega
  · rw [countRange_eq_sumRangeNat]
    have hcomm : N = cfgsRankBound cs * M := Nat.mul_comm _ _
    rw [hcomm, sumRangeNat_mul_split, sumRangeNat_swap]
    have hinner : ∀ r, r < M →
        sumRangeNat (fun q => if A (q * M + r) = true then 1 else 0) (cfgsRankBound cs) =
        if cfgsInCRT cs r = true then 1 else 0 := by
      intro r hr
      have hstep : ∀ q, q < cfgsRankBound cs →
          A (q * M + r) = (cfgsInCRT cs r && decide (q = cfgsTotalRank cs r)) := fun q _ => by
        have hd : (q * M + r) / M = q := by rw [Nat.mul_comm q M, Nat.mul_add_div hM_pos, Nat.div_eq_of_lt hr, Nat.add_zero]
        have hm : (q * M + r) % M = r := by rw [Nat.mul_comm q M, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
        simp only [A, hd, hm]
      rw [sumRangeNat_congr (fun q hq => by rw [hstep q hq])]
      cases hcrt : cfgsInCRT cs r with
      | false => simp [sumRangeNat_zero]
      | true =>
        simp only [Bool.true_and, ↓reduceIte]
        have hrk_lt := cfgsTotalRank_lt cs hv r hcrt
        have hdel : ∀ n, (cfgsTotalRank cs r < n → sumRangeNat (fun q => if decide (q = cfgsTotalRank cs r) = true then 1 else 0) n = 1) ∧
                         (n ≤ cfgsTotalRank cs r → sumRangeNat (fun q => if decide (q = cfgsTotalRank cs r) = true then 1 else 0) n = 0) := by
          intro n; induction n with
          | zero => exact ⟨fun h => by omega, fun _ => rfl⟩
          | succ k ih =>
            constructor
            · intro h; simp only [sumRangeNat]
              by_cases heq : k = cfgsTotalRank cs r
              · rw [ih.2 (by omega)]; simp [heq]
              · rw [ih.1 (by omega)]; simp [heq]
            · intro hle; simp only [sumRangeNat]
              have hne : k ≠ cfgsTotalRank cs r := by omega
              rw [ih.2 (by omega)]; simp [hne]
        exact (hdel (cfgsRankBound cs)).1 hrk_lt
    rw [sumRangeNat_congr hinner, ← countRange_eq_sumRangeNat]
    exact crt_block_card_eq cs hv

/-! ### 4. Certified 9 Paley Primes + Naslund's Composite `(5, 43) = 215` `K₁₇` DAG (`α = 0.7532989...`) -/

def paleyChain3   : List Nat := [1, 0]
def paleyChain7   : List Nat := [2, 1, 0]
def paleyChain11  : List Nat := [5, 4, 1, 0]
def paleyChain19  : List Nat := [5, 7, 17, 1, 0]
def paleyChain23  : List Nat := [2, 13, 9, 1, 0]
def paleyChain31  : List Nat := [10, 9, 2, 5, 8, 1, 0]
def naslundK17_215 : List Nat := [192, 39, 71, 3, 205, 164, 108, 212, 191, 177, 65, 128, 110, 29, 156, 68, 190]
def paleyChain59  : List Nat := [29, 20, 26, 4, 22, 17, 28, 1, 0]
def paleyChain71  : List Nat := [38, 49, 9, 30, 6, 20, 37, 1, 0]
def paleyChain103 : List Nat := [19, 93, 17, 61, 2, 92, 59, 29, 64, 1, 0]

def compositeCfgs (m : Nat) : List ModBlockCfg :=
  [ ⟨3,   paleyChain3,    2048 * m⟩,
    ⟨7,   paleyChain7,    1291 * m⟩,
    ⟨11,  paleyChain11,   1024 * m⟩,
    ⟨19,  paleyChain19,    881 * m⟩,
    ⟨23,  paleyChain23,    881 * m⟩,
    ⟨31,  paleyChain31,    729 * m⟩,
    ⟨215, naslundK17_215,  500 * m⟩,
    ⟨59,  paleyChain59,    645 * m⟩,
    ⟨71,  paleyChain71,    645 * m⟩,
    ⟨103, paleyChain103,   591 * m⟩ ]

theorem compositeCfgs_valid (m : Nat) : ValidCfgs (compositeCfgs m) := by
  have hs3   : IsSquarefreeMod 3   := isSquarefreeMod_of_prime (isPrime_of_check 3   (by omega) (by decide))
  have hs5   : IsSquarefreeMod 5   := isSquarefreeMod_of_prime (isPrime_of_check 5   (by omega) (by decide))
  have hs7   : IsSquarefreeMod 7   := isSquarefreeMod_of_prime (isPrime_of_check 7   (by omega) (by decide))
  have hs11  : IsSquarefreeMod 11  := isSquarefreeMod_of_prime (isPrime_of_check 11  (by omega) (by decide))
  have hs19  : IsSquarefreeMod 19  := isSquarefreeMod_of_prime (isPrime_of_check 19  (by omega) (by decide))
  have hs23  : IsSquarefreeMod 23  := isSquarefreeMod_of_prime (isPrime_of_check 23  (by omega) (by decide))
  have hs31  : IsSquarefreeMod 31  := isSquarefreeMod_of_prime (isPrime_of_check 31  (by omega) (by decide))
  have hs43  : IsSquarefreeMod 43  := isSquarefreeMod_of_prime (isPrime_of_check 43  (by omega) (by decide))
  have hs215 : IsSquarefreeMod 215 := isSquarefreeMod_mul_coprime hs5 hs43 (by decide)
  have hs59  : IsSquarefreeMod 59  := isSquarefreeMod_of_prime (isPrime_of_check 59  (by omega) (by decide))
  have hs71  : IsSquarefreeMod 71  := isSquarefreeMod_of_prime (isPrime_of_check 71  (by omega) (by decide))
  have hs103 : IsSquarefreeMod 103 := isSquarefreeMod_of_prime (isPrime_of_check 103 (by omega) (by decide))
  have hc3   : IsNonSquareChain 3   paleyChain3    := checkNonSquareChainHalf_sound 3   paleyChain3    (by decide)
  have hc7   : IsNonSquareChain 7   paleyChain7    := checkNonSquareChainHalf_sound 7   paleyChain7    (by decide)
  have hc11  : IsNonSquareChain 11  paleyChain11   := checkNonSquareChainHalf_sound 11  paleyChain11   (by decide)
  have hc19  : IsNonSquareChain 19  paleyChain19   := checkNonSquareChainHalf_sound 19  paleyChain19   (by decide)
  have hc23  : IsNonSquareChain 23  paleyChain23   := checkNonSquareChainHalf_sound 23  paleyChain23   (by decide)
  have hc31  : IsNonSquareChain 31  paleyChain31   := checkNonSquareChainHalf_sound 31  paleyChain31   (by decide)
  have hc215 : IsNonSquareChain 215 naslundK17_215 := checkNonSquareChainFactored_sound 5 43 (by decide) (by decide) naslundK17_215 (by decide)
  have hc59  : IsNonSquareChain 59  paleyChain59   := checkNonSquareChainHalf_sound 59  paleyChain59   (by decide)
  have hc71  : IsNonSquareChain 71  paleyChain71   := checkNonSquareChainHalf_sound 71  paleyChain71   (by decide)
  have hc103 : IsNonSquareChain 103 paleyChain103  := checkNonSquareChainHalf_sound 103 paleyChain103  (by decide)
  simp only [compositeCfgs, ValidCfgs]
  refine ⟨hs3, hc3, by decide, by intro c' hc'; simp at hc'; rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> (dsimp only; decide),
          hs7, hc7, by decide, by intro c' hc'; simp at hc'; rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> (dsimp only; decide),
          hs11, hc11, by decide, by intro c' hc'; simp at hc'; rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> (dsimp only; decide),
          hs19, hc19, by decide, by intro c' hc'; simp at hc'; rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl <;> (dsimp only; decide),
          hs23, hc23, by decide, by intro c' hc'; simp at hc'; rcases hc' with rfl|rfl|rfl|rfl|rfl <;> (dsimp only; decide),
          hs31, hc31, by decide, by intro c' hc'; simp at hc'; rcases hc' with rfl|rfl|rfl|rfl <;> (dsimp only; decide),
          hs215, hc215, by decide, by intro c' hc'; simp at hc'; rcases hc' with rfl|rfl|rfl <;> (dsimp only; decide),
          hs59, hc59, by decide, by intro c' hc'; simp at hc'; rcases hc' with rfl|rfl <;> (dsimp only; decide),
          hs71, hc71, by decide, by intro c' hc'; simp at hc'; rcases hc' with rfl; dsimp only; decide,
          hs103, hc103, by decide, (by intro c' hc'; cases hc'), trivial⟩

/-! ### 5. Pure-`Nat` 24-Bit Binary-Shift Interval Squaring Engine (`2^10 = 1024`) & All-Integer `0.7531` Lift -/

private def shiftLo (s thresh : Nat) (p : Nat × Nat) : Nat × Nat :=
  if thresh ≤ p.1 then (p.1 / 2 ^ s, p.2 + s) else p

private theorem shiftLo_sound (s thresh : Nat) (p : Nat × Nat) :
    (shiftLo s thresh p).1 * 2 ^ (shiftLo s thresh p).2 ≤ p.1 * 2 ^ p.2 := by
  unfold shiftLo
  split
  · dsimp only
    rw [Nat.pow_add]
    calc p.1 / 2 ^ s * (2 ^ p.2 * 2 ^ s) = (p.1 / 2 ^ s * 2 ^ s) * 2 ^ p.2 := by ac_rfl
      _ ≤ p.1 * 2 ^ p.2 := Nat.mul_le_mul_right _ (Nat.div_mul_le_self p.1 (2 ^ s))
  · exact Nat.le_refl _

private def normLo (p : Nat × Nat) : Nat × Nat :=
  shiftLo 1 16777216
    (shiftLo 2 33554432
      (shiftLo 4 134217728
        (shiftLo 8 2147483648
          (shiftLo 16 549755813888 p))))

private theorem normLo_sound (p : Nat × Nat) :
    (normLo p).1 * 2 ^ (normLo p).2 ≤ p.1 * 2 ^ p.2 := by
  unfold normLo
  exact Nat.le_trans (shiftLo_sound _ _ _)
    (Nat.le_trans (shiftLo_sound _ _ _)
      (Nat.le_trans (shiftLo_sound _ _ _)
        (Nat.le_trans (shiftLo_sound _ _ _) (shiftLo_sound _ _ _))))

private def shiftHi (s thresh : Nat) (p : Nat × Nat) : Nat × Nat :=
  if thresh ≤ p.1 then ((p.1 + (2 ^ s - 1)) / 2 ^ s, p.2 + s) else p

private theorem shiftHi_sound (s thresh : Nat) (p : Nat × Nat) :
    p.1 * 2 ^ p.2 ≤ (shiftHi s thresh p).1 * 2 ^ (shiftHi s thresh p).2 := by
  unfold shiftHi
  split
  · dsimp only
    rw [Nat.pow_add]
    have hd : 0 < 2 ^ s := Nat.pow_pos (by decide)
    have hceil : p.1 ≤ (p.1 + (2 ^ s - 1)) / 2 ^ s * 2 ^ s := by
      have hdiv := Nat.div_add_mod (p.1 + (2 ^ s - 1)) (2 ^ s)
      have hmod := Nat.mod_lt (p.1 + (2 ^ s - 1)) hd
      rw [Nat.mul_comm] at hdiv
      omega
    calc p.1 * 2 ^ p.2 ≤ ((p.1 + (2 ^ s - 1)) / 2 ^ s * 2 ^ s) * 2 ^ p.2 := Nat.mul_le_mul_right _ hceil
      _ = (p.1 + (2 ^ s - 1)) / 2 ^ s * (2 ^ p.2 * 2 ^ s) := by ac_rfl
  · exact Nat.le_refl _

private def normHi (p : Nat × Nat) : Nat × Nat :=
  shiftHi 1 16777216
    (shiftHi 1 16777216
      (shiftHi 2 33554432
        (shiftHi 4 134217728
          (shiftHi 8 2147483648
            (shiftHi 16 549755813888 p)))))

private theorem normHi_sound (p : Nat × Nat) :
    p.1 * 2 ^ p.2 ≤ (normHi p).1 * 2 ^ (normHi p).2 := by
  unfold normHi
  exact Nat.le_trans (shiftHi_sound _ _ _)
    (Nat.le_trans (shiftHi_sound _ _ _)
      (Nat.le_trans (shiftHi_sound _ _ _)
        (Nat.le_trans (shiftHi_sound _ _ _)
          (Nat.le_trans (shiftHi_sound _ _ _) (shiftHi_sound _ _ _)))))

private def sqLo : Nat → Nat × Nat → Nat × Nat
  | 0, p => p
  | r + 1, (val, exp) => sqLo r (normLo (val * val, 2 * exp))

private theorem sqLo_sound (r : Nat) (p : Nat × Nat) :
    (sqLo r p).1 * 2 ^ (sqLo r p).2 ≤ (p.1 * 2 ^ p.2) ^ (2 ^ r) := by
  induction r generalizing p with
  | zero => simp [sqLo]
  | succ r ih =>
    rcases p with ⟨val, exp⟩
    simp only [sqLo]
    let q := normLo (val * val, 2 * exp)
    have h1 : q.1 * 2 ^ q.2 ≤ (val * val) * 2 ^ (2 * exp) := normLo_sound (val * val, 2 * exp)
    have h2 : (val * val) * 2 ^ (2 * exp) = (val * 2 ^ exp) ^ 2 := by
      rw [Nat.mul_pow, Nat.pow_two, ← Nat.pow_mul, Nat.mul_comm exp 2]
    have h3 : (q.1 * 2 ^ q.2) ^ (2 ^ r) ≤ ((val * 2 ^ exp) ^ 2) ^ (2 ^ r) :=
      Nat.pow_le_pow_left (by rw [← h2]; exact h1) (2 ^ r)
    rw [← Nat.pow_mul, Nat.mul_comm 2 (2 ^ r), ← Nat.pow_succ] at h3
    exact Nat.le_trans (ih q) h3

private def sqHi : Nat → Nat × Nat → Nat × Nat
  | 0, p => p
  | r + 1, (val, exp) => sqHi r (normHi (val * val, 2 * exp))

private theorem sqHi_sound (r : Nat) (p : Nat × Nat) :
    (p.1 * 2 ^ p.2) ^ (2 ^ r) ≤ (sqHi r p).1 * 2 ^ (sqHi r p).2 := by
  induction r generalizing p with
  | zero => simp [sqHi]
  | succ r ih =>
    rcases p with ⟨val, exp⟩
    simp only [sqHi]
    let q := normHi (val * val, 2 * exp)
    have h1 : (val * val) * 2 ^ (2 * exp) ≤ q.1 * 2 ^ q.2 := normHi_sound (val * val, 2 * exp)
    have h2 : (val * val) * 2 ^ (2 * exp) = (val * 2 ^ exp) ^ 2 := by
      rw [Nat.mul_pow, Nat.pow_two, ← Nat.pow_mul, Nat.mul_comm exp 2]
    have h3 : ((val * 2 ^ exp) ^ 2) ^ (2 ^ r) ≤ (q.1 * 2 ^ q.2) ^ (2 ^ r) :=
      Nat.pow_le_pow_left (by rw [← h2]; exact h1) (2 ^ r)
    rw [← Nat.pow_mul, Nat.mul_comm 2 (2 ^ r), ← Nat.pow_succ] at h3
    exact Nat.le_trans h3 (ih q)

private def checkPow1024Lower (x L : Nat) : Bool :=
  match sqLo 10 (x, 0) with
  | (v, e) => decide (e ≤ L) && decide (2 ^ (L - e) ≤ v)

private theorem pow1024_lower_of_cert (E x L : Nat) (hE : E = 1024)
    (hchk : checkPow1024Lower x L = true) :
    2 ^ L ≤ x ^ E := by
  have h210 : (2 : Nat) ^ 10 = E := by rw [hE]
  have hs0 : (sqLo 10 (x, 0)).1 * 2 ^ (sqLo 10 (x, 0)).2 ≤ x ^ E := by
    have hs := sqLo_sound 10 (x, 0)
    dsimp only at hs
    rw [Nat.pow_zero, Nat.mul_one, h210] at hs
    exact hs
  unfold checkPow1024Lower at hchk
  generalize sqLo 10 (x, 0) = q at hchk hs0
  rcases q with ⟨v, e⟩
  dsimp only at hchk hs0
  have hpair := (Bool.and_eq_true _ _).mp hchk
  have hle : e ≤ L := of_decide_eq_true hpair.1
  have h1 : 2 ^ (L - e) ≤ v := of_decide_eq_true hpair.2
  have h2 : 2 ^ L = 2 ^ (L - e) * 2 ^ e := by rw [← Nat.pow_add]; congr 1; omega
  calc 2 ^ L = 2 ^ (L - e) * 2 ^ e := h2
    _ ≤ v * 2 ^ e := Nat.mul_le_mul_right _ h1
    _ ≤ x ^ E := hs0

private def checkPow1024Upper (x U : Nat) : Bool :=
  match sqHi 10 (x, 0) with
  | (v, e) => decide (e ≤ U) && decide (v ≤ 2 ^ (U - e))

private theorem pow1024_upper_of_cert (E x U : Nat) (hE : E = 1024)
    (hchk : checkPow1024Upper x U = true) :
    x ^ E ≤ 2 ^ U := by
  have h210 : (2 : Nat) ^ 10 = E := by rw [hE]
  have hs0 : x ^ E ≤ (sqHi 10 (x, 0)).1 * 2 ^ (sqHi 10 (x, 0)).2 := by
    have hs := sqHi_sound 10 (x, 0)
    dsimp only at hs
    rw [Nat.pow_zero, Nat.mul_one, h210] at hs
    exact hs
  unfold checkPow1024Upper at hchk
  generalize sqHi 10 (x, 0) = q at hchk hs0
  rcases q with ⟨v, e⟩
  dsimp only at hchk hs0
  have hpair := (Bool.and_eq_true _ _).mp hchk
  have hle : e ≤ U := of_decide_eq_true hpair.1
  have h1 : v ≤ 2 ^ (U - e) := of_decide_eq_true hpair.2
  have h2 : 2 ^ U = 2 ^ (U - e) * 2 ^ e := by rw [← Nat.pow_add]; congr 1; omega
  calc x ^ E ≤ v * 2 ^ e := hs0
    _ ≤ 2 ^ (U - e) * 2 ^ e := Nat.mul_le_mul_right _ h1
    _ = 2 ^ U := h2.symm

/-- Elementary strict power cancellation: `a^k < b^k → a < b`. -/
private theorem nat_lt_of_pow_lt_pow {a b k : Nat} (h : a ^ k < b ^ k) : a < b := by
  by_cases hlt : a < b
  · exact hlt
  · exfalso
    have hle : b ≤ a := by omega
    have hpow := Nat.pow_le_pow_left hle k
    omega

/-- Elementary exponent scaling: `N^A < C^B` with `a*k + d = A, b*k = B, 1 ≤ N` implies `N^a < C^b`. -/
private theorem pow_lt_of_scaled {N C a b k d A B : Nat} (hN : 1 ≤ N)
    (hA : a * k + d = A) (hB : b * k = B) (h : N ^ A < C ^ B) : N ^ a < C ^ b := by
  subst hA; subst hB
  have h1 : N ^ (a * k) ≤ N ^ (a * k + d) := by
    rw [Nat.pow_add]; exact Nat.le_mul_of_pos_right _ (Nat.pow_pos hN)
  have h2 : (N ^ a) ^ k < (C ^ b) ^ k := by
    rw [← Nat.pow_mul, ← Nat.pow_mul]; exact Nat.lt_of_le_of_lt h1 h
  exact nat_lt_of_pow_lt_pow h2

/-- Scale sequence `N_of m := cfgsMod (compositeCfgs m) * cfgsRankBound (compositeCfgs m)`. -/
def scaleOf (m : Nat) : Nat :=
  cfgsMod (compositeCfgs m) * cfgsRankBound (compositeCfgs m)

theorem scaleOf_strict_mono (m : Nat) : scaleOf m < scaleOf (m + 1) := by
  have hM_lt : cfgsMod (compositeCfgs m) < cfgsMod (compositeCfgs (m + 1)) := by
    have hpow_le : ∀ (b c : Nat), 1 ≤ b → b ^ (2 * (c * m)) ≤ b ^ (2 * (c * (m + 1))) := fun b c hb =>
      Nat.pow_le_pow_right hb (by rw [Nat.mul_add, Nat.mul_one]; omega)
    have h3_lt : 3 ^ (2 * (2048 * m)) < 3 ^ (2 * (2048 * (m + 1))) :=
      Nat.pow_lt_pow_right (by decide) (by omega)
    have htail_pos : 0 < cfgsMod (compositeCfgs m).tail := cfgsMod_pos (compositeCfgs_valid m).2.2.2.2
    have htail_le : cfgsMod (compositeCfgs m).tail ≤ cfgsMod (compositeCfgs (m + 1)).tail := by
      simp only [compositeCfgs, List.tail_cons, cfgsMod]
      exact Nat.mul_le_mul (hpow_le 7 1291 (by decide))
        (Nat.mul_le_mul (hpow_le 11 1024 (by decide))
        (Nat.mul_le_mul (hpow_le 19 881 (by decide))
        (Nat.mul_le_mul (hpow_le 23 881 (by decide))
        (Nat.mul_le_mul (hpow_le 31 729 (by decide))
        (Nat.mul_le_mul (hpow_le 215 500 (by decide))
        (Nat.mul_le_mul (hpow_le 59 645 (by decide))
        (Nat.mul_le_mul (hpow_le 71 645 (by decide))
        (Nat.mul_le_mul (hpow_le 103 591 (by decide)) (Nat.le_refl 1)))))))))
    change 3 ^ (2 * (2048 * m)) * cfgsMod (compositeCfgs m).tail <
           3 ^ (2 * (2048 * (m + 1))) * cfgsMod (compositeCfgs (m + 1)).tail
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h3_lt htail_pos)
      (Nat.mul_le_mul_left _ htail_le)
  have hR_le : cfgsRankBound (compositeCfgs m) ≤ cfgsRankBound (compositeCfgs (m + 1)) := by
    have hpow_le : ∀ (t c : Nat), 1 ≤ t → t ^ (c * m) ≤ t ^ (c * (m + 1)) := fun t c ht =>
      Nat.pow_le_pow_right ht (by rw [Nat.mul_add, Nat.mul_one]; omega)
    have hEq : ∀ r, cfgsRankBound (compositeCfgs r) =
        2 ^ (2048 * r) + (3 ^ (1291 * r) + (4 ^ (1024 * r) + (5 ^ (881 * r) +
        (5 ^ (881 * r) + (7 ^ (729 * r) + (17 ^ (500 * r) + (9 ^ (645 * r) +
        (9 ^ (645 * r) + (11 ^ (591 * r) + 1))))))))) := fun r => by
      simp [compositeCfgs, cfgsRankBound, paleyChain3, paleyChain7, paleyChain11, paleyChain19,
        paleyChain23, paleyChain31, naslundK17_215, paleyChain59, paleyChain71, paleyChain103]
    rw [hEq m, hEq (m + 1)]
    exact Nat.add_le_add (hpow_le 2 2048 (by decide))
      (Nat.add_le_add (hpow_le 3 1291 (by decide))
      (Nat.add_le_add (hpow_le 4 1024 (by decide))
      (Nat.add_le_add (hpow_le 5 881 (by decide))
      (Nat.add_le_add (hpow_le 5 881 (by decide))
      (Nat.add_le_add (hpow_le 7 729 (by decide))
      (Nat.add_le_add (hpow_le 17 500 (by decide))
      (Nat.add_le_add (hpow_le 9 645 (by decide))
      (Nat.add_le_add (hpow_le 9 645 (by decide))
      (Nat.add_le_add (hpow_le 11 591 (by decide)) (Nat.le_refl 1))))))))))
  have hR_pos : 0 < cfgsRankBound (compositeCfgs m) := by simp only [compositeCfgs, cfgsRankBound]; omega
  unfold scaleOf
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hM_lt hR_pos) (Nat.mul_le_mul_left _ hR_le)

/-- Constructive bracketing: for ANY strictly increasing `f : Nat → Nat` and `N ≥ f m₀`,
    there exists `m ≥ m₀` with `f m ≤ N < f (m + 1)`! -/
private theorem exists_bracket (f : Nat → Nat) (hf : ∀ k, f k < f (k + 1)) (m₀ N : Nat) (hN : f m₀ ≤ N) :
    ∃ m, m₀ ≤ m ∧ f m ≤ N ∧ N < f (m + 1) := by
  have hge_id : ∀ d, f m₀ + d ≤ f (m₀ + d) := by
    intro d; induction d with
    | zero => rw [Nat.add_zero, Nat.add_zero]; exact Nat.le_refl _
    | succ k ih =>
      have hstep := hf (m₀ + k)
      rw [show m₀ + (k + 1) = (m₀ + k) + 1 by omega]
      omega
  -- Walk upward from `m₀` for at most `N + 1` steps!
  have hwalk : ∀ fuel m, m₀ ≤ m → f m ≤ N → N < f (m + fuel) →
      ∃ m', m ≤ m' ∧ f m' ≤ N ∧ N < f (m' + 1) := by
    intro fuel; induction fuel with
    | zero => intro m _ hm hlt; rw [Nat.add_zero] at hlt; omega
    | succ k ih =>
      intro m hm hle hlt
      by_cases hnext : N < f (m + 1)
      · exact ⟨m, Nat.le_refl m, hle, hnext⟩
      · have hle' : f (m + 1) ≤ N := by omega
        have hlt' : N < f ((m + 1) + k) := by rw [show (m + 1) + k = m + (k + 1) by omega]; exact hlt
        obtain ⟨m', hm', h1, h2⟩ := ih (m + 1) (by omega) hle' hlt'
        exact ⟨m', by omega, h1, h2⟩
  exact hwalk (N + 1) m₀ (Nat.le_refl m₀) hN (by have := hge_id (N + 1); omega)

/-- Core 1024-th power interval certificate for the composite Krachun + `K₁₇` family:
    for EVERY `m ≥ 33095`, `(scaleOf (m + 1)) ^ 7531 < (cfgsCard (compositeCfgs m)) ^ 10000`! -/
theorem composite_next_scale_lt_card_7531 (m : Nat) (hm : 33095 ≤ m) :
    (scaleOf (m + 1)) ^ 7531 < (cfgsCard (compositeCfgs m)) ^ 10000 := by
  suffices hgen : ∀ (E : Nat), E = 1024 →
      (scaleOf (m + 1)) ^ 7531 < (cfgsCard (compositeCfgs m)) ^ 10000 from hgen 1024 rfl
  intro E hE
  -- 10 lower bounds `2^L_i ≤ (t_i * m_i)^E`
  have hL1  := pow1024_lower_of_cert E (2 * 3)    2647  hE (by decide)
  have hL2  := pow1024_lower_of_cert E (3 * 7)    4497  hE (by decide)
  have hL3  := pow1024_lower_of_cert E (4 * 11)   5590  hE (by decide)
  have hL4  := pow1024_lower_of_cert E (5 * 19)   6727  hE (by decide)
  have hL5  := pow1024_lower_of_cert E (5 * 23)   7009  hE (by decide)
  have hL6  := pow1024_lower_of_cert E (7 * 31)   7947  hE (by decide)
  have hL7  := pow1024_lower_of_cert E (17 * 215) 12119 hE (by decide)
  have hL8  := pow1024_lower_of_cert E (9 * 59)   9269  hE (by decide)
  have hL9  := pow1024_lower_of_cert E (9 * 71)   9543  hE (by decide)
  have hL10 := pow1024_lower_of_cert E (11 * 103) 10389 hE (by decide)
  -- 10 modulus upper bounds `m_i^E ≤ 2^U_i`
  have hU1  := pow1024_upper_of_cert E 3   1624 hE (by decide)
  have hU2  := pow1024_upper_of_cert E 7   2875 hE (by decide)
  have hU3  := pow1024_upper_of_cert E 11  3543 hE (by decide)
  have hU4  := pow1024_upper_of_cert E 19  4350 hE (by decide)
  have hU5  := pow1024_upper_of_cert E 23  4633 hE (by decide)
  have hU6  := pow1024_upper_of_cert E 31  5074 hE (by decide)
  have hU7  := pow1024_upper_of_cert E 215 7935 hE (by decide)
  have hU8  := pow1024_upper_of_cert E 59  6024 hE (by decide)
  have hU9  := pow1024_upper_of_cert E 71  6298 hE (by decide)
  have hU10 := pow1024_upper_of_cert E 103 6847 hE (by decide)
  -- Rank-base upper bounds `t_i^E ≤ 2^Ut_i`
  have hT1  := pow1024_upper_of_cert E 2 1024 hE (by decide)
  have hT2  := hU1
  have hT3  := pow1024_upper_of_cert E 4  2048 hE (by decide)
  have hT4  := pow1024_upper_of_cert E 5  2378 hE (by decide)
  have hT6  := hU2
  have hT7  := pow1024_upper_of_cert E 17 4186 hE (by decide)
  have hT8  := pow1024_upper_of_cert E 9  3247 hE (by decide)
  have hT10 := hU3
  have liftL : ∀ {a l c k : Nat}, 2 ^ l ≤ a ^ E → 2 ^ (c * l * k) ≤ (a ^ (c * k)) ^ E := by
    intro a l c k h
    have h1 := Nat.pow_le_pow_left h (c * k)
    rw [← Nat.pow_mul, ← Nat.pow_mul] at h1; rw [← Nat.pow_mul]
    have e1 : l * (c * k) = c * l * k := by ac_rfl
    have e2 : E * (c * k) = c * k * E := by ac_rfl
    rwa [e1, e2] at h1
  have liftU : ∀ {a u c k : Nat}, a ^ E ≤ 2 ^ u → (a ^ (c * k)) ^ E ≤ 2 ^ (c * u * k) := by
    intro a u c k h
    have h1 := Nat.pow_le_pow_left h (c * k)
    rw [← Nat.pow_mul, ← Nat.pow_mul] at h1; rw [← Nat.pow_mul]
    have e1 : E * (c * k) = c * k * E := by ac_rfl
    have e2 : u * (c * k) = c * u * k := by ac_rfl
    rwa [e1, e2] at h1
  have liftU2 : ∀ {a u c k : Nat}, a ^ E ≤ 2 ^ u → (a ^ (2 * (c * k))) ^ E ≤ 2 ^ (2 * c * u * k) := by
    intro a u c k h
    have h1 := Nat.pow_le_pow_left h (2 * (c * k))
    rw [← Nat.pow_mul, ← Nat.pow_mul] at h1; rw [← Nat.pow_mul]
    have e1 : E * (2 * (c * k)) = 2 * (c * k) * E := by ac_rfl
    have e2 : u * (2 * (c * k)) = 2 * c * u * k := by ac_rfl
    rwa [e1, e2] at h1
  have combL : ∀ {l1 l2 a1 a2 : Nat}, 2 ^ l1 ≤ a1 ^ E → 2 ^ l2 ≤ a2 ^ E → 2 ^ (l1 + l2) ≤ (a1 * a2) ^ E := by
    intro l1 l2 a1 a2 h1 h2; rw [Nat.pow_add, Nat.mul_pow]; exact Nat.mul_le_mul h1 h2
  have combU : ∀ {u1 u2 a1 a2 : Nat}, a1 ^ E ≤ 2 ^ u1 → a2 ^ E ≤ 2 ^ u2 → (a1 * a2) ^ E ≤ 2 ^ (u1 + u2) := by
    intro u1 u2 a1 a2 h1 h2; rw [Nat.pow_add, Nat.mul_pow]; exact Nat.mul_le_mul h1 h2
  -- Lower bound on `(cfgsCard (compositeCfgs m))^E ≥ 2^(59178761 * m)`!
  have hCard_lb : 2 ^ (59178761 * m) ≤ (cfgsCard (compositeCfgs m)) ^ E := by
    have p1  := liftL (c := 2048) (k := m) hL1
    have p2  := liftL (c := 1291) (k := m) hL2
    have p3  := liftL (c := 1024) (k := m) hL3
    have p4  := liftL (c := 881)  (k := m) hL4
    have p5  := liftL (c := 881)  (k := m) hL5
    have p6  := liftL (c := 729)  (k := m) hL6
    have p7  := liftL (c := 500)  (k := m) hL7
    have p8  := liftL (c := 645)  (k := m) hL8
    have p9  := liftL (c := 645)  (k := m) hL9
    have p10 := liftL (c := 591)  (k := m) hL10
    have hmul := combL p1 (combL p2 (combL p3 (combL p4
      (combL p5 (combL p6 (combL p7 (combL p8 (combL p9 p10))))))))
    have hsum : 2048 * 2647 * m + (1291 * 4497 * m + (1024 * 5590 * m + (881 * 6727 * m +
        (881 * 7009 * m + (729 * 7947 * m + (500 * 12119 * m + (645 * 9269 * m +
        (645 * 9543 * m + 591 * 10389 * m)))))))) = 59178761 * m := by
      have hc : 2048 * 2647 + (1291 * 4497 + (1024 * 5590 + (881 * 6727 +
          (881 * 7009 + (729 * 7947 + (500 * 12119 + (645 * 9269 +
          (645 * 9543 + 591 * 10389)))))))) = 59178761 := by decide
      simp only [← Nat.add_mul, hc]
    rw [hsum] at hmul
    have hcs_eq : cfgsCard (compositeCfgs m) =
        (2 * 3) ^ (2048 * m) * ((3 * 7) ^ (1291 * m) * ((4 * 11) ^ (1024 * m) *
        ((5 * 19) ^ (881 * m) * ((5 * 23) ^ (881 * m) * ((7 * 31) ^ (729 * m) *
        ((17 * 215) ^ (500 * m) * ((9 * 59) ^ (645 * m) * ((9 * 71) ^ (645 * m) *
        (11 * 103) ^ (591 * m))))))))) := by
      simp [compositeCfgs, cfgsCard, paleyChain3, paleyChain7, paleyChain11, paleyChain19,
        paleyChain23, paleyChain31, naslundK17_215, paleyChain59, paleyChain71, paleyChain103]
    rwa [hcs_eq]
  -- Upper bound on `(scaleOf (m + 1))^E ≤ 2^(4096 + 78577842 * (m + 1))`!
  let k := m + 1
  have hM_ub : (cfgsMod (compositeCfgs k)) ^ E ≤ 2 ^ (76480690 * k) := by
    have q1  := liftU2 (c := 2048) (k := k) hU1
    have q2  := liftU2 (c := 1291) (k := k) hU2
    have q3  := liftU2 (c := 1024) (k := k) hU3
    have q4  := liftU2 (c := 881)  (k := k) hU4
    have q5  := liftU2 (c := 881)  (k := k) hU5
    have q6  := liftU2 (c := 729)  (k := k) hU6
    have q7  := liftU2 (c := 500)  (k := k) hU7
    have q8  := liftU2 (c := 645)  (k := k) hU8
    have q9  := liftU2 (c := 645)  (k := k) hU9
    have q10 := liftU2 (c := 591)  (k := k) hU10
    have hmul := combU q1 (combU q2 (combU q3 (combU q4
      (combU q5 (combU q6 (combU q7 (combU q8 (combU q9 q10))))))))
    have hsum : 2 * 2048 * 1624 * k + (2 * 1291 * 2875 * k + (2 * 1024 * 3543 * k + (2 * 881 * 4350 * k +
        (2 * 881 * 4633 * k + (2 * 729 * 5074 * k + (2 * 500 * 7935 * k + (2 * 645 * 6024 * k +
        (2 * 645 * 6298 * k + 2 * 591 * 6847 * k)))))))) = 76480690 * k := by
      have hc : 2 * 2048 * 1624 + (2 * 1291 * 2875 + (2 * 1024 * 3543 + (2 * 881 * 4350 +
          (2 * 881 * 4633 + (2 * 729 * 5074 + (2 * 500 * 7935 + (2 * 645 * 6024 +
          (2 * 645 * 6298 + 2 * 591 * 6847)))))))) = 76480690 := by decide
      simp only [← Nat.add_mul, hc]
    rw [hsum] at hmul
    have hM_eq : cfgsMod (compositeCfgs k) =
        3 ^ (2 * (2048 * k)) * (7 ^ (2 * (1291 * k)) * (11 ^ (2 * (1024 * k)) *
        (19 ^ (2 * (881 * k)) * (23 ^ (2 * (881 * k)) * (31 ^ (2 * (729 * k)) *
        (215 ^ (2 * (500 * k)) * (59 ^ (2 * (645 * k)) * (71 ^ (2 * (645 * k)) *
        103 ^ (2 * (591 * k)))))))))) := by
      simp [compositeCfgs, cfgsMod]
    rwa [hM_eq]
  have hR_ub : (cfgsRankBound (compositeCfgs k)) ^ E ≤ 2 ^ (4096 + 2097152 * k) := by
    have term_le : ∀ {t u c : Nat}, t ^ E ≤ 2 ^ u → c * u ≤ 2097152 → t ^ (c * k) ≤ 2 ^ (2048 * k) := by
      intro t u c ht hcu
      have h1 := liftU (c := c) (k := k) ht
      have h2 : c * u * k ≤ 2097152 * k := Nat.mul_le_mul_right k hcu
      have h3 : (t ^ (c * k)) ^ E ≤ (2 ^ (2048 * k)) ^ E := by
        rw [← Nat.pow_mul 2 (2048 * k) E]
        have e : 2048 * k * E = 2097152 * k := by rw [hE]; omega
        rw [e]; exact Nat.le_trans h1 (Nat.pow_le_pow_right (by decide) h2)
      exact (pow_le_pow_iff (by omega : 1 ≤ E)).mp h3
    have r1  : 2 ^ (2048 * k)  ≤ 2 ^ (2048 * k) := term_le hT1  (by omega)
    have r2  : 3 ^ (1291 * k)  ≤ 2 ^ (2048 * k) := term_le hT2  (by omega)
    have r3  : 4 ^ (1024 * k)  ≤ 2 ^ (2048 * k) := term_le hT3  (by omega)
    have r4  : 5 ^ (881 * k)   ≤ 2 ^ (2048 * k) := term_le hT4  (by omega)
    have r6  : 7 ^ (729 * k)   ≤ 2 ^ (2048 * k) := term_le hT6  (by omega)
    have r7  : 17 ^ (500 * k)  ≤ 2 ^ (2048 * k) := term_le hT7  (by omega)
    have r8  : 9 ^ (645 * k)   ≤ 2 ^ (2048 * k) := term_le hT8  (by omega)
    have r10 : 11 ^ (591 * k)  ≤ 2 ^ (2048 * k) := term_le hT10 (by omega)
    have h1_le : 1 ≤ 2 ^ (2048 * k) := Nat.pow_pos (by decide)
    have hR_le : cfgsRankBound (compositeCfgs k) ≤ 2 ^ (4 + 2048 * k) := by
      have hR_eq : cfgsRankBound (compositeCfgs k) =
          2 ^ (2048 * k) + (3 ^ (1291 * k) + (4 ^ (1024 * k) + (5 ^ (881 * k) +
          (5 ^ (881 * k) + (7 ^ (729 * k) + (17 ^ (500 * k) + (9 ^ (645 * k) +
          (9 ^ (645 * k) + (11 ^ (591 * k) + 1))))))))) := by
        simp [compositeCfgs, cfgsRankBound, paleyChain3, paleyChain7, paleyChain11, paleyChain19,
          paleyChain23, paleyChain31, naslundK17_215, paleyChain59, paleyChain71, paleyChain103]
      have h16 : 2 ^ (4 + 2048 * k) = 16 * 2 ^ (2048 * k) := by rw [Nat.pow_add]
      rw [hR_eq, h16]; omega
    have hpow := Nat.pow_le_pow_left hR_le E
    rw [← Nat.pow_mul] at hpow
    have e : (4 + 2048 * k) * E = 4096 + 2097152 * k := by rw [hE]; omega
    rwa [e] at hpow
  have hN_ub : (scaleOf (m + 1)) ^ E ≤ 2 ^ (4096 + 78577842 * k) := by
    unfold scaleOf
    have hm' := combU hM_ub hR_ub
    have e : 76480690 * k + (4096 + 2097152 * k) = 4096 + 78577842 * k := by omega
    rwa [e] at hm'
  -- Margin per `m`: `10000 * 59178761 - 7531 * 78577842 = 17,881,898`,
  -- overhead: `7531 * (4096 + 78577842) = 591,800,575,078 < 17,881,898 * 33095 = 591,801,414,310`!
  have hexp_lt : 7531 * (4096 + 78577842 * k) < 10000 * (59178761 * m) := by dsimp only [k]; omega
  have hE_lt : ((scaleOf (m + 1)) ^ 7531) ^ E < ((cfgsCard (compositeCfgs m)) ^ 10000) ^ E := by
    have hL : (scaleOf (m + 1)) ^ (7531 * E) ≤ 2 ^ (7531 * (4096 + 78577842 * k)) := by
      have h1 := Nat.pow_le_pow_left hN_ub 7531
      rw [← Nat.pow_mul (scaleOf (m + 1)) E 7531, ← Nat.pow_mul 2 (4096 + 78577842 * k) 7531,
          Nat.mul_comm E 7531, Nat.mul_comm (4096 + 78577842 * k) 7531] at h1
      exact h1
    have hR : 2 ^ (10000 * (59178761 * m)) ≤ (cfgsCard (compositeCfgs m)) ^ (10000 * E) := by
      have h1 := Nat.pow_le_pow_left hCard_lb 10000
      rw [← Nat.pow_mul 2 (59178761 * m) 10000, ← Nat.pow_mul (cfgsCard (compositeCfgs m)) E 10000,
          Nat.mul_comm (59178761 * m) 10000, Nat.mul_comm E 10000] at h1
      exact h1
    rw [← Nat.pow_mul (scaleOf (m + 1)) 7531 E, ← Nat.pow_mul (cfgsCard (compositeCfgs m)) 10000 E]
    exact Nat.lt_of_le_of_lt hL (Nat.lt_of_lt_of_le (Nat.pow_lt_pow_right (a := 2) (by decide) hexp_lt) hR)
  exact nat_lt_of_pow_lt_pow hE_lt

/-- **ALL-INTEGER COMPOSITE KRACHUN + NASLUND `K₁₇` FURSTENBERG–SÁRKÖZY BREAKTHROUGH (`0.7531 > 0.752796 > 3/4`):**
    There exists an explicit threshold `N₀ = scaleOf 33095` such that for EVERY SINGLE INTEGER
    `N ≥ N₀`, there exists a square-difference-free subset `A ⊆ [0, N)` satisfying:
      1. `N ^ 7531 < (countRange A N) ^ 10000` (exponent `> 0.7531`, beating Krachun's 10-prime limit `0.752796`!),
      2. `N ^ 753  < (countRange A N) ^ 1000`  (exponent `> 0.753`), AND
      3. `N ^ 3    < (countRange A N) ^ 4`     (shattering Ruzsa's 1984 `3/4` barrier for ALL `N ≥ N₀`!).
    Zero Mathlib, zero `Real`, zero `native_decide`, zero `sorry`, standard Lean 4 axioms only! -/
theorem sarkozy_all_N_beats_krachun_07531 :
    ∃ N₀ : Nat, ∀ N : Nat, N₀ ≤ N →
      ∃ A : Nat → Bool,
        SquareDiffFree N A ∧
        N ^ 7531 < (countRange A N) ^ 10000 ∧
        N ^ 753 < (countRange A N) ^ 1000 ∧
        N ^ 3 < (countRange A N) ^ 4 := by
  refine ⟨scaleOf 33095, fun N hN => ?_⟩
  obtain ⟨m, hm, hNm_le, hN_lt⟩ := exists_bracket scaleOf scaleOf_strict_mono 33095 N hN
  have hv : ValidCfgs (compositeCfgs m) := compositeCfgs_valid m
  obtain ⟨hsdf_m, hcard_m⟩ := composite_glued_set_square_diff_free (compositeCfgs m) hv
  let M := cfgsMod (compositeCfgs m)
  let Nm := scaleOf m
  let Am : Nat → Bool := fun z =>
    cfgsInCRT (compositeCfgs m) (z % M) && decide (z / M = cfgsTotalRank (compositeCfgs m) (z % M))
  let A : Nat → Bool := fun z => decide (z < Nm) && Am z
  have hA_sdf : SquareDiffFree N A := by
    intro x y hxy _ hAx hAy s
    have hx := (Bool.and_eq_true _ _).mp hAx
    have hy := (Bool.and_eq_true _ _).mp hAy
    exact hsdf_m x y hxy (of_decide_eq_true hy.1) hx.2 hy.2 s
  have hA_card : countRange A N = cfgsCard (compositeCfgs m) := by
    have hsplit : countRange A N = countRange A Nm := by
      have hdiff : ∀ d, countRange A (Nm + d) = countRange A Nm := by
        intro d; induction d with
        | zero => rfl
        | succ r ihr =>
          change countRange A ((Nm + r) + 1) = countRange A Nm
          simp only [countRange, ihr]
          have hfalse : A (Nm + r) = false := by
            have hnot : ¬(Nm + r < Nm) := by omega
            simp [A, hnot]
          simp [hfalse]
      have hEq : N = Nm + (N - Nm) := by omega
      rw [hEq]; exact hdiff (N - Nm)
    rw [hsplit]
    have hcongr : countRange A Nm = countRange Am Nm :=
      countRange_congr (fun z hz => by simp [A, hz])
    rw [hcongr]; exact hcard_m
  have h7531 : N ^ 7531 < (countRange A N) ^ 10000 := by
    rw [hA_card]
    exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_left (Nat.le_of_lt hN_lt) 7531)
      (composite_next_scale_lt_card_7531 m hm)
  have hN_pos : 1 ≤ N := by
    have hNm_pos : 0 < Nm := Nat.mul_pos (cfgsMod_pos hv) (by simp only [compositeCfgs, cfgsRankBound]; omega)
    omega
  have h753 : N ^ 753 < (countRange A N) ^ 1000 :=
    pow_lt_of_scaled (N := N) (C := countRange A N) (a := 753) (b := 1000) (k := 10) (d := 1) (A := 7531) (B := 10000)
      hN_pos (by decide) (by decide) h7531
  have h34 : N ^ 3 < (countRange A N) ^ 4 :=
    pow_lt_of_scaled (N := N) (C := countRange A N) (a := 3) (b := 4) (k := 250) (d := 3) (A := 753) (B := 1000)
      hN_pos (by decide) (by decide) h753
  exact ⟨A, hA_sdf, h7531, h753, h34⟩

end CrownSweep.SarkozyCompositeLift
