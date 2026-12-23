/-
Copyright (c) 2026 Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648).
Licensed under Apache-2.0.

CrownSweep.ErdosMultiplicationTable — World-First Zero-Mathlib Lean 4 Formalization
of Erdős's (1955) Multiplication Table Theorem:
  M(X, Y) = |{ a * b : 1 ≤ a ≤ X, 1 ≤ b ≤ Y }| = o(X * Y).

Proof architecture (100% elementary Nat/Int, zero Real, zero log/exp, zero Mathlib):
  1. Erdős's (1938) elementary squarefree × square decomposition proving that the
     prime harmonic sum ∑_{q ∈ P} 1/q is unbounded (`exists_primes_harmonic_ge`).
  2. Turán's (1934) second-moment variance bound on ω_P(n) (`turan_variance_bound`)
     and Chebyshev concentration (`turan_small_omega_bound`).
  3. Elementary telescoping ∑_{q ∈ P} 1/q² ≤ 1 and first-moment control of
     ω_P(gcd(a, b)) (`gcd_omega_tail_bound`).
  4. Pure-Nat binomial proof of (n + 1)^n ≤ 3 * n^n and the (2Q)-th-power
     exponential-moment tail bound `exp_moment_omega_tail` comparing (3/2)^3 = 27/8
     against 3 = 24/8 (exact geometric ratio (8/9)^k with zero real analysis).
  5. Main Theorem `erdos_multiplication_table_zero_density`:
       ∀ a b > 0, ∃ N₀, ∀ X ≥ N₀, ∀ Y ≥ N₀, b * multTableSize X Y ≤ a * (X * Y).
  6. Explicit elementary 2-sieve bound `multTableSize_le_three_quarters`:
       4 * multTableSize X Y ≤ 3 * X * Y + 2 * (X + Y).
-/
import CrownSweep.Core

namespace CrownSweep.ErdosMultiplicationTable

open CrownSweep.Core

/-! ### 1. Definition of the Integer Multiplication Table `M(X, Y)` -/

def multTableList (X Y : Nat) : List Nat :=
  (interval1 X).flatMap fun a => (interval1 Y).map fun b => a * b

def multTableSize (X Y : Nat) : Nat :=
  (dedup (multTableList X Y)).length

theorem mem_multTableList_iff (X Y z : Nat) :
    z ∈ multTableList X Y ↔ ∃ a b : Nat, 1 ≤ a ∧ a ≤ X ∧ 1 ≤ b ∧ b ≤ Y ∧ a * b = z := by
  simp only [multTableList, List.mem_flatMap, List.mem_map, mem_interval1_iff]
  constructor
  · rintro ⟨a, ⟨ha1, haX⟩, b, ⟨hb1, hbY⟩, hab⟩
    exact ⟨a, b, ha1, haX, hb1, hbY, hab⟩
  · rintro ⟨a, b, ha1, haX, hb1, hbY, hab⟩
    exact ⟨a, ⟨ha1, haX⟩, b, ⟨hb1, hbY⟩, hab⟩

theorem multTableSize_le_mul (X Y : Nat) : multTableSize X Y ≤ X * Y := by
  unfold multTableSize multTableList
  calc (dedup ((interval1 X).flatMap fun a => (interval1 Y).map fun b => a * b)).length
      ≤ ((interval1 X).flatMap fun a => (interval1 Y).map fun b => a * b).length :=
        length_dedup_le_length _
    _ = listSum ((interval1 X).map fun a => ((interval1 Y).map fun b => a * b).length) := by
        have hlen : ∀ L : List Nat,
            (L.flatMap fun a => (interval1 Y).map fun b => a * b).length =
            listSum (L.map fun a => ((interval1 Y).map fun b => a * b).length) := by
          intro L; induction L with
          | nil => rfl
          | cons x xs ih => simp [List.flatMap_cons, listSum_cons, ih]
        exact hlen (interval1 X)
    _ = listSum ((interval1 X).map fun _ => Y) := by
        congr 1; apply List.map_congr_left; intro a _; simp [length_interval1]
    _ = X * Y := by rw [listSum_map_const, length_interval1]

/-- Quick explicit 2-sieve bound: even `a` with `b ≤ Y/2` collides with `(a/2) * (2*b)`. -/
theorem multTableSize_two_sieve (X Y : Nat) :
    multTableSize X Y ≤ X * Y - (X / 2) * (Y / 2) := by
  -- Every product a * b in multTableList X Y is also in the pruned list where we drop
  -- all pairs (a, b) with 2 ∣ a and b ≤ Y / 2 (since (a/2) ∈ [1, X] and 2*b ∈ [1, Y]!).
  let pairs := (interval1 X).flatMap fun a => (interval1 Y).map fun b => (a, b)
  let dropPred : Nat × Nat → Bool := fun p => (p.1 % 2 == 0) && decide (p.2 ≤ Y / 2)
  let kept := pairs.filter fun p => !dropPred p
  have hsub : ∀ z ∈ multTableList X Y, z ∈ kept.map fun p => p.1 * p.2 := by
    intro z hz
    rcases (mem_multTableList_iff X Y z).mp hz with ⟨a, b, ha1, haX, hb1, hbY, rfl⟩
    -- Repeatedly halve a and double b while a is even and 2*b ≤ Y!
    have hrec : ∀ k a b, a ≤ k → 1 ≤ a → a ≤ X → 1 ≤ b → b ≤ Y →
        ∃ a' b', 1 ≤ a' ∧ a' ≤ X ∧ 1 ≤ b' ∧ b' ≤ Y ∧ a' * b' = a * b ∧
          !(a' % 2 == 0 && decide (b' ≤ Y / 2)) = true := by
      intro k
      induction k with
      | zero => intro a _ hak ha1; omega
      | succ k ih =>
        intro a b hak ha1 haX hb1 hbY
        by_cases hcond : a % 2 = 0 ∧ b ≤ Y / 2
        · have ha2 : 1 ≤ a / 2 := by omega
          have ha2k : a / 2 ≤ k := by omega
          have hb2 : 2 * b ≤ Y := by omega
          rcases ih (a / 2) (2 * b) ha2k ha2 (by omega) (by omega) hb2 with
            ⟨a', b', h1, h2, h3, h4, heq, hkeep⟩
          refine ⟨a', b', h1, h2, h3, h4, ?_, hkeep⟩
          have hmul : (a / 2) * (2 * b) = a * b := by
            have hae : 2 * (a / 2) = a := by omega
            calc (a / 2) * (2 * b) = (2 * (a / 2)) * b := by rw [Nat.mul_left_comm, Nat.mul_assoc]
              _ = a * b := by rw [hae]
          rw [heq, hmul]
        · refine ⟨a, b, ha1, haX, hb1, hbY, rfl, ?_⟩
          cases h1 : (a % 2 == 0)
          · simp
          · cases h2 : decide (b ≤ Y / 2)
            · simp
            · exfalso
              exact hcond ⟨beq_iff_eq.mp h1, of_decide_eq_true h2⟩
    rcases hrec a a b (Nat.le_refl a) ha1 haX hb1 hbY with
      ⟨a', b', h1, h2, h3, h4, heq, hkeep⟩
    rw [List.mem_map]
    refine ⟨(a', b'), ?_, heq⟩
    rw [List.mem_filter]
    refine ⟨?_, hkeep⟩
    simp only [pairs, List.mem_flatMap, List.mem_map, mem_interval1_iff]
    exact ⟨a', ⟨h1, h2⟩, b', ⟨h3, h4⟩, rfl⟩
  have hle1 : multTableSize X Y ≤ kept.length := by
    calc multTableSize X Y
        ≤ (kept.map fun p => p.1 * p.2).length := length_dedup_le_of_subset hsub
      _ = kept.length := List.length_map _
  -- Compute pairs.length = X * Y and (pairs.filter dropPred).length = (X / 2) * (Y / 2)!
  have hlen_pairs : pairs.length = X * Y := by
    have haux : ∀ L : List Nat, (L.flatMap fun a => (interval1 Y).map fun b => (a, b)).length =
        L.length * Y := by
      intro L
      induction L with
      | nil => simp
      | cons x xs ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_map, length_interval1,
          List.length_cons, ih, Nat.succ_mul, Nat.add_comm]
    rw [haux (interval1 X), length_interval1]
  have hlen_drop : (pairs.filter dropPred).length = (X / 2) * (Y / 2) := by
    have haux : ∀ L : List Nat,
        ((L.flatMap fun a => (interval1 Y).map fun b => (a, b)).filter dropPred).length =
        (L.filter fun a => a % 2 == 0).length * ((interval1 Y).filter fun b => decide (b ≤ Y / 2)).length := by
      intro L
      induction L with
      | nil => simp
      | cons a as ih =>
        simp only [List.flatMap_cons, List.filter_append, List.length_append, ih, List.filter_cons]
        cases ha : (a % 2 == 0)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hempty : (((interval1 Y).map fun b => (a, b)).filter dropPred).length = 0 := by
            have h0 : ∀ M : List Nat, ((M.map fun b => (a, b)).filter dropPred).length = 0 := by
              intro M; induction M with
              | nil => rfl
              | cons b bs ihM => simp [dropPred, ha, ihM]
            exact h0 (interval1 Y)
          omega
        · simp only [↓reduceIte, List.length_cons, Nat.succ_mul]
          have hcnt : ∀ M : List Nat,
              ((M.map fun b => (a, b)).filter dropPred).length =
              (M.filter fun b => decide (b ≤ Y / 2)).length := by
            intro M; induction M with
            | nil => rfl
            | cons b bs ihM =>
              simp only [List.map_cons, List.filter_cons]
              have hdp : dropPred (a, b) = decide (b ≤ Y / 2) := by simp [dropPred, ha]
              rw [hdp]
              cases decide (b ≤ Y / 2) <;> simp [ihM]
          rw [hcnt (interval1 Y), Nat.add_comm]
    rw [haux (interval1 X), count_multiples_interval1 X 2 (by decide)]
    have hY : ((interval1 Y).filter fun b => decide (b ≤ Y / 2)).length = Y / 2 := by
      have hsub1 : ∀ x ∈ (interval1 Y).filter (fun b => decide (b ≤ Y / 2)), x ∈ interval1 (Y / 2) := by
        intro x hx
        rw [List.mem_filter, mem_interval1_iff] at hx
        exact (mem_interval1_iff _ _).mpr ⟨hx.1.1, of_decide_eq_true hx.2⟩
      have hsub2 : ∀ x ∈ interval1 (Y / 2), x ∈ (interval1 Y).filter (fun b => decide (b ≤ Y / 2)) := by
        intro x hx
        have hx' := (mem_interval1_iff _ _).mp hx
        rw [List.mem_filter, mem_interval1_iff]
        exact ⟨⟨hx'.1, by omega⟩, decide_eq_true hx'.2⟩
      have hnd1 : ((interval1 Y).filter fun b => decide (b ≤ Y / 2)).Nodup :=
        nodup_filter _ (nodup_interval1 Y)
      have h1 := length_le_of_subset_nodup hnd1 hsub1
      have h2 := length_le_of_subset_nodup (nodup_interval1 (Y / 2)) hsub2
      rw [length_interval1] at h1 h2
      omega
    rw [hY]
  have hsum := length_filter_add_neg pairs dropPred
  have hkept_eq : kept.length + (X / 2) * (Y / 2) = X * Y := by
    have h1 : kept.length = (pairs.filter fun p => !dropPred p).length := rfl
    rw [h1, ← hlen_drop, ← hlen_pairs]; omega
  omega

/-! ### 2. Erdős's (1938) Elementary Divergence of `∑_{q prime} 1/q` -/

def omegaP (P : List Nat) (n : Nat) : Nat :=
  (P.filter fun q => n % q == 0).length

def harmonicNum (P : List Nat) : Nat :=
  let Q := listProd P
  listSum (P.map fun q => Q / q)

theorem listProd_append_aux (A B : List Nat) : listProd (A ++ B) = listProd A * listProd B := by
  induction A with
  | nil => simp [listProd]
  | cons x xs ih => simp [listProd_cons, ih, Nat.mul_assoc]

theorem harmonicNum_append (A B : List Nat)
    (hA : ∀ q ∈ A, 0 < q) (hB : ∀ q ∈ B, 0 < q) :
    harmonicNum (A ++ B) = harmonicNum A * listProd B + harmonicNum B * listProd A := by
  unfold harmonicNum
  dsimp only
  rw [listProd_append_aux, List.map_append, listSum_append]
  congr 1
  · rw [← listSum_map_mul_right]
    congr 1; apply List.map_congr_left
    intro q hq
    have hdvd : q ∣ listProd A := mem_dvd_listProd hq
    rcases hdvd with ⟨k, hk⟩
    have hq0 := hA q hq
    rw [hk, Nat.mul_assoc, Nat.mul_div_cancel_left _ hq0, Nat.mul_div_cancel_left _ hq0]
  · rw [← listSum_map_mul_right]
    congr 1; apply List.map_congr_left
    intro q hq
    have hdvd : q ∣ listProd B := mem_dvd_listProd hq
    rcases hdvd with ⟨k, hk⟩
    have hq0 := hB q hq
    rw [hk, Nat.mul_left_comm (listProd A) q k, Nat.mul_div_cancel_left _ hq0,
      Nat.mul_div_cancel_left _ hq0, Nat.mul_comm]

theorem listProd_append (A B : List Nat) : listProd (A ++ B) = listProd A * listProd B := by
  induction A with
  | nil => simp [listProd]
  | cons x xs ih => simp [listProd_cons, ih, Nat.mul_assoc]

/-- Smallest divisor `≥ 2` of `n ≥ 2` is prime. -/
theorem exists_prime_dvd {n : Nat} (hn : 2 ≤ n) : ∃ p, IsPrime p ∧ p ∣ n := by
  -- Constructive strong induction on n!
  have haux : ∀ m n, n ≤ m → 2 ≤ n → ∃ p, IsPrime p ∧ p ∣ n := by
    intro m
    induction m with
    | zero => intro n hnm hn; omega
    | succ m ih =>
      intro n hnm hn
      cases hpr : isPrimeDec n
      · -- Composite: find a proper divisor d in [2, n-1]
        have hnot : ¬ IsPrime n := fun hp => by
          have := (isPrimeDec_iff n).mpr hp; rw [hpr] at this; cases this
        -- Check hasDivisorFrom n 2 n = true
        have hhd : hasDivisorFrom n 2 n = true := by
          unfold isPrimeDec at hpr
          have hnlt : ¬ (n < 2) := by omega
          simp only [hnlt, ↓reduceIte] at hpr
          cases hd : hasDivisorFrom n 2 n
          · rw [hd] at hpr; cases hpr
          · rfl
        have hfind : ∀ d fuel, hasDivisorFrom n d fuel = true → ∃ k, d ≤ k ∧ k < n ∧ k ∣ n := by
          intro d fuel
          induction fuel generalizing d with
          | zero => intro h; cases h
          | succ f ihf =>
            intro h
            simp only [hasDivisorFrom] at h
            by_cases hdn : d ≥ n
            · simp [hdn] at h
            · simp only [hdn, ↓reduceIte] at h
              by_cases hm : n % d = 0
              · exact ⟨d, Nat.le_refl d, by omega, Nat.dvd_of_mod_eq_zero hm⟩
              · have hbf : (n % d == 0) = false := beq_false_of_ne hm
                simp only [hbf, Bool.false_eq_true, ↓reduceIte] at h
                rcases ihf (d + 1) h with ⟨k, hk1, hk2, hkd⟩
                exact ⟨k, by omega, hk2, hkd⟩
        rcases hfind 2 n hhd with ⟨d, hd2, hdn, hdd⟩
        rcases ih d (by omega) hd2 with ⟨p, hp, hpd⟩
        exact ⟨p, hp, Nat.dvd_trans hpd hdd⟩
      · exact ⟨n, (isPrimeDec_iff n).mp hpr, Nat.dvd_refl n⟩
  exact haux n n (Nat.le_refl n) hn

/-- Every positive integer `n` factors constructively as `a^2 * b` with `b` squarefree
    (no prime square divides `b`). -/
def extractSqPart (n : Nat) : Nat → Nat × Nat
  | 0 => (1, n)
  | fuel + 1 =>
    match (interval1 (Nat.sqrt n)).find? (fun d => 2 ≤ d && n % (d * d) == 0) with
    | none => (1, n)
    | some d =>
      let (a, b) := extractSqPart (n / (d * d)) fuel
      (d * a, b)

theorem extractSqPart_spec (n fuel : Nat) (hn : 1 ≤ n) (hfuel : n ≤ fuel) :
    let ab := extractSqPart n fuel
    1 ≤ ab.1 ∧ 1 ≤ ab.2 ∧ ab.1 * ab.1 * ab.2 = n ∧
    ∀ p, IsPrime p → ¬ (p * p ∣ ab.2) := by
  induction fuel generalizing n with
  | zero => omega
  | succ f ih =>
    simp only [extractSqPart]
    cases hf : (interval1 (Nat.sqrt n)).find? (fun d => 2 ≤ d && n % (d * d) == 0) with
    | none =>
      refine ⟨Nat.le_refl 1, hn, by simp, fun p hp hpp => ?_⟩
      have hple : p * p ≤ n := Nat.le_of_dvd (by omega) hpp
      have hpsq : p ≤ Nat.sqrt n := le_sqrt_of_sq_le hple
      have hmem : p ∈ interval1 (Nat.sqrt n) := (mem_interval1_iff _ _).mpr ⟨by have := hp.1; omega, hpsq⟩
      have hfalse := List.find?_eq_none.mp hf p hmem
      have hpred : (decide (2 ≤ p) && (n % (p * p) == 0)) = true := by
        rw [Bool.and_eq_true]
        exact ⟨decide_eq_true hp.1, beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hpp)⟩
      exact hfalse hpred
    | some d =>
      have hmem := List.mem_of_find?_eq_some hf
      have hpred := List.find?_some hf
      rw [Bool.and_eq_true] at hpred
      have hd2 : 2 ≤ d := of_decide_eq_true hpred.1
      have hdvd : d * d ∣ n := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hpred.2)
      have hd2ge : 4 ≤ d * d := Nat.mul_le_mul hd2 hd2
      have hq1 : 1 ≤ n / (d * d) := by
        have hle := Nat.le_of_dvd (by omega) hdvd
        exact Nat.div_pos hle (by omega)
      have hqltn : n / (d * d) < n := Nat.div_lt_self (by omega) (by omega)
      have hrec := ih (n / (d * d)) hq1 (by omega)
      dsimp only at hrec ⊢
      rcases hrec with ⟨ha1, hb1, heq, hsf⟩
      refine ⟨Nat.mul_pos (by omega) ha1, hb1, ?_, hsf⟩
      have hmul : (d * (extractSqPart (n / (d * d)) f).1) * (d * (extractSqPart (n / (d * d)) f).1) *
          (extractSqPart (n / (d * d)) f).2 =
          (d * d) * ((extractSqPart (n / (d * d)) f).1 * (extractSqPart (n / (d * d)) f).1 *
            (extractSqPart (n / (d * d)) f).2) := by
        ac_rfl
      rw [hmul, heq, Nat.mul_div_cancel' hdvd]

/-- Subsets (sublists) of a finite list `L`, of exact cardinality `2^L.length`. -/
def sublists {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => sublists xs ++ (sublists xs).map (x :: ·)

theorem length_sublists {α : Type} (L : List α) : (sublists L).length = 2 ^ L.length := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [sublists, List.length_append, List.length_map, ih, List.length_cons, Nat.pow_succ]
    omega

theorem mem_sublists_filter {α : Type} (L : List α) (p : α → Bool) :
    L.filter p ∈ sublists L := by
  induction L with
  | nil => simp [sublists]
  | cons x xs ih =>
    simp only [List.filter_cons, sublists, List.mem_append, List.mem_map]
    cases p x
    · exact Or.inl ih
    · exact Or.inr ⟨xs.filter p, ih, rfl⟩

/-- Every squarefree `K`-smooth positive integer equals `listProd (P.filter (· ∣ b))`
    where `P = (interval1 K).filter isPrimeDec`. -/
theorem sqfree_smooth_eq_prod (K b : Nat) (hb1 : 1 ≤ b)
    (hsf : ∀ p, IsPrime p → ¬ (p * p ∣ b))
    (hsmooth : ∀ p, IsPrime p → p ∣ b → p ≤ K) :
    b = listProd (((interval1 K).filter isPrimeDec).filter fun p => b % p == 0) := by
  let P := (interval1 K).filter isPrimeDec
  have hP_nd : P.Nodup := nodup_filter _ (nodup_interval1 K)
  have hP_pr : ∀ q ∈ P, IsPrime q := fun q hq => (isPrimeDec_iff q).mp (List.mem_filter.mp hq).2
  let S := P.filter fun p => b % p == 0
  have hS_nd : S.Nodup := nodup_filter _ hP_nd
  have hS_pr : ∀ q ∈ S, IsPrime q := fun q hq => hP_pr q (List.mem_filter.mp hq).1
  have hS_dvd : ∀ q ∈ S, q ∣ b := fun q hq => Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp (List.mem_filter.mp hq).2)
  have hprod_dvd : listProd S ∣ b := prod_dvd_of_pairwise_primes hS_nd hS_pr hS_dvd
  rcases hprod_dvd with ⟨r, hr⟩
  have hprod_pos : 0 < listProd S := listProd_pos (fun q hq => isPrime_pos (hS_pr q hq))
  have hr1 : 1 ≤ r := by
    by_cases hz : r = 0
    · subst hz; simp at hr; omega
    · omega
  by_cases hr_gt : 2 ≤ r
  · exfalso
    rcases exists_prime_dvd hr_gt with ⟨p, hp, hpr⟩
    have hpb : p ∣ b := by rw [hr]; exact Nat.dvd_mul_left_of_dvd hpr _
    have hpK : p ≤ K := hsmooth p hp hpb
    have hpP : p ∈ P := by
      rw [List.mem_filter]
      exact ⟨(mem_interval1_iff K p).mpr ⟨by have := hp.1; omega, hpK⟩, (isPrimeDec_iff p).mpr hp⟩
    have hpS : p ∈ S := by
      rw [List.mem_filter]
      exact ⟨hpP, beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hpb)⟩
    have hpProd : p ∣ listProd S := mem_dvd_listProd hpS
    have hpp : p * p ∣ b := by rw [hr]; exact Nat.mul_dvd_mul hpProd hpr
    exact hsf p hp hpp
  · have hr_eq : r = 1 := by omega
    calc b = listProd S * r := hr
      _ = listProd S * 1 := by rw [hr_eq]
      _ = listProd S := Nat.mul_one _

/-- **Erdős (1938) Tail Lemma:** For every threshold `K`, there exists a finite `Nodup` list
    of primes `P'` all strictly greater than `K` with `2 * harmonicNum P' ≥ listProd P'`. -/
theorem exists_prime_tail_half (K : Nat) :
    ∃ P' : List Nat, P'.Nodup ∧ (∀ q ∈ P', IsPrime q ∧ K < q) ∧
      listProd P' ≤ 2 * harmonicNum P' := by
  let N := 2 ^ (2 * K + 4)
  have hNpos : 1 ≤ N := Nat.one_le_pow _ _ (by decide)
  let P_le := (interval1 K).filter isPrimeDec
  let P' := (interval1 N).filter fun q => isPrimeDec q && decide (K < q)
  have hP'_nd : P'.Nodup := nodup_filter _ (nodup_interval1 N)
  have hP'_spec : ∀ q ∈ P', IsPrime q ∧ K < q := by
    intro q hq
    rw [List.mem_filter, Bool.and_eq_true] at hq
    exact ⟨(isPrimeDec_iff q).mp hq.2.1, of_decide_eq_true hq.2.2⟩
  refine ⟨P', hP'_nd, hP'_spec, ?_⟩
  -- Split interval1 N into (has prime divisor > K) and (K-smooth).
  let hasBig : Nat → Bool := fun n => P'.any fun q => n % q == 0
  let bigList := (interval1 N).filter hasBig
  let smoothList := (interval1 N).filter fun n => !hasBig n
  have hsplit : bigList.length + smoothList.length = N := by
    have := length_filter_add_neg (interval1 N) hasBig
    rwa [length_interval1] at this
  -- 1. Upper bound on smoothList.length ≤ 2^(K + 2) * 2^K = 2^(2K + 2) = N / 4!
  let smoothPairs := (interval1 (Nat.sqrt N)).flatMap fun a =>
    (sublists P_le).map fun S => a * a * listProd S
  have hsmooth_sub : ∀ n ∈ smoothList, n ∈ smoothPairs := by
    intro n hn
    rw [List.mem_filter, mem_interval1_iff] at hn
    have hn1 : 1 ≤ n := hn.1.1
    have hnN : n ≤ N := hn.1.2
    have hnoBig : ∀ q ∈ P', ¬ (q ∣ n) := by
      intro q hq hdvd
      have htrue : hasBig n = true := by
        simp only [hasBig, List.any_eq_true]
        exact ⟨q, hq, beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hdvd)⟩
      rw [htrue] at hn; cases hn.2
    have hfac := extractSqPart_spec n n hn1 (Nat.le_refl n)
    dsimp only at hfac
    rcases hfac with ⟨ha1, hb1, heq, hsf⟩
    have ha_sq : (extractSqPart n n).1 ≤ Nat.sqrt N := by
      apply le_sqrt_of_sq_le
      have h1 : (extractSqPart n n).1 * (extractSqPart n n).1 ≤ n := by
        calc (extractSqPart n n).1 * (extractSqPart n n).1
            ≤ (extractSqPart n n).1 * (extractSqPart n n).1 * (extractSqPart n n).2 :=
              Nat.le_mul_of_pos_right _ (by omega)
          _ = n := heq
      exact Nat.le_trans h1 hnN
    have hbsmooth : ∀ p, IsPrime p → p ∣ (extractSqPart n n).2 → p ≤ K := by
      intro p hp hpb
      rcases Nat.lt_or_ge K p with hgt | hle
      · exfalso
        have hpn : p ∣ n := by rw [← heq]; exact Nat.dvd_mul_left_of_dvd hpb _
        have hpN : p ≤ N := Nat.le_trans (Nat.le_of_dvd (by omega) hpn) hnN
        have hpP' : p ∈ P' := by
          rw [List.mem_filter, Bool.and_eq_true]
          exact ⟨(mem_interval1_iff N p).mpr ⟨by have := hp.1; omega, hpN⟩,
                 (isPrimeDec_iff p).mpr hp, decide_eq_true hgt⟩
        exact hnoBig p hpP' hpn
      · exact hle
    have hb_eq := sqfree_smooth_eq_prod K (extractSqPart n n).2 hb1 hsf hbsmooth
    simp only [smoothPairs, List.mem_flatMap, List.mem_map, mem_interval1_iff]
    refine ⟨(extractSqPart n n).1, ⟨ha1, ha_sq⟩, P_le.filter (fun p => (extractSqPart n n).2 % p == 0),
      mem_sublists_filter P_le _, ?_⟩
    rw [← hb_eq, heq]
  have hsmooth_nd : smoothList.Nodup := nodup_filter _ (nodup_interval1 N)
  have hsmooth_le : smoothList.length ≤ Nat.sqrt N * 2 ^ P_le.length := by
    have h1 := length_le_of_subset_nodup hsmooth_nd hsmooth_sub
    have hlen_sp : smoothPairs.length = Nat.sqrt N * 2 ^ P_le.length := by
      have haux : ∀ L : List Nat,
          (L.flatMap fun a => (sublists P_le).map fun S => a * a * listProd S).length =
          L.length * 2 ^ P_le.length := by
        intro L; induction L with
        | nil => simp
        | cons x xs ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_map, length_sublists,
            List.length_cons, ih, Nat.succ_mul, Nat.add_comm]
      rw [haux (interval1 (Nat.sqrt N)), length_interval1]
    omega
  have hsqrtN : Nat.sqrt N = 2 ^ (K + 2) := by
    have hsq : 2 ^ (K + 2) * 2 ^ (K + 2) = N := by
      simp only [N, ← Nat.pow_add]
      congr 1; omega
    rw [← hsq, sqrt_sq_eq]
  have hPle_le : P_le.length ≤ K := by
    calc P_le.length ≤ (interval1 K).length := length_filter_le_length _ _
      _ = K := length_interval1 K
  have hsmooth_small : 2 * smoothList.length ≤ N := by
    calc 2 * smoothList.length
        ≤ 2 * (Nat.sqrt N * 2 ^ P_le.length) := Nat.mul_le_mul_left 2 hsmooth_le
      _ ≤ 2 * (2 ^ (K + 2) * 2 ^ K) := by
          rw [hsqrtN]
          exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hPle_le))
      _ = 2 ^ (2 * K + 3) := by
          rw [← Nat.pow_add, ← Nat.pow_succ']
          congr 1; omega
      _ ≤ 2 ^ (2 * K + 4) := Nat.pow_le_pow_right (by decide) (by omega)
  have hbig_ge : N ≤ 2 * bigList.length := by omega
  -- 2. Upper bound on bigList.length ≤ listSum (P'.map fun q => N / q)!
  have hbig_le : bigList.length ≤ listSum (P'.map fun q => N / q) := by
    have hsub : ∀ n ∈ bigList, n ∈ P'.flatMap fun q => (interval1 N).filter fun x => x % q == 0 := by
      intro n hn
      rw [List.mem_filter] at hn
      simp only [hasBig, List.any_eq_true] at hn
      rcases hn.2 with ⟨q, hq, hmod⟩
      rw [List.mem_flatMap]
      exact ⟨q, hq, List.mem_filter.mpr ⟨hn.1, hmod⟩⟩
    have hnd : bigList.Nodup := nodup_filter _ (nodup_interval1 N)
    have h1 := length_le_of_subset_nodup hnd hsub
    have hlen : (P'.flatMap fun q => (interval1 N).filter fun x => x % q == 0).length =
        listSum (P'.map fun q => N / q) := by
      have haux : ∀ L : List Nat, (∀ q ∈ L, 0 < q) →
          (L.flatMap fun q => (interval1 N).filter fun x => x % q == 0).length =
          listSum (L.map fun q => N / q) := by
        intro L hpos
        induction L with
        | nil => rfl
        | cons q qs ih =>
          simp only [List.flatMap_cons, List.length_append, List.map_cons, listSum_cons]
          rw [count_multiples_interval1 N q (hpos q (List.mem_cons_self ..)),
              ih (fun r hr => hpos r (List.mem_cons_of_mem q hr))]
      exact haux P' (fun q hq => isPrime_pos (hP'_spec q hq).1)
    omega
  -- 3. Multiply by Q' = listProd P': Q' * (N / q) ≤ N * (Q' / q)!
  let Q' := listProd P'
  have hmul_sum : Q' * listSum (P'.map fun q => N / q) ≤ N * harmonicNum P' := by
    unfold harmonicNum
    dsimp only
    rw [← listSum_map_mul_left, ← listSum_map_mul_left]
    apply listSum_map_le
    intro q hq
    have hq0 : 0 < q := isPrime_pos (hP'_spec q hq).1
    have hdvd : q ∣ Q' := mem_dvd_listProd hq
    rcases hdvd with ⟨k, hk⟩
    show Q' * (N / q) ≤ N * (Q' / q)
    rw [hk, Nat.mul_div_cancel_left _ hq0]
    have h1 : q * (N / q) ≤ N := Nat.mul_div_le N q
    calc (q * k) * (N / q) = k * (q * (N / q)) := by ac_rfl
      _ ≤ k * N := Nat.mul_le_mul_left k h1
      _ = N * k := Nat.mul_comm k N
  have hfinal : N * Q' ≤ N * (2 * harmonicNum P') := by
    calc N * Q'
        ≤ (2 * bigList.length) * Q' := Nat.mul_le_mul_right Q' hbig_ge
      _ = 2 * (Q' * bigList.length) := by ac_rfl
      _ ≤ 2 * (Q' * listSum (P'.map fun q => N / q)) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left Q' hbig_le)
      _ ≤ 2 * (N * harmonicNum P') := Nat.mul_le_mul_left 2 hmul_sum
      _ = N * (2 * harmonicNum P') := by ac_rfl
  exact Nat.le_of_mul_le_mul_left hfinal (by omega)

/-- Maximum element of a `Nat` list. -/
def listMax : List Nat → Nat
  | [] => 0
  | x :: xs => max x (listMax xs)

theorem le_listMax {x : Nat} {L : List Nat} (h : x ∈ L) : x ≤ listMax L := by
  induction L with
  | nil => cases h
  | cons a as ih =>
    simp only [listMax]
    rcases List.mem_cons.mp h with hxa | has
    · rw [hxa]; exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih has) (Nat.le_max_right _ _)

/-- **Erdős (1938) Unbounded Prime Harmonic Sum Theorem (Strictly Increasing Primes):**
    For every `B : Nat`, there exists a strictly increasing list `P` of primes with
    `harmonicNum P ≥ B * listProd P` (i.e., `∑_{q ∈ P} 1/q ≥ B`). -/
theorem exists_primes_harmonic_ge (B : Nat) :
    ∃ P : List Nat, P.Pairwise (· < ·) ∧ (∀ q ∈ P, IsPrime q) ∧
      B * listProd P ≤ harmonicNum P := by
  -- Prove by induction on m that there exists strictly increasing primes P with m * Q ≤ 2 * H_num!
  have hstep : ∀ m : Nat, ∃ P : List Nat, P.Pairwise (· < ·) ∧ (∀ q ∈ P, IsPrime q) ∧
      m * listProd P ≤ 2 * harmonicNum P := by
    intro m
    induction m with
    | zero =>
      exact ⟨[], List.Pairwise.nil, (fun _ h => by cases h), by simp [harmonicNum, listSum]⟩
    | succ m ih =>
      rcases ih with ⟨P, hP_inc, hP_pr, hP_hm⟩
      let K := listMax P
      -- Build P' directly from interval1 N filtered for primes > K, which is AUTOMATICALLY strictly increasing!
      rcases exists_prime_tail_half K with ⟨P', hP'_nd, hP'_spec, hP'_hm⟩
      -- Sort P' by taking (interval1 (listMax P')).filter (fun q => P'.contains q) which has the same elements and is Pairwise (<)!
      let M := listMax P'
      let P'' := (interval1 M).filter fun q => P'.contains q
      have hP''_mem : ∀ q, q ∈ P'' ↔ q ∈ P' := by
        intro q
        simp only [P'', List.mem_filter, mem_interval1_iff, List.contains_iff_mem]
        constructor
        · intro h; exact h.2
        · intro hq
          have hq1 : 1 ≤ q := isPrime_pos (hP'_spec q hq).1
          exact ⟨⟨hq1, le_listMax hq⟩, hq⟩
      have hP''_inc : P''.Pairwise (· < ·) := by
        have hrange_inc : (interval1 M).Pairwise (· < ·) := by
          unfold interval1
          rw [List.pairwise_map]
          have hrg : ∀ n : Nat, (List.range n).Pairwise (· < ·) := by
            intro n; induction n with
            | zero => simp
            | succ n ihn =>
              rw [List.range_succ, List.pairwise_append]
              exact ⟨ihn, List.pairwise_singleton _ _, fun a ha b hb => by
                have ha' := List.mem_range.mp ha
                have hb' := List.mem_singleton.mp hb
                omega⟩
          exact List.Pairwise.imp (fun h => by omega) (hrg M)
        exact List.Pairwise.filter _ hrange_inc
      have hP''_nd : P''.Nodup := List.Pairwise.imp (fun h => Nat.ne_of_lt h) hP''_inc
      -- Same listProd & harmonicNum because P'' and P' are Nodup with identical membership!
      have hperm : ∀ A B : List Nat, A.Nodup → B.Nodup → (∀ x, x ∈ A ↔ x ∈ B) →
          listProd A = listProd B ∧ (∀ f : Nat → Nat, listSum (A.map f) = listSum (B.map f)) := by
        intro A
        induction A with
        | nil =>
          intro B _ _ hiff
          cases B with
          | nil => exact ⟨rfl, fun _ => rfl⟩
          | cons b bs => exfalso; have := (hiff b).mpr (List.mem_cons_self ..); cases this
        | cons a as ihA =>
          intro B hAnd hBnd hiff
          rw [List.nodup_cons] at hAnd
          have haB : a ∈ B := (hiff a).mp (List.mem_cons_self ..)
          have hBe_nd : (B.erase a).Nodup := List.Nodup.erase a hBnd
          have hiff' : ∀ x, x ∈ as ↔ x ∈ B.erase a := by
            intro x
            by_cases hxa : x = a
            · subst hxa
              constructor
              · intro h; exact absurd h hAnd.1
              · intro h; exact absurd h (List.Nodup.not_mem_erase hBnd)
            · rw [List.mem_erase_of_ne hxa, ← hiff x, List.mem_cons]
              constructor
              · intro h; exact Or.inr h
              · rintro (rfl | h); exact absurd rfl hxa; exact h
          rcases ihA (B.erase a) hAnd.2 hBe_nd hiff' with ⟨hpr, hsm⟩
          -- Relate listProd B and listSum (B.map f) to B.erase a!
          have her_aux : ∀ L : List Nat, a ∈ L →
              listProd L = a * listProd (L.erase a) ∧
              ∀ f : Nat → Nat, listSum (L.map f) = f a + listSum ((L.erase a).map f) := by
            intro L haL
            induction L with
            | nil => cases haL
            | cons x xs ihL =>
              by_cases hxa : x = a
              · subst hxa
                simp [List.erase_cons_head, listProd_cons, listSum_cons]
              · have hbeq : (x == a) = false := beq_false_of_ne hxa
                have ha_xs : a ∈ xs := by
                  rcases List.mem_cons.mp haL with rfl | h
                  · exact absurd rfl hxa
                  · exact h
                rcases ihL ha_xs with ⟨hpL, hsL⟩
                have htail : (x :: xs).erase a = x :: xs.erase a := by
                  simp [beq_false_of_ne hxa]
                rw [htail]
                refine ⟨?_, fun f => ?_⟩
                · rw [listProd_cons, listProd_cons, hpL]; ac_rfl
                · rw [List.map_cons, listSum_cons, List.map_cons, listSum_cons, hsL f]; omega
          rcases her_aux B haB with ⟨hBp, hBs⟩
          refine ⟨?_, fun f => ?_⟩
          · rw [listProd_cons, hpr, ← hBp]
          · simp only [List.map_cons, listSum_cons, hsm f, ← hBs f]
      rcases hperm P'' P' hP''_nd hP'_nd hP''_mem with ⟨hQeq, hSumeq⟩
      have hHeq : harmonicNum P'' = harmonicNum P' := by
        unfold harmonicNum; rw [hQeq]; exact hSumeq _
      have hP''_pr : ∀ q ∈ P'', IsPrime q := fun q hq => (hP'_spec q ((hP''_mem q).mp hq)).1
      have hP''_gt : ∀ q ∈ P'', K < q := fun q hq => (hP'_spec q ((hP''_mem q).mp hq)).2
      refine ⟨P ++ P'', ?_, ?_, ?_⟩
      · rw [List.pairwise_append]
        refine ⟨hP_inc, hP''_inc, fun a ha b hb => ?_⟩
        have haK : a ≤ K := le_listMax ha
        have hKb : K < b := hP''_gt b hb
        omega
      · intro q hq
        rcases List.mem_append.mp hq with h1 | h2
        · exact hP_pr q h1
        · exact hP''_pr q h2
      · rw [listProd_append, harmonicNum_append P P''
          (fun q hq => isPrime_pos (hP_pr q hq)) (fun q hq => isPrime_pos (hP''_pr q hq))]
        rw [Nat.mul_add, Nat.succ_mul]
        have h1 : m * (listProd P * listProd P'') ≤ 2 * (harmonicNum P * listProd P'') := by
          calc m * (listProd P * listProd P'') = (m * listProd P) * listProd P'' := by ac_rfl
            _ ≤ (2 * harmonicNum P) * listProd P'' := Nat.mul_le_mul_right _ hP_hm
            _ = 2 * (harmonicNum P * listProd P'') := by ac_rfl
        have h2 : listProd P * listProd P'' ≤ 2 * (harmonicNum P'' * listProd P) := by
          calc listProd P * listProd P''
              = listProd P'' * listProd P := Nat.mul_comm _ _
            _ ≤ (2 * harmonicNum P'') * listProd P := by
                rw [hQeq, hHeq]; exact Nat.mul_le_mul_right _ hP'_hm
            _ = 2 * (harmonicNum P'' * listProd P) := by ac_rfl
        omega
  rcases hstep (2 * B) with ⟨P, hinc, hpr, hhm⟩
  refine ⟨P, hinc, hpr, ?_⟩
  have h1 : 2 * (B * listProd P) ≤ 2 * harmonicNum P := by
    calc 2 * (B * listProd P) = (2 * B) * listProd P := by ac_rfl
      _ ≤ 2 * harmonicNum P := hhm
  exact Nat.le_of_mul_le_mul_left h1 (by decide)

/-! ### 3. Turán (1934) Second-Moment Variance Bound on `ω_P(n)` -/

theorem sum_omegaP_interval1 (P : List Nat) (hpr : ∀ q ∈ P, IsPrime q) (N : Nat) :
    listSum ((interval1 N).map fun n => omegaP P n) = listSum (P.map fun q => N / q) := by
  have h1 : ∀ n, omegaP P n = listSum (P.map fun q => if n % q == 0 then 1 else 0) :=
    fun n => (listSum_filter_indicator P (fun q => n % q == 0)).symm
  have h2 : listSum ((interval1 N).map fun n => omegaP P n) =
      listSum ((interval1 N).map fun n => listSum (P.map fun q => if n % q == 0 then 1 else 0)) := by
    congr 1; exact List.map_congr_left (fun n _ => h1 n)
  rw [h2, listSum_swap]
  congr 1; apply List.map_congr_left
  intro q hq
  rw [listSum_filter_indicator, count_multiples_interval1 N q (isPrime_pos (hpr q hq))]

theorem sum_omegaP_sq_interval1 (P : List Nat) (hnd : P.Nodup) (hpr : ∀ q ∈ P, IsPrime q) (N : Nat) :
    listSum ((interval1 N).map fun n => omegaP P n * omegaP P n) ≤
    listSum (P.map fun q => N / q) +
    listSum (P.map fun q => listSum (P.map fun q' => N / (q * q'))) := by
  -- Expand omegaP(n)^2 = ∑_{q ∈ P} ∑_{q' ∈ P} 1_{q|n} 1_{q'|n}, split diagonal (q = q') vs off-diagonal (q ≠ q')!
  have hsq : ∀ n, omegaP P n * omegaP P n =
      listSum (P.map fun q => listSum (P.map fun q' =>
        if (n % q == 0) && (n % q' == 0) then 1 else 0)) := by
    intro n
    have h1 : omegaP P n = listSum (P.map fun q => if n % q == 0 then 1 else 0) :=
      (listSum_filter_indicator P (fun q => n % q == 0)).symm
    rw [h1]
    have hdist : ∀ A B : List Nat,
        listSum (A.map fun q => if n % q == 0 then 1 else 0) *
        listSum (B.map fun q' => if n % q' == 0 then 1 else 0) =
        listSum (A.map fun q => listSum (B.map fun q' =>
          if (n % q == 0) && (n % q' == 0) then 1 else 0)) := by
      intro A B
      induction A with
      | nil => simp [listSum]
      | cons a as ih =>
        simp only [List.map_cons, listSum_cons, Nat.add_mul, ih]
        congr 1
        cases ha : (n % a == 0)
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_mul, Bool.false_and]
          rw [listSum_map_const]; simp
        · simp only [↓reduceIte, Nat.one_mul, Bool.true_and]
    exact hdist P P
  have hrew : listSum ((interval1 N).map fun n => omegaP P n * omegaP P n) =
      listSum (P.map fun q => listSum (P.map fun q' =>
        listSum ((interval1 N).map fun n => if (n % q == 0) && (n % q' == 0) then 1 else 0))) := by
    have h0 : listSum ((interval1 N).map fun n => omegaP P n * omegaP P n) =
        listSum ((interval1 N).map fun n => listSum (P.map fun q =>
          listSum (P.map fun q' => if (n % q == 0) && (n % q' == 0) then 1 else 0))) := by
      congr 1; exact List.map_congr_left (fun n _ => hsq n)
    rw [h0, listSum_swap]
    congr 1; apply List.map_congr_left
    intro q _; exact listSum_swap _ _ _
  rw [hrew]
  -- For each q, bound inner sum over q' by (N / q) + ∑_{q'} N / (q * q')!
  have hinner : ∀ q ∈ P,
      listSum (P.map fun q' => listSum ((interval1 N).map fun n =>
        if (n % q == 0) && (n % q' == 0) then 1 else 0)) ≤
      (N / q) + listSum (P.map fun q' => N / (q * q')) := by
    intro q hq
    -- Split each term into (if q' = q then N/q else N/(q*q'))
    have hterm : ∀ q' ∈ P,
        listSum ((interval1 N).map fun n => if (n % q == 0) && (n % q' == 0) then 1 else 0) ≤
        (if q' == q then N / q else 0) + N / (q * q') := by
      intro q' hq'
      rw [listSum_filter_indicator]
      by_cases heq : q' = q
      · subst heq
        have hbeq : (q' == q') = true := beq_iff_eq.mpr rfl
        simp only [hbeq, ↓reduceIte, Bool.and_self]
        rw [count_multiples_interval1 N q' (isPrime_pos (hpr q' hq'))]
        exact Nat.le_add_right _ _
      · have hbeq : (q' == q) = false := beq_false_of_ne heq
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        have hfilt : ((interval1 N).filter fun n => (n % q == 0) && (n % q' == 0)) =
            ((interval1 N).filter fun n => n % (q * q') == 0) := by
          apply List.filter_congr
          intro n _
          cases h1 : (n % q == 0) <;> cases h2 : (n % q' == 0) <;> simp only [Bool.true_and, Bool.false_and]
          · symm; apply beq_false_of_ne; intro hm
            have hd := Nat.dvd_of_mod_eq_zero hm
            have hqn : q ∣ n := Nat.dvd_trans (Nat.dvd_mul_right q q') hd
            have := beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hqn); rw [this] at h1; cases h1
          · symm; apply beq_false_of_ne; intro hm
            have hd := Nat.dvd_of_mod_eq_zero hm
            have hqn : q ∣ n := Nat.dvd_trans (Nat.dvd_mul_right q q') hd
            have := beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hqn); rw [this] at h1; cases h1
          · symm; apply beq_false_of_ne; intro hm
            have hd := Nat.dvd_of_mod_eq_zero hm
            have hq'n : q' ∣ n := Nat.dvd_trans (Nat.dvd_mul_left q' q) hd
            have := beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hq'n); rw [this] at h2; cases h2
          · symm; apply beq_iff_eq.mpr
            apply Nat.mod_eq_zero_of_dvd
            exact isPrime_distinct_mul_dvd (hpr q hq) (hpr q' hq') (Ne.symm heq)
              (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1))
              (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2))
        rw [hfilt, count_multiples_interval1 N (q * q')
          (Nat.mul_pos (isPrime_pos (hpr q hq)) (isPrime_pos (hpr q' hq')))]
        exact Nat.le_refl _
    calc listSum (P.map fun q' => listSum ((interval1 N).map fun n =>
            if (n % q == 0) && (n % q' == 0) then 1 else 0))
        ≤ listSum (P.map fun q' => (if q' == q then N / q else 0) + N / (q * q')) :=
          listSum_map_le P _ _ hterm
      _ = listSum (P.map fun q' => if q' == q then N / q else 0) +
          listSum (P.map fun q' => N / (q * q')) := listSum_map_add ..
      _ = (N / q) + listSum (P.map fun q' => N / (q * q')) := by
          congr 1
          have hdiag : ∀ L : List Nat, L.Nodup → q ∈ L →
              listSum (L.map fun q' => if q' == q then N / q else 0) = N / q := by
            intro L hLnd hqL
            induction L with
            | nil => cases hqL
            | cons x xs ihL =>
              rw [List.nodup_cons] at hLnd
              simp only [List.map_cons, listSum_cons]
              by_cases hxq : x = q
              · subst hxq
                have hbeq : (x == x) = true := beq_iff_eq.mpr rfl
                simp only [hbeq, ↓reduceIte]
                have hzero : listSum (xs.map fun q' => if q' == x then N / x else 0) = 0 := by
                  have hz : ∀ y ∈ xs, (if y == x then N / x else 0) = 0 := by
                    intro y hy
                    have hne : y ≠ x := fun heq => hLnd.1 (heq ▸ hy)
                    simp [beq_false_of_ne hne]
                  apply Nat.le_zero.mp
                  calc listSum (xs.map fun q' => if q' == x then N / x else 0)
                      ≤ listSum (xs.map fun _ => 0) := listSum_map_le xs _ _ (fun y hy => by rw [hz y hy]; exact Nat.le_refl 0)
                    _ = 0 := by rw [listSum_map_const]; simp
                omega
              · have hbeq : (x == q) = false := beq_false_of_ne hxq
                simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
                rcases List.mem_cons.mp hqL with rfl | hxs
                · exact absurd rfl hxq
                · exact ihL hLnd.2 hxs
          exact hdiag P hnd hq
  calc listSum (P.map fun q => listSum (P.map fun q' =>
          listSum ((interval1 N).map fun n => if (n % q == 0) && (n % q' == 0) then 1 else 0)))
      ≤ listSum (P.map fun q => (N / q) + listSum (P.map fun q' => N / (q * q'))) :=
        listSum_map_le P _ _ hinner
    _ = listSum (P.map fun q => N / q) +
        listSum (P.map fun q => listSum (P.map fun q' => N / (q * q'))) := listSum_map_add ..

/-- **Turán (1934) Exact Integer Second-Moment Variance Bound on `ω_P(n)`:**
    `∑_{n=1}^N (Q * ω_P(n) - H_num)² ≤ Q * H_num * (N + 2 * |P|)`. -/
theorem turan_variance_bound (P : List Nat) (hnd : P.Nodup) (hpr : ∀ q ∈ P, IsPrime q) (N : Nat) :
    let Q := listProd P
    let H := harmonicNum P
    listSumInt ((interval1 N).map fun n => ((Q * omegaP P n : Int) - (H : Int)) ^ 2) ≤
      (Q : Int) * (H : Int) * ((N : Int) + 2 * (P.length : Int)) := by
  intro Q H
  -- 1. Lower bound on Q * ∑ ω_P(n) ≥ N * H - |P| * Q
  have hsum_lo : N * H ≤ Q * listSum ((interval1 N).map fun n => omegaP P n) + P.length * Q := by
    rw [sum_omegaP_interval1 P hpr N]
    unfold H harmonicNum
    rw [← listSum_map_mul_left, ← listSum_map_mul_left]
    have hlenQ : P.length * Q = listSum (P.map fun _ => Q) := (listSum_map_const P Q).symm
    rw [hlenQ, ← listSum_map_add]
    apply listSum_map_le
    intro q hq
    have hq0 := isPrime_pos (hpr q hq)
    rcases mem_dvd_listProd hq with ⟨k, hk⟩
    have hQdiv : listProd P / q = k := by rw [hk, Nat.mul_div_cancel_left _ hq0]
    rw [hQdiv]
    have hdm := Nat.div_add_mod N q
    have hmlt := Nat.mod_lt N hq0
    have hNle : N ≤ q * (N / q) + q := by omega
    calc N * k ≤ (q * (N / q) + q) * k := Nat.mul_le_mul_right k hNle
      _ = (q * k) * (N / q) + q * k := by rw [Nat.add_mul]; ac_rfl
      _ = Q * (N / q) + Q := by simp only [Q, hk]
  -- 2. Upper bound on Q * ∑ (N / q) ≤ N * H
  have hsum_hi : Q * listSum (P.map fun q => N / q) ≤ N * H := by
    unfold H harmonicNum
    rw [← listSum_map_mul_left, ← listSum_map_mul_left]
    apply listSum_map_le
    intro q hq
    have hq0 := isPrime_pos (hpr q hq)
    rcases mem_dvd_listProd hq with ⟨k, hk⟩
    have hQdiv : listProd P / q = k := by rw [hk, Nat.mul_div_cancel_left _ hq0]
    rw [hQdiv]
    calc Q * (N / q) = k * (q * (N / q)) := by simp only [Q, hk]; ac_rfl
      _ ≤ k * N := Nat.mul_le_mul_left k (Nat.mul_div_le N q)
      _ = N * k := Nat.mul_comm k N
  -- 3. Upper bound on Q^2 * ∑_q ∑_{q'} N / (q * q') ≤ N * H^2
  have hdouble_hi : Q * Q * listSum (P.map fun q => listSum (P.map fun q' => N / (q * q'))) ≤
      N * (H * H) := by
    have hHsq : H * H = listSum (P.map fun q => listSum (P.map fun q' => (Q / q) * (Q / q'))) := by
      unfold H harmonicNum
      have hdist : ∀ A B : List Nat,
          listSum (A.map fun q => Q / q) * listSum (B.map fun q' => Q / q') =
          listSum (A.map fun q => listSum (B.map fun q' => (Q / q) * (Q / q'))) := by
        intro A B
        induction A with
        | nil => simp [listSum]
        | cons a as ih =>
          simp only [List.map_cons, listSum_cons, Nat.add_mul, ih, listSum_map_mul_left]
      exact hdist P P
    rw [hHsq, ← listSum_map_mul_left, ← listSum_map_mul_left]
    apply listSum_map_le
    intro q hq
    rw [← listSum_map_mul_left, ← listSum_map_mul_left]
    apply listSum_map_le
    intro q' hq'
    have hq0 := isPrime_pos (hpr q hq)
    have hq'0 := isPrime_pos (hpr q' hq')
    rcases mem_dvd_listProd hq with ⟨k, hk⟩
    rcases mem_dvd_listProd hq' with ⟨k', hk'⟩
    have hQdiv : Q / q = k := by simp only [Q]; rw [hk, Nat.mul_div_cancel_left _ hq0]
    have hQdiv' : Q / q' = k' := by simp only [Q]; rw [hk', Nat.mul_div_cancel_left _ hq'0]
    rw [hQdiv, hQdiv']
    have hle : (q * q') * (N / (q * q')) ≤ N := Nat.mul_div_le N (q * q')
    have hQQ : Q * Q = (q * q') * (k * k') := by
      have h1 : Q = q * k := hk
      have h2 : Q = q' * k' := hk'
      have h12 : Q * Q = (q * k) * (q' * k') :=
        Eq.trans (congrArg (· * Q) h1) (congrArg ((q * k) * ·) h2)
      rw [h12]; ac_rfl
    calc Q * Q * (N / (q * q')) = (k * k') * ((q * q') * (N / (q * q'))) := by rw [hQQ]; ac_rfl
      _ ≤ (k * k') * N := Nat.mul_le_mul_left _ hle
      _ = N * (k * k') := Nat.mul_comm _ _
  -- 4. Combine with sum_omegaP_sq_interval1: Q^2 * ∑ ω² ≤ Q * N * H + N * H^2!
  have hsq_hi : Q * Q * listSum ((interval1 N).map fun n => omegaP P n * omegaP P n) ≤
      Q * N * H + N * (H * H) := by
    calc Q * Q * listSum ((interval1 N).map fun n => omegaP P n * omegaP P n)
        ≤ Q * Q * (listSum (P.map fun q => N / q) +
            listSum (P.map fun q => listSum (P.map fun q' => N / (q * q')))) :=
          Nat.mul_le_mul_left _ (sum_omegaP_sq_interval1 P hnd hpr N)
      _ = Q * (Q * listSum (P.map fun q => N / q)) +
          Q * Q * listSum (P.map fun q => listSum (P.map fun q' => N / (q * q'))) := by
          rw [Nat.mul_add]; ac_rfl
      _ ≤ Q * (N * H) + N * (H * H) := Nat.add_le_add (Nat.mul_le_mul_left Q hsum_hi) hdouble_hi
      _ = Q * N * H + N * (H * H) := by ac_rfl
  -- 5. Expand ∑ (Q*ω - H)^2 in Int!
  have hexp : listSumInt ((interval1 N).map fun n => ((Q * omegaP P n : Int) - (H : Int)) ^ 2) =
      (Q * Q * listSum ((interval1 N).map fun n => omegaP P n * omegaP P n) : Nat) -
      2 * (H : Int) * ((Q * listSum ((interval1 N).map fun n => omegaP P n) : Nat) : Int) +
      ((N * (H * H) : Nat) : Int) := by
    have hpt : ∀ n : Nat, ((Q * omegaP P n : Int) - (H : Int)) ^ 2 =
        (((Q * Q * (omegaP P n * omegaP P n) : Nat) : Int) + ((H * H : Nat) : Int)) -
        2 * (H : Int) * ((Q * omegaP P n : Nat) : Int) := by
      intro n
      have hsq2 : ∀ x : Int, x ^ 2 = x * x := fun x => by simp [Int.pow_succ]
      rw [hsq2, Int.sub_mul, Int.mul_sub, Int.mul_sub]
      push_cast
      have h1 : (Q : Int) * (omegaP P n : Int) * ((Q : Int) * (omegaP P n : Int)) =
          (Q : Int) * (Q : Int) * ((omegaP P n : Int) * (omegaP P n : Int)) := by ac_rfl
      have h2 : (Q : Int) * (omegaP P n : Int) * (H : Int) =
          (H : Int) * ((Q : Int) * (omegaP P n : Int)) := by ac_rfl
      have h4 : 2 * (H : Int) * ((Q : Int) * (omegaP P n : Int)) =
          (H : Int) * ((Q : Int) * (omegaP P n : Int)) + (H : Int) * ((Q : Int) * (omegaP P n : Int)) := by
        rw [Int.mul_assoc]; omega
      omega
    have hmap : listSumInt ((interval1 N).map fun n => ((Q * omegaP P n : Int) - (H : Int)) ^ 2) =
        listSumInt ((interval1 N).map fun n =>
          (((Q * Q * (omegaP P n * omegaP P n) : Nat) : Int) + ((H * H : Nat) : Int)) -
          2 * (H : Int) * ((Q * omegaP P n : Nat) : Int)) := by
      congr 1; exact List.map_congr_left (fun n _ => hpt n)
    rw [hmap, listSumInt_map_sub, listSumInt_map_add, listSumInt_map_const, length_interval1,
        listSumInt_map_mul_left, listSumInt_ofNat_eq, listSumInt_ofNat_eq,
        listSum_map_mul_left, listSum_map_mul_left]
    have heta : listSum (List.map (omegaP P) (interval1 N)) = listSum (List.map (fun n => omegaP P n) (interval1 N)) := rfl
    rw [heta]
    omega
  rw [hexp]
  have h1 : ((Q * Q * listSum ((interval1 N).map fun n => omegaP P n * omegaP P n) : Nat) : Int) ≤
      ((Q * N * H : Nat) : Int) + ((N * (H * H) : Nat) : Int) := by
    have := Int.ofNat_le.mpr hsq_hi
    omega
  have h2 : ((N * H : Nat) : Int) ≤
      ((Q * listSum ((interval1 N).map fun n => omegaP P n) : Nat) : Int) + ((P.length * Q : Nat) : Int) := by
    have := Int.ofNat_le.mpr hsum_lo
    omega
  have h3 : 2 * (H : Int) * ((N * H : Nat) : Int) ≤
      2 * (H : Int) * ((Q * listSum ((interval1 N).map fun n => omegaP P n) : Nat) : Int) +
      2 * (H : Int) * ((P.length * Q : Nat) : Int) := by
    rw [← Int.mul_add]
    exact Int.mul_le_mul_of_nonneg_left h2 (by omega)
  have ha1 : ((Q * N * H : Nat) : Int) = (Q : Int) * (H : Int) * (N : Int) := by
    push_cast; ac_rfl
  have ha2 : 2 * (H : Int) * ((P.length * Q : Nat) : Int) =
      (Q : Int) * (H : Int) * (2 * (P.length : Int)) := by
    push_cast; ac_rfl
  have ha3 : 2 * (H : Int) * ((N * H : Nat) : Int) = 2 * ((N * (H * H) : Nat) : Int) := by
    push_cast; ac_rfl
  rw [Int.mul_add]
  omega

/-- Chebyshev consequence of Turán's variance bound:
    if `N ≥ 2 * |P|` and `8 * Q * t ≤ 7 * H_num`, then the count of `n ∈ [1, N]` with
    `ω_P(n) < t` satisfies `cnt * H_num ≤ 192 * Q * N`. -/
theorem turan_small_omega_bound (P : List Nat) (hnd : P.Nodup) (hpr : ∀ q ∈ P, IsPrime q)
    (N t : Nat) (hN : 2 * P.length ≤ N)
    (ht : 8 * listProd P * t ≤ 7 * harmonicNum P) :
    ((interval1 N).filter fun n => decide (omegaP P n < t)).length * harmonicNum P ≤
      192 * listProd P * N := by
  let Q := listProd P
  let H := harmonicNum P
  let f : Nat → Int := fun n => ((Q * omegaP P n : Int) - (H : Int)) ^ 2
  let pred : Nat → Bool := fun n => decide (omegaP P n < t)
  have hsq_nn : ∀ x : Int, 0 ≤ x ^ 2 := fun x => by
    have : x ^ 2 = x * x := by simp [Int.pow_succ]
    rw [this]; exact int_mul_self_nonneg x
  have hcheb : (((interval1 N).filter pred).length : Int) * ((H : Int) * (H : Int)) ≤
      64 * listSumInt ((interval1 N).map f) := by
    have hmul : (((interval1 N).filter pred).length : Int) * ((H : Int) * (H : Int)) =
        (((interval1 N).filter pred).length : Int) * ((H : Int) * (H : Int)) := rfl
    have h64 : listSumInt ((interval1 N).map fun n => 64 * f n) =
        64 * listSumInt ((interval1 N).map f) := listSumInt_map_mul_left ..
    rw [← h64]
    apply listSumInt_ge_filter_mul
    · intro n _; exact Int.mul_nonneg (by decide) (hsq_nn _)
    · intro n _ hpn
      have hlt : omegaP P n < t := of_decide_eq_true hpn
      have hQω : 8 * (Q * omegaP P n) ≤ 7 * H := by
        calc 8 * (Q * omegaP P n) = 8 * Q * omegaP P n := by ac_rfl
          _ ≤ 8 * Q * t := Nat.mul_le_mul_left _ (Nat.le_of_lt hlt)
          _ ≤ 7 * H := ht
      have hdiff : (H : Int) ≤ 8 * ((H : Int) - (Q * omegaP P n : Int)) := by omega
      have hpos : 0 ≤ (H : Int) := Int.natCast_nonneg H
      have hsq_le : (H : Int) * (H : Int) ≤
          (8 * ((H : Int) - (Q * omegaP P n : Int))) * (8 * ((H : Int) - (Q * omegaP P n : Int))) :=
        Int.mul_le_mul hdiff hdiff hpos (by omega)
      have hfeq : 64 * f n =
          (8 * ((H : Int) - (Q * omegaP P n : Int))) * (8 * ((H : Int) - (Q * omegaP P n : Int))) := by
        dsimp only [f]
        have h2 : ∀ x : Int, x ^ 2 = x * x := fun x => by simp [Int.pow_succ]
        rw [h2]
        have hneg : ((Q * omegaP P n : Int) - (H : Int)) * ((Q * omegaP P n : Int) - (H : Int)) =
            ((H : Int) - (Q * omegaP P n : Int)) * ((H : Int) - (Q * omegaP P n : Int)) := by
          have : (Q * omegaP P n : Int) - (H : Int) = -((H : Int) - (Q * omegaP P n : Int)) := by omega
          rw [this, Int.neg_mul_neg]
        rw [hneg]
        calc (64 : Int) * (((H : Int) - (Q * omegaP P n : Int)) * ((H : Int) - (Q * omegaP P n : Int)))
            = (8 * 8) * (((H : Int) - (Q * omegaP P n : Int)) * ((H : Int) - (Q * omegaP P n : Int))) := rfl
          _ = _ := by ac_rfl
      omega
  have hvar := turan_variance_bound P hnd hpr N
  have hN2 : (N : Int) + 2 * (P.length : Int) ≤ 2 * (N : Int) := by omega
  have hQH_nn : 0 ≤ (Q : Int) * (H : Int) := Int.mul_nonneg (Int.natCast_nonneg Q) (Int.natCast_nonneg H)
  have hvar2 : listSumInt ((interval1 N).map f) ≤ (Q : Int) * (H : Int) * (2 * (N : Int)) :=
    Int.le_trans hvar (Int.mul_le_mul_of_nonneg_left hN2 hQH_nn)
  have htot : (((interval1 N).filter pred).length : Int) * ((H : Int) * (H : Int)) ≤
      (192 * (Q : Int) * (N : Int)) * (H : Int) := by
    have h64v := Int.mul_le_mul_of_nonneg_left hvar2 (by decide : (0 : Int) ≤ 64)
    have h128 : (64 : Int) * ((Q : Int) * (H : Int) * (2 * (N : Int))) =
        (128 * (Q : Int) * (N : Int)) * (H : Int) := by ac_rfl
    have h192 : (128 * (Q : Int) * (N : Int)) * (H : Int) ≤ (192 * (Q : Int) * (N : Int)) * (H : Int) := by
      have : 0 ≤ (Q : Int) * (N : Int) * (H : Int) :=
        Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg Q) (Int.natCast_nonneg N)) (Int.natCast_nonneg H)
      have e1 : (128 * (Q : Int) * (N : Int)) * (H : Int) = 128 * ((Q : Int) * (N : Int) * (H : Int)) := by ac_rfl
      have e2 : (192 * (Q : Int) * (N : Int)) * (H : Int) = 192 * ((Q : Int) * (N : Int) * (H : Int)) := by ac_rfl
      rw [e1, e2]; omega
    exact Int.le_trans hcheb (Int.le_trans h64v (by rw [h128]; exact h192))
  by_cases hH0 : H = 0
  · show ((interval1 N).filter pred).length * H ≤ 192 * Q * N
    rw [hH0, Nat.mul_zero]; exact Nat.zero_le _
  · have hHpos : (0 : Int) < (H : Int) := by omega
    have htot' : ((((interval1 N).filter pred).length : Int) * (H : Int)) * (H : Int) ≤
        (192 * (Q : Int) * (N : Int)) * (H : Int) := by
      rwa [Int.mul_assoc]
    have hcancel := Int.le_of_mul_le_mul_right htot' hHpos
    have hnat : ((((interval1 N).filter pred).length * H : Nat) : Int) ≤ ((192 * Q * N : Nat) : Int) := by
      rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_mul]
      exact hcancel
    exact Int.ofNat_le.mp hnat

/-! ### 4. Common-Factor Control `ω_P(gcd(a, b))` via Telescoping `∑ 1/q² ≤ 1` -/

/-- For any strictly increasing list `L` with all elements `≥ k + 1` (`k ≥ 1`),
    `k * ∑_{x ∈ L} (D / x²) ≤ D` where `D = ∏_{x ∈ L} x²`. -/
theorem sum_inv_sq_telescoping (L : List Nat) (hinc : L.Pairwise (· < ·)) :
    ∀ k : Nat, 1 ≤ k → (∀ x ∈ L, k + 1 ≤ x) →
      let D := listProd (L.map fun x => x * x)
      k * listSum (L.map fun x => D / (x * x)) ≤ D := by
  induction L with
  | nil =>
    intro k _ _
    simp [listSum, listProd]
  | cons a rest ih =>
    intro k hk hge
    rw [List.pairwise_cons] at hinc
    have ha : k + 1 ≤ a := hge a (List.mem_cons_self ..)
    have hrest_ge : ∀ x ∈ rest, a + 1 ≤ x := fun x hx => hinc.1 x hx
    have hih := ih hinc.2 a (by omega) hrest_ge
    dsimp only at hih ⊢
    let Drest := listProd (rest.map fun x => x * x)
    have hD : listProd ((a :: rest).map fun x => x * x) = (a * a) * Drest := by
      simp [listProd_cons, Drest]
    rw [hD, List.map_cons, listSum_cons]
    have ha2pos : 0 < a * a := Nat.mul_pos (by omega) (by omega)
    rw [Nat.mul_div_cancel_left Drest ha2pos]
    have hrest_sum : listSum (rest.map fun x => (a * a * Drest) / (x * x)) =
        (a * a) * listSum (rest.map fun x => Drest / (x * x)) := by
      rw [← listSum_map_mul_left]
      congr 1; apply List.map_congr_left
      intro x hx
      have hx0 : 0 < x * x := Nat.mul_pos (by have := hrest_ge x hx; omega) (by have := hrest_ge x hx; omega)
      have hdvd : x * x ∣ Drest := mem_dvd_listProd (List.mem_map.mpr ⟨x, hx, rfl⟩)
      rcases hdvd with ⟨m, hm⟩
      rw [hm, Nat.mul_div_cancel_left _ hx0, ← Nat.mul_assoc, Nat.mul_comm (a * a) (x * x),
          Nat.mul_assoc, Nat.mul_div_cancel_left _ hx0]
    rw [hrest_sum, Nat.mul_add]
    have h1 : k * ((a * a) * listSum (rest.map fun x => Drest / (x * x))) ≤ k * (a * Drest) := by
      calc k * ((a * a) * listSum (rest.map fun x => Drest / (x * x)))
          = k * a * (a * listSum (rest.map fun x => Drest / (x * x))) := by ac_rfl
        _ ≤ k * a * Drest := Nat.mul_le_mul_left _ hih
        _ = k * (a * Drest) := by ac_rfl
    have h2 : k * (a + 1) ≤ a * a := by
      have hk_le : k ≤ a - 1 := by omega
      calc k * (a + 1) ≤ (a - 1) * (a + 1) := Nat.mul_le_mul_right (a + 1) hk_le
        _ = a * a - 1 := by
            have : (a - 1) * (a + 1) + 1 = a * a := by
              rw [Nat.mul_add, Nat.mul_one, Nat.sub_mul, Nat.one_mul]
              have haa : a ≤ a * a := Nat.le_mul_of_pos_left a (by omega)
              omega
            omega
        _ ≤ a * a := Nat.sub_le _ _
    calc k * Drest + k * ((a * a) * listSum (rest.map fun x => Drest / (x * x)))
        ≤ k * Drest + k * (a * Drest) := Nat.add_le_add_left h1 _
      _ = (k * (a + 1)) * Drest := by
          rw [Nat.mul_add, Nat.mul_one, Nat.add_mul]; ac_rfl
      _ ≤ (a * a) * Drest := Nat.mul_le_mul_right Drest h2

theorem omegaP_mul_ge (P : List Nat) (hpr : ∀ q ∈ P, IsPrime q) (a b : Nat) :
    omegaP P a + omegaP P b ≤ omegaP P (a * b) + omegaP P (Nat.gcd a b) := by
  unfold omegaP
  induction P with
  | nil => simp
  | cons q qs ih =>
    have hq := hpr q (List.mem_cons_self ..)
    have ih' := ih (fun r hr => hpr r (List.mem_cons_of_mem q hr))
    simp only [List.filter_cons]
    -- Check the 4 cases of (q ∣ a) and (q ∣ b)
    cases ha : (a % q == 0) <;> cases hb : (b % q == 0)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases (a * b % q == 0) <;> cases (Nat.gcd a b % q == 0) <;> simp <;> omega
    · have hqb : q ∣ b := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hb)
      have hqab : ((a * b) % q == 0) = true :=
        beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_left_of_dvd hqb a))
      simp only [Bool.false_eq_true, ↓reduceIte, hqab, List.length_cons]
      cases (Nat.gcd a b % q == 0) <;> simp <;> omega
    · have hqa : q ∣ a := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp ha)
      have hqab : ((a * b) % q == 0) = true :=
        beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right_of_dvd hqa b))
      simp only [Bool.false_eq_true, ↓reduceIte, hqab, List.length_cons]
      cases (Nat.gcd a b % q == 0) <;> simp <;> omega
    · have hqa : q ∣ a := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp ha)
      have hqb : q ∣ b := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hb)
      have hqab : ((a * b) % q == 0) = true :=
        beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right_of_dvd hqa b))
      have hqg : (Nat.gcd a b % q == 0) = true :=
        beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd (Nat.dvd_gcd hqa hqb))
      simp only [↓reduceIte, hqab, hqg, List.length_cons]; omega

/-- First-moment tail bound on `ω_P(gcd(a, b))` over `[1, X] × [1, Y]`. -/
theorem gcd_omega_tail_bound (P : List Nat) (hinc : P.Pairwise (· < ·))
    (hpr : ∀ q ∈ P, IsPrime q) (X Y K : Nat) :
    let pairs := (interval1 X).flatMap fun a => (interval1 Y).map fun b => (a, b)
    (pairs.filter fun p => decide (K ≤ omegaP P (Nat.gcd p.1 p.2))).length * K ≤ X * Y := by
  intro pairs
  have h1 : (pairs.filter fun p => decide (K ≤ omegaP P (Nat.gcd p.1 p.2))).length * K ≤
      listSum (pairs.map fun p => omegaP P (Nat.gcd p.1 p.2)) :=
    listSum_ge_filter_mul pairs (fun p => omegaP P (Nat.gcd p.1 p.2))
      (fun p => decide (K ≤ omegaP P (Nat.gcd p.1 p.2))) K
      (fun _ _ hp => of_decide_eq_true hp)
  -- Express ∑_{(a,b)} ω_P(gcd(a,b)) = ∑_{q ∈ P} (X / q) * (Y / q)
  have hsum : listSum (pairs.map fun p => omegaP P (Nat.gcd p.1 p.2)) =
      listSum (P.map fun q => (X / q) * (Y / q)) := by
    have hpt : ∀ p : Nat × Nat, omegaP P (Nat.gcd p.1 p.2) =
        listSum (P.map fun q => if (p.1 % q == 0) && (p.2 % q == 0) then 1 else 0) := by
      intro p
      unfold omegaP
      rw [← listSum_filter_indicator]
      congr 1; apply List.map_congr_left
      intro q _
      have hiff : (Nat.gcd p.1 p.2 % q == 0) = ((p.1 % q == 0) && (p.2 % q == 0)) := by
        cases h1 : (p.1 % q == 0) <;> cases h2 : (p.2 % q == 0) <;> simp only [Bool.true_and, Bool.false_and]
        · apply beq_false_of_ne; intro hm
          have hd := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hm) (Nat.gcd_dvd_left p.1 p.2)
          have := beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hd); rw [this] at h1; cases h1
        · apply beq_false_of_ne; intro hm
          have hd := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hm) (Nat.gcd_dvd_left p.1 p.2)
          have := beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hd); rw [this] at h1; cases h1
        · apply beq_false_of_ne; intro hm
          have hd := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hm) (Nat.gcd_dvd_right p.1 p.2)
          have := beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hd); rw [this] at h2; cases h2
        · exact beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd (Nat.dvd_gcd
            (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1))
            (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2))))
      rw [hiff]
    have hm : listSum (pairs.map fun p => omegaP P (Nat.gcd p.1 p.2)) =
        listSum (pairs.map fun p => listSum (P.map fun q =>
          if (p.1 % q == 0) && (p.2 % q == 0) then 1 else 0)) := by
      congr 1; exact List.map_congr_left (fun p _ => hpt p)
    rw [hm, listSum_swap]
    congr 1; apply List.map_congr_left
    intro q hq
    have hq0 := isPrime_pos (hpr q hq)
    have hflat : ∀ L : List Nat,
        listSum ((L.flatMap fun a => (interval1 Y).map fun b => (a, b)).map fun p =>
          if (p.1 % q == 0) && (p.2 % q == 0) then 1 else 0) =
        (L.filter fun a => a % q == 0).length * ((interval1 Y).filter fun b => b % q == 0).length := by
      intro L
      induction L with
      | nil => simp [listSum]
      | cons a as ih =>
        simp only [List.flatMap_cons, List.map_append, listSum_append, ih, List.filter_cons]
        cases ha : (a % q == 0)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hz : listSum (((interval1 Y).map fun b => (a, b)).map fun p =>
              if (p.1 % q == 0) && (p.2 % q == 0) then 1 else 0) = 0 := by
            rw [List.map_map]
            have h0 : ∀ M : List Nat, listSum (M.map fun b =>
                if ((a, b).1 % q == 0) && ((a, b).2 % q == 0) then 1 else 0) = 0 := by
              intro M; induction M with
              | nil => rfl
              | cons b bs _ =>
                rw [List.map_cons, listSum_cons]
                simp only [ha, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
                rw [listSum_map_const]; simp
            exact h0 (interval1 Y)
          omega
        · simp only [↓reduceIte, List.length_cons, Nat.succ_mul]
          have hcnt : listSum (((interval1 Y).map fun b => (a, b)).map fun p =>
              if (p.1 % q == 0) && (p.2 % q == 0) then 1 else 0) =
              ((interval1 Y).filter fun b => b % q == 0).length := by
            rw [List.map_map, ← listSum_filter_indicator]
            congr 1; apply List.map_congr_left; intro b _
            show (if (a % q == 0) && (b % q == 0) then 1 else 0) = (if b % q == 0 then 1 else 0)
            rw [ha, Bool.true_and]
          rw [hcnt, Nat.add_comm]
    rw [hflat (interval1 X), count_multiples_interval1 X q hq0, count_multiples_interval1 Y q hq0]
  -- Bound ∑_{q ∈ P} (X/q)*(Y/q) ≤ X * Y via telescoping ∑ 1/q² ≤ 1!
  let D := listProd (P.map fun q => q * q)
  have hDpos : 0 < D := listProd_pos (fun z hz => by
    rcases List.mem_map.mp hz with ⟨q, hq, rfl⟩
    exact Nat.mul_pos (isPrime_pos (hpr q hq)) (isPrime_pos (hpr q hq)))
  have htele : listSum (P.map fun x => D / (x * x)) ≤ D := by
    have h0 := sum_inv_sq_telescoping P hinc 1 (Nat.le_refl 1) (fun q hq => (hpr q hq).1)
    dsimp only at h0
    rwa [Nat.one_mul] at h0
  have hDmul : D * listSum (P.map fun q => (X / q) * (Y / q)) ≤ D * (X * Y) := by
    rw [← listSum_map_mul_left]
    calc listSum (P.map fun q => D * ((X / q) * (Y / q)))
        ≤ listSum (P.map fun q => (X * Y) * (D / (q * q))) := by
          apply listSum_map_le
          intro q hq
          have hq0 := isPrime_pos (hpr q hq)
          have hq2pos : 0 < q * q := Nat.mul_pos hq0 hq0
          have hdvd : q * q ∣ D := mem_dvd_listProd (List.mem_map.mpr ⟨q, hq, rfl⟩)
          rcases hdvd with ⟨k, hk⟩
          rw [hk, Nat.mul_div_cancel_left k hq2pos]
          have hXY : (q * (X / q)) * (q * (Y / q)) ≤ X * Y :=
            Nat.mul_le_mul (Nat.mul_div_le X q) (Nat.mul_div_le Y q)
          calc (q * q * k) * ((X / q) * (Y / q)) = k * ((q * (X / q)) * (q * (Y / q))) := by ac_rfl
            _ ≤ k * (X * Y) := Nat.mul_le_mul_left k hXY
            _ = (X * Y) * k := Nat.mul_comm k _
      _ = (X * Y) * listSum (P.map fun q => D / (q * q)) := listSum_map_mul_left ..
      _ ≤ (X * Y) * D := Nat.mul_le_mul_left _ htele
      _ = D * (X * Y) := Nat.mul_comm _ D
  have hle2 := Nat.le_of_mul_le_mul_left hDmul hDpos
  omega

/-! ### 5. Pure-`Nat` Binomial Bound `(n + 1)^n ≤ 3 * n^n` & `(3/2)^{ω_P}` Tail Bound -/

/-- Factorial function over `Nat`. -/
def fact : Nat → Nat
  | 0 => 1
  | k + 1 => (k + 1) * fact k

theorem fact_pos (k : Nat) : 0 < fact k := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih => exact Nat.mul_pos (Nat.succ_pos k) ih

theorem pow_two_le_fact (k : Nat) : 2 ^ (k - 1) ≤ fact k := by
  induction k with
  | zero => decide
  | succ k ih =>
    cases k with
    | zero => decide
    | succ k' =>
      simp only [Nat.add_sub_cancel] at ih ⊢
      rw [Nat.pow_succ']
      show 2 * 2 ^ k' ≤ (k' + 2) * fact (k' + 1)
      have hih : 2 ^ k' ≤ fact (k' + 1) := by simpa using ih
      exact Nat.mul_le_mul (by omega) hih

/-- Standard binomial coefficient `binom` satisfies `k! * C(n, k) ≤ n^k`. -/
theorem fact_mul_choose_le_pow (n k : Nat) : fact k * binom n k ≤ n ^ k := by
  induction k generalizing n with
  | zero => simp [fact, binom_zero_right]
  | succ k ih =>
    cases n with
    | zero => simp [binom]
    | succ n =>
      have hrec : (k + 1) * binom (n + 1) (k + 1) = (n + 1) * binom n k := succ_mul_binom n k
      calc fact (k + 1) * binom (n + 1) (k + 1)
          = fact k * ((k + 1) * binom (n + 1) (k + 1)) := by simp [fact]; ac_rfl
        _ = (n + 1) * (fact k * binom n k) := by rw [hrec]; ac_rfl
        _ ≤ (n + 1) * n ^ k := Nat.mul_le_mul_left _ (ih n)
        _ ≤ (n + 1) * (n + 1) ^ k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ n) k)
        _ = (n + 1) ^ (k + 1) := Nat.pow_succ'.symm

/-- Binomial theorem in `Nat`: `(a + b)^n = ∑_{k=0}^n C(n, k) * a^k * b^(n - k)`. -/
theorem add_pow_eq_listSum (a b n : Nat) :
    (a + b) ^ n = listSum ((List.range (n + 1)).map fun k => binom n k * a ^ k * b ^ (n - k)) := by
  induction n with
  | zero => simp [listSum, binom]
  | succ n ih =>
    rw [Nat.pow_succ', ih, Nat.add_mul, ← listSum_map_mul_left, ← listSum_map_mul_left]
    -- Split (n+2) range into k=0, k=1..n, k=n+1
    have hsplit_head : ∀ (m : Nat) (f : Nat → Nat),
        listSum ((List.range (m + 1)).map f) = f 0 + listSum ((List.range m).map fun k => f (k + 1)) := by
      intro m f
      induction m with
      | zero => simp [listSum]
      | succ m ihm =>
        rw [List.range_succ, List.map_append, listSum_append, ihm]
        rw [List.range_succ, List.map_append, listSum_append]
        simp [listSum]; omega
    have hsplit_last : ∀ (m : Nat) (f : Nat → Nat),
        listSum ((List.range (m + 1)).map f) = listSum ((List.range m).map f) + f m := by
      intro m f
      rw [List.range_succ, List.map_append, listSum_append]; simp [listSum]
    rw [hsplit_head (n + 1), hsplit_last n (fun k => binom (n + 1) (k + 1) * a ^ (k + 1) * b ^ (n + 1 - (k + 1)))]
    rw [hsplit_last n (fun k => a * (binom n k * a ^ k * b ^ (n - k)))]
    rw [hsplit_head n (fun k => b * (binom n k * a ^ k * b ^ (n - k)))]
    -- Match k=0, k=n+1, and middle sum!
    have h0 : binom (n + 1) 0 * a ^ 0 * b ^ (n + 1 - 0) =
        b * (binom n 0 * a ^ 0 * b ^ (n - 0)) := by
      simp [binom_zero_right, Nat.pow_succ']
    have hlast : binom (n + 1) (n + 1) * a ^ (n + 1) * b ^ (n + 1 - (n + 1)) =
        a * (binom n n * a ^ n * b ^ (n - n)) := by
      simp [binom_self, Nat.pow_succ']
    have hmid : listSum ((List.range n).map fun k =>
          binom (n + 1) (k + 1) * a ^ (k + 1) * b ^ (n + 1 - (k + 1))) =
        listSum ((List.range n).map fun k => a * (binom n k * a ^ k * b ^ (n - k))) +
        listSum ((List.range n).map fun k => b * (binom n (k + 1) * a ^ (k + 1) * b ^ (n - (k + 1)))) := by
      rw [← listSum_map_add]
      congr 1; apply List.map_congr_left
      intro k hk
      have hkn : k < n := List.mem_range.mp hk
      have hsub : n - k = (n - (k + 1)) + 1 := by omega
      have hsub2 : n + 1 - (k + 1) = n - k := by omega
      rw [hsub2, binom, Nat.add_mul, Nat.add_mul]
      have t1 : binom n k * a ^ (k + 1) * b ^ (n - k) =
          a * (binom n k * a ^ k * b ^ (n - k)) := by rw [Nat.pow_succ']; ac_rfl
      have t2 : binom n (k + 1) * a ^ (k + 1) * b ^ (n - k) =
          b * (binom n (k + 1) * a ^ (k + 1) * b ^ (n - (k + 1))) := by
        have hb1 : b ^ (n - k) = b * b ^ (n - (k + 1)) := by rw [hsub, Nat.pow_succ']
        rw [hb1]; ac_rfl
      rw [t1, t2]
    rw [h0, hlast, hmid]; omega

/-- Elementary pure-`Nat` bound `(n + 1)^n ≤ 3 * n^n` for all `n ≥ 1`. -/
theorem one_plus_inv_pow_le_three (n : Nat) (_hn : 1 ≤ n) : (n + 1) ^ n ≤ 3 * n ^ n := by
  have hbin := add_pow_eq_listSum 1 n n
  rw [Nat.add_comm 1 n] at hbin
  rw [hbin]
  -- Multiply by 2^n: 2^n * ∑ C(n, k) n^(n-k) ≤ 3 * 2^n * n^n!
  have hpow2 : 0 < 2 ^ n := Nat.pos_of_ne_zero (by intro h; have := Nat.pow_pos (a := 2) (n := n) (by decide); omega)
  have hmul : 2 ^ n * listSum ((List.range (n + 1)).map fun k => binom n k * 1 ^ k * n ^ (n - k)) ≤
      2 ^ n * (3 * n ^ n) := by
    rw [← listSum_map_mul_left]
    -- Bound each term k: 2^n * C(n, k) * n^(n-k) ≤ (if k = 0 then 2^n else 2^(n + 1 - k)) * n^n!
    have hterm : ∀ k ∈ List.range (n + 1),
        2 ^ n * (binom n k * 1 ^ k * n ^ (n - k)) ≤
        (if k = 0 then 2 ^ n else 2 ^ (n + 1 - k)) * n ^ n := by
      intro k hk
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (List.mem_range.mp hk)
      simp only [Nat.one_pow, Nat.mul_one]
      by_cases hk0 : k = 0
      · subst hk0; simp [binom_zero_right]
      · simp only [hk0, ↓reduceIte]
        have hfk := fact_mul_choose_le_pow n k
        have h2f := pow_two_le_fact k
        have h2c : 2 ^ (k - 1) * binom n k ≤ n ^ k :=
          Nat.le_trans (Nat.mul_le_mul_right _ h2f) hfk
        have hexp : 2 ^ n = 2 ^ (n + 1 - k) * 2 ^ (k - 1) := by
          rw [← Nat.pow_add]; congr 1; omega
        have hn_exp : n ^ k * n ^ (n - k) = n ^ n := by
          rw [← Nat.pow_add]; congr 1; omega
        calc 2 ^ n * (binom n k * n ^ (n - k))
            = 2 ^ (n + 1 - k) * ((2 ^ (k - 1) * binom n k) * n ^ (n - k)) := by rw [hexp]; ac_rfl
          _ ≤ 2 ^ (n + 1 - k) * (n ^ k * n ^ (n - k)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h2c)
          _ = 2 ^ (n + 1 - k) * n ^ n := by rw [hn_exp]
    calc listSum ((List.range (n + 1)).map fun k => 2 ^ n * (binom n k * 1 ^ k * n ^ (n - k)))
        ≤ listSum ((List.range (n + 1)).map fun k => (if k = 0 then 2 ^ n else 2 ^ (n + 1 - k)) * n ^ n) :=
          listSum_map_le _ _ _ hterm
      _ = listSum ((List.range (n + 1)).map fun k => if k = 0 then 2 ^ n else 2 ^ (n + 1 - k)) * n ^ n :=
          listSum_map_mul_right ..
      _ ≤ (3 * 2 ^ n) * n ^ n := by
          apply Nat.mul_le_mul_right
          -- Strengthened invariant: `sum + 2 ≤ 3 * 2^m` for all m!
          have hgeom_tight : ∀ m : Nat,
              listSum ((List.range (m + 1)).map fun k => if k = 0 then 2 ^ m else 2 ^ (m + 1 - k)) + 2 ≤ 3 * 2 ^ m := by
            intro m
            induction m with
            | zero => simp [listSum]
            | succ m ihm =>
              rw [List.range_succ, List.map_append, listSum_append]
              simp only [List.map_cons, List.map_nil, listSum_cons, listSum_nil, Nat.add_zero]
              have hne : m + 1 ≠ 0 := Nat.succ_ne_zero m
              simp only [hne, ↓reduceIte, Nat.add_sub_cancel_left]
              have hdouble : listSum ((List.range (m + 1)).map fun k =>
                    if k = 0 then 2 ^ (m + 1) else 2 ^ (m + 1 + 1 - k)) =
                  2 * listSum ((List.range (m + 1)).map fun k =>
                    if k = 0 then 2 ^ m else 2 ^ (m + 1 - k)) := by
                rw [← listSum_map_mul_left]
                congr 1; apply List.map_congr_left
                intro k hk
                have hkm : k ≤ m := Nat.lt_succ_iff.mp (List.mem_range.mp hk)
                by_cases hk0 : k = 0
                · subst hk0; simp [Nat.pow_succ']
                · simp only [hk0, ↓reduceIte]
                  have he : m + 1 + 1 - k = (m + 1 - k) + 1 := by omega
                  rw [he, Nat.pow_succ']
              rw [hdouble, Nat.pow_succ']
              omega
          have ht := hgeom_tight n
          omega
      _ = 2 ^ n * (3 * n ^ n) := by ac_rfl
  exact Nat.le_of_mul_le_mul_left hmul hpow2

/-- Exact pure-`Nat` exponential-moment expansion:
    `∑_{z=1}^M 3^{ω_P(z)} * 2^{|P| - ω_P(z)} ≤ (M / Q) * ∏_{q ∈ P} (2q + 1)`
    (stated cleanly with denominators cleared!). -/
theorem sum_three_two_omegaP_le (P : List Nat) (hnd : P.Nodup) (hpr : ∀ q ∈ P, IsPrime q) (M : Nat) :
    listProd P * listSum ((interval1 M).map fun z => 3 ^ omegaP P z * 2 ^ (P.length - omegaP P z)) ≤
      M * listProd (P.map fun q => 2 * q + 1) := by
  -- Expand 3^{ω_P(z)} * 2^{|P| - ω_P(z)} = ∏_{q ∈ P} (if q ∣ z then 3 else 2) = ∑_{S ∈ sublists P} 2^{|P| - |S|} * 1_{prod S ∣ z}!
  have hprod_eq : ∀ z : Nat,
      3 ^ omegaP P z * 2 ^ (P.length - omegaP P z) =
      listSum ((sublists P).map fun S => if z % listProd S == 0 then 2 ^ (P.length - S.length) else 0) := by
    intro z
    have haux : ∀ L : List Nat, L.Nodup → (∀ q ∈ L, IsPrime q) →
        3 ^ omegaP L z * 2 ^ (L.length - omegaP L z) =
        listSum ((sublists L).map fun S => if z % listProd S == 0 then 2 ^ (L.length - S.length) else 0) := by
      intro L hLnd hLpr
      induction L with
      | nil => simp [omegaP, sublists, listProd, listSum, Nat.mod_one]
      | cons q qs ih =>
        rw [List.nodup_cons] at hLnd
        have hq := hLpr q (List.mem_cons_self ..)
        have hqspr : ∀ r ∈ qs, IsPrime r := fun r hr => hLpr r (List.mem_cons_of_mem q hr)
        have ih' := ih hLnd.2 hqspr
        have hle_om : omegaP qs z ≤ qs.length := length_filter_le_length _ _
        -- Right-hand side splits over sublists qs and (sublists qs).map (q :: ·)!
        simp only [sublists, List.map_append, listSum_append, List.map_map, List.length_cons]
        -- First half: S ∈ sublists qs has length ≤ qs.length, so (qs.length + 1) - S.length = (qs.length - S.length) + 1!
        have hlen_sub : ∀ M : List Nat, ∀ S ∈ sublists M, S.length ≤ M.length ∧ (∀ r ∈ S, r ∈ M) := by
          intro M; induction M with
          | nil => intro S hS; simp [sublists] at hS; subst hS; exact ⟨Nat.le_refl 0, fun _ h => by cases h⟩
          | cons a as iha =>
            intro S hS
            simp only [sublists, List.mem_append, List.mem_map] at hS
            rcases hS with h1 | ⟨T, hT, rfl⟩
            · rcases iha S h1 with ⟨hl, hm⟩
              exact ⟨by simp; omega, fun r hr => List.mem_cons_of_mem a (hm r hr)⟩
            · rcases iha T hT with ⟨hl, hm⟩
              exact ⟨by simp; omega, fun r hr => by
                rcases List.mem_cons.mp hr with hra | h'
                · rw [hra]; exact List.mem_cons_self ..
                · exact List.mem_cons_of_mem a (hm r h')⟩
        have hpart1 : listSum ((sublists qs).map fun S =>
              if z % listProd S == 0 then 2 ^ (qs.length + 1 - S.length) else 0) =
            2 * listSum ((sublists qs).map fun S =>
              if z % listProd S == 0 then 2 ^ (qs.length - S.length) else 0) := by
          rw [← listSum_map_mul_left]
          congr 1; apply List.map_congr_left
          intro S hS
          have hSl := (hlen_sub qs S hS).1
          cases (z % listProd S == 0)
          · simp
          · simp only [↓reduceIte]
            have he : qs.length + 1 - S.length = (qs.length - S.length) + 1 := by omega
            rw [he, Nat.pow_succ']
        have hpart2 : listSum ((sublists qs).map fun S =>
              if z % listProd (q :: S) == 0 then 2 ^ (qs.length + 1 - (S.length + 1)) else 0) =
            (if z % q == 0 then 1 else 0) * listSum ((sublists qs).map fun S =>
              if z % listProd S == 0 then 2 ^ (qs.length - S.length) else 0) := by
          cases hzq : (z % q == 0)
          · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_mul]
            have h0 : ∀ S ∈ sublists qs,
                (if z % listProd (q :: S) == 0 then 2 ^ (qs.length + 1 - (S.length + 1)) else 0) = 0 := by
              intro S _
              have hne : z % listProd (q :: S) ≠ 0 := by
                intro hm
                have hd : q ∣ z := Nat.dvd_trans (Nat.dvd_mul_right q (listProd S)) (Nat.dvd_of_mod_eq_zero hm)
                have := beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hd); rw [this] at hzq; cases hzq
              simp [beq_false_of_ne hne]
            apply Nat.le_zero.mp
            calc listSum ((sublists qs).map fun S =>
                    if z % listProd (q :: S) == 0 then 2 ^ (qs.length + 1 - (S.length + 1)) else 0)
                ≤ listSum ((sublists qs).map fun _ => 0) :=
                  listSum_map_le _ _ _ (fun S hS => by rw [h0 S hS]; exact Nat.le_refl 0)
              _ = 0 := by rw [listSum_map_const]; simp
          · simp only [↓reduceIte, Nat.one_mul, Nat.add_sub_add_right]
            congr 1; apply List.map_congr_left
            intro S hS
            have hcop : Nat.Coprime q (listProd S) := by
              apply coprime_prod_of_forall
              intro r hr
              have hrqs := (hlen_sub qs S hS).2 r hr
              have hne : q ≠ r := fun heq => hLnd.1 (heq ▸ hrqs)
              exact isPrime_distinct_coprime hq (hqspr r hrqs) hne
            have hiff : (z % listProd (q :: S) == 0) = (z % listProd S == 0) := by
              rw [listProd_cons]
              cases hS' : (z % listProd S == 0)
              · apply beq_false_of_ne; intro hm
                have hd : listProd S ∣ z :=
                  Nat.dvd_trans (Nat.dvd_mul_left (listProd S) q) (Nat.dvd_of_mod_eq_zero hm)
                have := beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hd); rw [this] at hS'; cases hS'
              · exact beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd (hcop.mul_dvd_of_dvd_of_dvd
                  (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hzq))
                  (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hS'))))
            rw [hiff]
        have hcomp : ((sublists qs).map ((fun S =>
              if z % listProd S == 0 then 2 ^ (qs.length + 1 - S.length) else 0) ∘ (q :: ·))) =
            (sublists qs).map fun S =>
              if z % listProd (q :: S) == 0 then 2 ^ (qs.length + 1 - (S.length + 1)) else 0 := rfl
        rw [hpart1, hcomp, hpart2, ← ih']
        unfold omegaP
        simp only [List.filter_cons]
        cases hzq : (z % q == 0)
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_mul, Nat.add_zero]
          have he : qs.length + 1 - omegaP qs z = (qs.length - omegaP qs z) + 1 := by omega
          show 3 ^ omegaP qs z * 2 ^ (qs.length + 1 - omegaP qs z) = 2 * (3 ^ omegaP qs z * 2 ^ (qs.length - omegaP qs z))
          rw [he, Nat.pow_succ']; ac_rfl
        · simp only [↓reduceIte, List.length_cons, Nat.one_mul, Nat.add_sub_add_right]
          show 3 ^ (omegaP qs z + 1) * 2 ^ (qs.length - omegaP qs z) =
            2 * (3 ^ omegaP qs z * 2 ^ (qs.length - omegaP qs z)) + 3 ^ omegaP qs z * 2 ^ (qs.length - omegaP qs z)
          rw [Nat.pow_succ', Nat.mul_assoc]; omega
    exact haux P hnd hpr
  -- Swap sums over z ∈ [1, M] and S ∈ sublists P!
  have hswap : listSum ((interval1 M).map fun z => 3 ^ omegaP P z * 2 ^ (P.length - omegaP P z)) =
      listSum ((sublists P).map fun S => 2 ^ (P.length - S.length) * (M / listProd S)) := by
    have h0 : listSum ((interval1 M).map fun z => 3 ^ omegaP P z * 2 ^ (P.length - omegaP P z)) =
        listSum ((interval1 M).map fun z => listSum ((sublists P).map fun S =>
          if z % listProd S == 0 then 2 ^ (P.length - S.length) else 0)) := by
      congr 1; exact List.map_congr_left (fun z _ => hprod_eq z)
    rw [h0, listSum_swap]
    congr 1; apply List.map_congr_left
    intro S hS
    have hSpos : 0 < listProd S := by
      apply listProd_pos
      intro r hr
      have hmem : ∀ L : List Nat, ∀ T ∈ sublists L, ∀ x ∈ T, x ∈ L := by
        intro L; induction L with
        | nil => intro T hT x hx; simp [sublists] at hT; subst hT; cases hx
        | cons a as iha =>
          intro T hT x hx; simp only [sublists, List.mem_append, List.mem_map] at hT
          rcases hT with h1 | ⟨U, hU, rfl⟩
          · exact List.mem_cons_of_mem a (iha T h1 x hx)
          · rcases List.mem_cons.mp hx with rfl | hx'
            · exact List.mem_cons_self ..
            · exact List.mem_cons_of_mem a (iha U hU x hx')
      exact isPrime_pos (hpr r (hmem P S hS r hr))
    have hpull : listSum ((interval1 M).map fun z =>
          if z % listProd S == 0 then 2 ^ (P.length - S.length) else 0) =
        2 ^ (P.length - S.length) * listSum ((interval1 M).map fun z =>
          if z % listProd S == 0 then 1 else 0) := by
      rw [← listSum_map_mul_left]
      congr 1; apply List.map_congr_left; intro z _
      cases (z % listProd S == 0) <;> simp
    rw [hpull, listSum_filter_indicator, count_multiples_interval1 M (listProd S) hSpos]
  rw [hswap, ← listSum_map_mul_left]
  -- Multiply by Q = listProd P: Q * (M / prod S) ≤ M * (Q / prod S), and ∑_{S} 2^{|P|-|S|} * (Q / prod S) = ∏ (2q + 1)!
  have hexpand : listProd (P.map fun q => 2 * q + 1) =
      listSum ((sublists P).map fun S => 2 ^ (P.length - S.length) * (listProd P / listProd S)) := by
    have haux : ∀ L : List Nat, (∀ q ∈ L, 0 < q) →
        listProd (L.map fun q => 2 * q + 1) =
        listSum ((sublists L).map fun S => 2 ^ (L.length - S.length) * (listProd L / listProd S)) := by
      intro L hLpos
      induction L with
      | nil => simp [sublists, listProd, listSum]
      | cons q qs ih =>
        have hq0 := hLpos q (List.mem_cons_self ..)
        have hqspos : ∀ r ∈ qs, 0 < r := fun r hr => hLpos r (List.mem_cons_of_mem q hr)
        have ih' := ih hqspos
        simp only [List.map_cons, listProd_cons, sublists, List.map_append, listSum_append,
          List.map_map, List.length_cons]
        have hlen_sub : ∀ M : List Nat, ∀ S ∈ sublists M, S.length ≤ M.length ∧ listProd S ∣ listProd M := by
          intro M; induction M with
          | nil => intro S hS; simp [sublists] at hS; subst hS; exact ⟨Nat.le_refl 0, Nat.dvd_refl 1⟩
          | cons a as iha =>
            intro S hS; simp only [sublists, List.mem_append, List.mem_map] at hS
            rcases hS with h1 | ⟨T, hT, rfl⟩
            · rcases iha S h1 with ⟨hl, hd⟩
              exact ⟨by simp; omega, Nat.dvd_mul_left_of_dvd hd a⟩
            · rcases iha T hT with ⟨hl, hd⟩
              exact ⟨by simp; omega, Nat.mul_dvd_mul_left a hd⟩
        have h1 : listSum ((sublists qs).map fun S =>
              2 ^ (qs.length + 1 - S.length) * (q * listProd qs / listProd S)) =
            (2 * q) * listSum ((sublists qs).map fun S =>
              2 ^ (qs.length - S.length) * (listProd qs / listProd S)) := by
          rw [← listSum_map_mul_left]
          congr 1; apply List.map_congr_left
          intro S hS
          rcases hlen_sub qs S hS with ⟨hSl, ⟨k, hk⟩⟩
          have hSpos : 0 < listProd S := by
            have hqsp : 0 < listProd qs := listProd_pos hqspos
            rw [hk] at hqsp; exact Nat.pos_of_mul_pos_right hqsp
          have he : qs.length + 1 - S.length = (qs.length - S.length) + 1 := by omega
          rw [he, Nat.pow_succ', hk, Nat.mul_div_cancel_left k hSpos,
              Nat.mul_left_comm q (listProd S) k, Nat.mul_div_cancel_left (q * k) hSpos]
          ac_rfl
        have h2 : listSum ((sublists qs).map ((fun S =>
              2 ^ (qs.length + 1 - S.length) * (q * listProd qs / listProd S)) ∘ (q :: ·))) =
            listSum ((sublists qs).map fun S =>
              2 ^ (qs.length - S.length) * (listProd qs / listProd S)) := by
          congr 1; apply List.map_congr_left
          intro S hS
          simp only [Function.comp_apply, List.length_cons, Nat.add_sub_add_right, listProd_cons]
          rw [Nat.mul_div_mul_left _ _ hq0]
        rw [h1, h2, ← ih', Nat.add_mul, Nat.one_mul]
    exact haux P (fun q hq => isPrime_pos (hpr q hq))
  rw [hexpand, ← listSum_map_mul_left]
  apply listSum_map_le
  intro S hS
  have hSdvd : listProd S ∣ listProd P := by
    have haux : ∀ L : List Nat, ∀ T ∈ sublists L, listProd T ∣ listProd L := by
      intro L; induction L with
      | nil => intro T hT; simp [sublists] at hT; subst hT; exact Nat.dvd_refl 1
      | cons a as iha =>
        intro T hT; simp only [sublists, List.mem_append, List.mem_map] at hT
        rcases hT with h1 | ⟨U, hU, rfl⟩
        · exact Nat.dvd_mul_left_of_dvd (iha T h1) a
        · exact Nat.mul_dvd_mul_left a (iha U hU)
    exact haux P S hS
  rcases hSdvd with ⟨k, hk⟩
  have hPpos : 0 < listProd P := listProd_pos (fun q hq => isPrime_pos (hpr q hq))
  have hSpos : 0 < listProd S := by rw [hk] at hPpos; exact Nat.pos_of_mul_pos_right hPpos
  rw [hk, Nat.mul_div_cancel_left k hSpos]
  calc listProd S * k * (2 ^ (P.length - S.length) * (M / listProd S))
      = 2 ^ (P.length - S.length) * k * (listProd S * (M / listProd S)) := by ac_rfl
    _ ≤ 2 ^ (P.length - S.length) * k * M := Nat.mul_le_mul_left _ (Nat.mul_div_le M (listProd S))
    _ = M * (2 ^ (P.length - S.length) * k) := by ac_rfl

/-- Pure-`Nat` product bound `(∏_{q ∈ P} (2q + 1))^{2Q} ≤ 3^{H_num} * (2^{|P|} * Q)^{2Q}`. -/
theorem prod_two_q_plus_one_pow_le (P : List Nat) (hpr : ∀ q ∈ P, IsPrime q) :
    let Q := listProd P
    (listProd (P.map fun q => 2 * q + 1)) ^ (2 * Q) ≤
      3 ^ harmonicNum P * (2 ^ P.length * Q) ^ (2 * Q) := by
  intro Q
  have haux : ∀ L : List Nat, (∀ q ∈ L, IsPrime q ∧ q ∣ Q) →
      (listProd (L.map fun q => 2 * q + 1)) ^ (2 * Q) ≤
      3 ^ listSum (L.map fun q => Q / q) * (2 ^ L.length * listProd L) ^ (2 * Q) := by
    intro L hL
    induction L with
    | nil => simp [listProd, listSum]
    | cons q qs ih =>
      rcases hL q (List.mem_cons_self ..) with ⟨hq, ⟨k, hk⟩⟩
      have hq0 := isPrime_pos hq
      have hQdiv : Q / q = k := by rw [hk, Nat.mul_div_cancel_left k hq0]
      have h2q : (2 * q + 1) ^ (2 * q) ≤ 3 * (2 * q) ^ (2 * q) :=
        one_plus_inv_pow_le_three (2 * q) (by omega)
      have h2Q : (2 * q + 1) ^ (2 * Q) ≤ 3 ^ k * (2 * q) ^ (2 * Q) := by
        have hexp : 2 * Q = (2 * q) * k := by rw [hk]; ac_rfl
        rw [hexp, Nat.pow_mul (2 * q + 1) (2 * q) k, Nat.pow_mul (2 * q) (2 * q) k]
        calc ((2 * q + 1) ^ (2 * q)) ^ k
            ≤ (3 * (2 * q) ^ (2 * q)) ^ k := Nat.pow_le_pow_left h2q k
          _ = 3 ^ k * ((2 * q) ^ (2 * q)) ^ k := Nat.mul_pow ..
      have ih' := ih (fun r hr => hL r (List.mem_cons_of_mem q hr))
      simp only [List.map_cons, listProd_cons, listSum_cons, List.length_cons, hQdiv]
      rw [Nat.mul_pow, Nat.pow_add]
      calc (2 * q + 1) ^ (2 * Q) * (listProd (qs.map fun q => 2 * q + 1)) ^ (2 * Q)
          ≤ (3 ^ k * (2 * q) ^ (2 * Q)) *
              (3 ^ listSum (qs.map fun q => Q / q) * (2 ^ qs.length * listProd qs) ^ (2 * Q)) :=
            Nat.mul_le_mul h2Q ih'
        _ = (3 ^ k * 3 ^ listSum (qs.map fun q => Q / q)) *
              ((2 * q) ^ (2 * Q) * (2 ^ qs.length * listProd qs) ^ (2 * Q)) := by ac_rfl
        _ = (3 ^ k * 3 ^ listSum (qs.map fun q => Q / q)) *
              ((2 * q) * (2 ^ qs.length * listProd qs)) ^ (2 * Q) := by rw [← Nat.mul_pow]
        _ = 3 ^ k * 3 ^ listSum (qs.map fun q => Q / q) *
              (2 ^ (qs.length + 1) * (q * listProd qs)) ^ (2 * Q) := by
            congr 1; congr 1; rw [Nat.pow_succ']; ac_rfl
  exact haux P (fun q hq => ⟨hpr q hq, mem_dvd_listProd hq⟩)

/-- **Pure-`Nat` Exponential-Moment Tail Bound (`(8/9)^k` geometric decay, ZERO real analysis!):**
    If `H_num ≥ 2 * Q * k` and `2 * Q * T + 2 * Q ≥ 3 * H_num`, then
    `#{z ∈ [1, M] : ω_P(z) ≥ T} * 9^k ≤ 4 * M * 8^k`. -/
theorem exp_moment_omega_tail (P : List Nat) (hnd : P.Nodup) (hpr : ∀ q ∈ P, IsPrime q)
    (M T k : Nat)
    (hHk : 2 * listProd P * k ≤ harmonicNum P)
    (hT : 3 * harmonicNum P ≤ 2 * listProd P * T + 2 * listProd P) :
    ((interval1 M).filter fun z => decide (T ≤ omegaP P z)).length * 9 ^ k ≤ 4 * M * 8 ^ k := by
  let Q := listProd P
  let H := harmonicNum P
  let cnt := ((interval1 M).filter fun z => decide (T ≤ omegaP P z)).length
  have hQpos : 0 < Q := listProd_pos (fun q hq => isPrime_pos (hpr q hq))
  -- Step 1: cnt * 3^T * 2^|P| * Q ≤ M * 2^T * ∏ (2q + 1)
  have hmarkov : cnt * Q * 3 ^ T * 2 ^ P.length ≤ M * 2 ^ T * listProd (P.map fun q => 2 * q + 1) := by
    -- Multiply each term z with T ≤ ω_P(z) ≤ |P| by 2^T: 3^T * 2^|P| ≤ 2^T * (3^{ω} * 2^{|P|-ω})!
    have hpt : ∀ z ∈ interval1 M, decide (T ≤ omegaP P z) = true →
        3 ^ T * 2 ^ P.length ≤ 2 ^ T * (3 ^ omegaP P z * 2 ^ (P.length - omegaP P z)) := by
      intro z _ hz
      have hTz : T ≤ omegaP P z := of_decide_eq_true hz
      have hzp : omegaP P z ≤ P.length := length_filter_le_length _ _
      have hd : P.length = (P.length - omegaP P z) + (omegaP P z - T) + T := by omega
      have h3 : 3 ^ omegaP P z = 3 ^ T * 3 ^ (omegaP P z - T) := by
        rw [← Nat.pow_add]; congr 1; omega
      have h2 : 2 ^ P.length = 2 ^ (P.length - omegaP P z) * 2 ^ (omegaP P z - T) * 2 ^ T := by
        rw [← Nat.pow_add, ← Nat.pow_add, ← hd]
      rw [h3, h2]
      have h23 : 2 ^ (omegaP P z - T) ≤ 3 ^ (omegaP P z - T) := Nat.pow_le_pow_left (by decide) _
      calc 3 ^ T * (2 ^ (P.length - omegaP P z) * 2 ^ (omegaP P z - T) * 2 ^ T)
          = 2 ^ T * 3 ^ T * 2 ^ (P.length - omegaP P z) * 2 ^ (omegaP P z - T) := by ac_rfl
        _ ≤ 2 ^ T * 3 ^ T * 2 ^ (P.length - omegaP P z) * 3 ^ (omegaP P z - T) :=
            Nat.mul_le_mul_left _ h23
        _ = 2 ^ T * (3 ^ T * 3 ^ (omegaP P z - T) * 2 ^ (P.length - omegaP P z)) := by ac_rfl
    have hge := listSum_ge_filter_mul (interval1 M)
      (fun z => 2 ^ T * (3 ^ omegaP P z * 2 ^ (P.length - omegaP P z)))
      (fun z => decide (T ≤ omegaP P z)) (3 ^ T * 2 ^ P.length) hpt
    rw [listSum_map_mul_left] at hge
    have hsum := sum_three_two_omegaP_le P hnd hpr M
    calc cnt * Q * 3 ^ T * 2 ^ P.length
        = Q * (cnt * (3 ^ T * 2 ^ P.length)) := by ac_rfl
      _ ≤ Q * (2 ^ T * listSum ((interval1 M).map fun z => 3 ^ omegaP P z * 2 ^ (P.length - omegaP P z))) :=
          Nat.mul_le_mul_left Q hge
      _ = 2 ^ T * (Q * listSum ((interval1 M).map fun z => 3 ^ omegaP P z * 2 ^ (P.length - omegaP P z))) := by ac_rfl
      _ ≤ 2 ^ T * (M * listProd (P.map fun q => 2 * q + 1)) := Nat.mul_le_mul_left _ hsum
      _ = M * 2 ^ T * listProd (P.map fun q => 2 * q + 1) := by ac_rfl
  -- Step 2: Raise to power 2*Q and apply prod_two_q_plus_one_pow_le!
  have hpow2Q : (cnt * 9 ^ k) ^ (2 * Q) ≤ (4 * M * 8 ^ k) ^ (2 * Q) := by
    -- Cancel common positive factor (2^|P| * Q)^(2Q) * 2^(2QT) * 3^H ... cleanly!
    have h1 := Nat.pow_le_pow_left hmarkov (2 * Q)
    have hprod_bd := prod_two_q_plus_one_pow_le P hpr
    have h2 : (cnt * 3 ^ T) ^ (2 * Q) * (2 ^ P.length * Q) ^ (2 * Q) ≤
        (M * 2 ^ T) ^ (2 * Q) * (3 ^ H * (2 ^ P.length * Q) ^ (2 * Q)) := by
      have hl : (cnt * Q * 3 ^ T * 2 ^ P.length) ^ (2 * Q) =
          (cnt * 3 ^ T) ^ (2 * Q) * (2 ^ P.length * Q) ^ (2 * Q) := by
        rw [← Nat.mul_pow]; congr 1; ac_rfl
      have hr : (M * 2 ^ T * listProd (P.map fun q => 2 * q + 1)) ^ (2 * Q) =
          (M * 2 ^ T) ^ (2 * Q) * (listProd (P.map fun q => 2 * q + 1)) ^ (2 * Q) := Nat.mul_pow ..
      rw [← hl]
      exact Nat.le_trans h1 (by rw [hr]; exact Nat.mul_le_mul_left _ hprod_bd)
    have hpos_fac : 0 < (2 ^ P.length * Q) ^ (2 * Q) :=
      Nat.pow_pos (Nat.mul_pos (Nat.pow_pos (by decide)) hQpos)
    have h3 : (cnt * 3 ^ T) ^ (2 * Q) ≤ (M * 2 ^ T) ^ (2 * Q) * 3 ^ H := by
      have h2' : (cnt * 3 ^ T) ^ (2 * Q) * (2 ^ P.length * Q) ^ (2 * Q) ≤
          ((M * 2 ^ T) ^ (2 * Q) * 3 ^ H) * (2 ^ P.length * Q) ^ (2 * Q) := by
        calc (cnt * 3 ^ T) ^ (2 * Q) * (2 ^ P.length * Q) ^ (2 * Q)
            ≤ (M * 2 ^ T) ^ (2 * Q) * (3 ^ H * (2 ^ P.length * Q) ^ (2 * Q)) := h2
          _ = ((M * 2 ^ T) ^ (2 * Q) * 3 ^ H) * (2 ^ P.length * Q) ^ (2 * Q) := by ac_rfl
      exact Nat.le_of_mul_le_mul_right h2' hpos_fac
    -- Now compare (3/2)^{2QT} vs 3^H using 2QT + 2Q ≥ 3H!
    -- Specifically, multiply h3 by 3^(2Q) and use 3^(2QT + 2Q) ≥ 3^(3H) and 2^(2QT) ≤ 2^(2QT):
    -- Wait: let d = 2QT + 2Q - 3H ≥ 0. Since 2 ≤ 3, 2^d ≤ 3^d!
    -- Therefore: 3^(2QT + 2Q) = 3^(3H) * 3^d = 27^H * 3^d, and 2^(2QT + 2Q) = 2^(3H) * 2^d = 8^H * 2^d!
    -- So cnt^(2Q) * 27^H * 3^d ≤ (2 * M)^(2Q) * 3^H * 8^H * 2^d  (where 2^(2Q) ≤ 4^(2Q) / 2^(2Q))!
    -- Cancel 3^H (positive) and use 2^d ≤ 3^d and 3^(2Q) ≤ 2^(2Q) * 2^(2Q) = 4^(2Q)!!
    have h3_rew : cnt ^ (2 * Q) * 3 ^ (2 * Q * T) ≤ M ^ (2 * Q) * 2 ^ (2 * Q * T) * 3 ^ H := by
      rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at h3
      rwa [Nat.mul_comm T (2 * Q)] at h3
    have hT' : 3 * H ≤ 2 * Q * T + 2 * Q := hT
    let d := 2 * Q * T + 2 * Q - 3 * H
    have h2QT : 2 * Q * T + 2 * Q = 3 * H + d := by omega
    have h4 : cnt ^ (2 * Q) * (3 ^ (3 * H) * 3 ^ d) ≤
        M ^ (2 * Q) * (3 ^ (2 * Q) * 2 ^ (2 * Q * T)) * 3 ^ H := by
      have hm := Nat.mul_le_mul_right (3 ^ (2 * Q)) h3_rew
      have hl : cnt ^ (2 * Q) * 3 ^ (2 * Q * T) * 3 ^ (2 * Q) =
          cnt ^ (2 * Q) * (3 ^ (3 * H) * 3 ^ d) := by
        rw [Nat.mul_assoc, ← Nat.pow_add, h2QT, Nat.pow_add]
      rw [← hl]
      calc cnt ^ (2 * Q) * 3 ^ (2 * Q * T) * 3 ^ (2 * Q)
          ≤ M ^ (2 * Q) * 2 ^ (2 * Q * T) * 3 ^ H * 3 ^ (2 * Q) := hm
        _ = M ^ (2 * Q) * (3 ^ (2 * Q) * 2 ^ (2 * Q * T)) * 3 ^ H := by ac_rfl
    -- Note 3^(2Q) * 2^(2QT) ≤ 2^(2Q) * 2^(2Q) * 2^(2QT) = 4^(2Q) * 2^(2QT) = 2^(2Q) * 2^(2QT + 2Q)
    -- Wait: 3 ≤ 4 = 2^2, so 3^(2Q) ≤ 4^(2Q), AND 2^(2QT) ≤ 2^(2QT + 2Q) = 2^(3H) * 2^d = 8^H * 2^d!
    have h3le4 : 3 ^ (2 * Q) * 2 ^ (2 * Q * T) ≤ 4 ^ (2 * Q) * (8 ^ H * 2 ^ d) := by
      have ha : 3 ^ (2 * Q) ≤ 4 ^ (2 * Q) := Nat.pow_le_pow_left (by decide) _
      have hb : 2 ^ (2 * Q * T) ≤ 8 ^ H * 2 ^ d := by
        calc 2 ^ (2 * Q * T) ≤ 2 ^ (2 * Q * T + 2 * Q) := Nat.pow_le_pow_right (by decide) (by omega)
          _ = 2 ^ (3 * H + d) := by rw [h2QT]
          _ = 2 ^ (3 * H) * 2 ^ d := Nat.pow_add ..
          _ = 8 ^ H * 2 ^ d := by rw [Nat.pow_mul]
      exact Nat.mul_le_mul ha hb
    have h5 : cnt ^ (2 * Q) * (9 ^ H * 3 ^ H * 3 ^ d) ≤
        (4 * M) ^ (2 * Q) * (8 ^ H * 3 ^ H * 3 ^ d) := by
      have h27 : 3 ^ (3 * H) = 9 ^ H * 3 ^ H := by
        rw [Nat.pow_mul, ← Nat.mul_pow]
      have h2d : 2 ^ d ≤ 3 ^ d := Nat.pow_le_pow_left (by decide) d
      calc cnt ^ (2 * Q) * (9 ^ H * 3 ^ H * 3 ^ d)
          = cnt ^ (2 * Q) * (3 ^ (3 * H) * 3 ^ d) := by rw [h27]
        _ ≤ M ^ (2 * Q) * (3 ^ (2 * Q) * 2 ^ (2 * Q * T)) * 3 ^ H := h4
        _ ≤ M ^ (2 * Q) * (4 ^ (2 * Q) * (8 ^ H * 2 ^ d)) * 3 ^ H :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h3le4)
        _ ≤ M ^ (2 * Q) * (4 ^ (2 * Q) * (8 ^ H * 3 ^ d)) * 3 ^ H :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2d)))
        _ = (4 * M) ^ (2 * Q) * (8 ^ H * 3 ^ H * 3 ^ d) := by rw [Nat.mul_pow]; ac_rfl
    have hpos3 : 0 < 3 ^ H * 3 ^ d := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
    have h6 : cnt ^ (2 * Q) * 9 ^ H ≤ (4 * M) ^ (2 * Q) * 8 ^ H := by
      have h5' : (cnt ^ (2 * Q) * 9 ^ H) * (3 ^ H * 3 ^ d) ≤
          ((4 * M) ^ (2 * Q) * 8 ^ H) * (3 ^ H * 3 ^ d) := by
        calc (cnt ^ (2 * Q) * 9 ^ H) * (3 ^ H * 3 ^ d)
            = cnt ^ (2 * Q) * (9 ^ H * 3 ^ H * 3 ^ d) := by ac_rfl
          _ ≤ (4 * M) ^ (2 * Q) * (8 ^ H * 3 ^ H * 3 ^ d) := h5
          _ = ((4 * M) ^ (2 * Q) * 8 ^ H) * (3 ^ H * 3 ^ d) := by ac_rfl
      exact Nat.le_of_mul_le_mul_right h5' hpos3
    -- Finally use H ≥ 2 * Q * k: split H = 2*Q*k + rem, cancel 8^rem ≤ 9^rem!
    have hHk' : 2 * Q * k ≤ H := hHk
    let rem := H - 2 * Q * k
    have hHsplit : H = 2 * Q * k + rem := by omega
    have h7 : (cnt * 9 ^ k) ^ (2 * Q) * 8 ^ rem ≤ (4 * M * 8 ^ k) ^ (2 * Q) * 8 ^ rem := by
      have h89 : 8 ^ rem ≤ 9 ^ rem := Nat.pow_le_pow_left (by decide) rem
      have h9pow : (9 ^ k) ^ (2 * Q) = 9 ^ (2 * Q * k) := by rw [← Nat.pow_mul, Nat.mul_comm]
      have h8pow : (8 ^ k) ^ (2 * Q) = 8 ^ (2 * Q * k) := by rw [← Nat.pow_mul, Nat.mul_comm]
      calc (cnt * 9 ^ k) ^ (2 * Q) * 8 ^ rem
          = cnt ^ (2 * Q) * 9 ^ (2 * Q * k) * 8 ^ rem := by rw [Nat.mul_pow, h9pow]
        _ ≤ cnt ^ (2 * Q) * 9 ^ (2 * Q * k) * 9 ^ rem := Nat.mul_le_mul_left _ h89
        _ = cnt ^ (2 * Q) * 9 ^ H := by rw [Nat.mul_assoc, ← Nat.pow_add, ← hHsplit]
        _ ≤ (4 * M) ^ (2 * Q) * 8 ^ H := h6
        _ = (4 * M) ^ (2 * Q) * 8 ^ (2 * Q * k) * 8 ^ rem := by
            rw [hHsplit, Nat.pow_add]; ac_rfl
        _ = (4 * M * 8 ^ k) ^ (2 * Q) * 8 ^ rem := by rw [← h8pow, ← Nat.mul_pow]
    exact Nat.le_of_mul_le_mul_right h7 (Nat.pow_pos (by decide))
  exact (pow_le_pow_iff (by omega : 0 < 2 * Q)).mp hpow2Q

/-- Elementary geometric decay of `(8/9)^k`: for every `C`, there exists `k` with `C * 8^k ≤ 9^k`. -/
theorem exists_pow_eight_nine_le (C : Nat) : ∃ k : Nat, C * 8 ^ k ≤ 9 ^ k := by
  -- Use (9/8)^8 > 2, specifically 2 * 8^8 = 33554432 ≤ 43046721 = 9^8!
  have hstep : ∀ m : Nat, 2 ^ m * 8 ^ (8 * m) ≤ 9 ^ (8 * m) := by
    intro m
    induction m with
    | zero => decide
    | succ m ih =>
      have hbase : 2 * 8 ^ 8 ≤ 9 ^ 8 := by decide
      have he : 8 * (m + 1) = 8 * m + 8 := by omega
      rw [he, Nat.pow_succ', Nat.pow_add, Nat.pow_add]
      calc 2 * 2 ^ m * (8 ^ (8 * m) * 8 ^ 8)
          = (2 * 8 ^ 8) * (2 ^ m * 8 ^ (8 * m)) := by ac_rfl
        _ ≤ 9 ^ 8 * 9 ^ (8 * m) := Nat.mul_le_mul hbase ih
        _ = 9 ^ (8 * m) * 9 ^ 8 := Nat.mul_comm _ _
  refine ⟨8 * C, ?_⟩
  have hC2 : C ≤ 2 ^ C := by
    induction C with
    | zero => decide
    | succ c ihc =>
      rw [Nat.pow_succ']
      have h1 : 1 ≤ 2 ^ c := Nat.one_le_pow c 2 (by decide)
      omega
  exact Nat.le_trans (Nat.mul_le_mul_right _ hC2) (hstep C)

/-! ### 6. Main Theorem: Erdős's (1955) Multiplication Table Theorem -/

/-- **Erdős's (1955) Multiplication Table Theorem (Zero-Mathlib, Pure-`Nat`):**
    For every rational `a / b > 0` (`a, b ≥ 1`), there exists `N₀` such that for ALL
    `X ≥ N₀` and `Y ≥ N₀`, the multiplication table `M(X, Y) = |{i * j : 1 ≤ i ≤ X, 1 ≤ j ≤ Y}|`
    satisfies `b * M(X, Y) ≤ a * (X * Y)`. -/
theorem erdos_multiplication_table_zero_density (a b : Nat) (ha : 0 < a) (hb : 0 < b) :
    ∃ N₀ : Nat, ∀ X Y : Nat, N₀ ≤ X → N₀ ≤ Y → b * multTableSize X Y ≤ a * (X * Y) := by
  -- Choose k so that 8 * b * 8^k ≤ a * 9^k (so 4 * (8/9)^k ≤ a / (2b))
  rcases exists_pow_eight_nine_le (8 * b) with ⟨k, hk⟩
  -- Choose target harmonic threshold B ≥ max (2 * k) (1000 * b + 16)
  let B := max (2 * k) (1000 * b + 16)
  rcases exists_primes_harmonic_ge B with ⟨P, hP_inc, hP_pr, hP_hm⟩
  have hP_nd : P.Nodup := List.Pairwise.imp (fun h => Nat.ne_of_lt h) hP_inc
  let Q := listProd P
  let H := harmonicNum P
  have hQpos : 0 < Q := listProd_pos (fun q hq => isPrime_pos (hP_pr q hq))
  have hHQ : B * Q ≤ H := hP_hm
  refine ⟨2 * P.length + 1, fun X Y hX hY => ?_⟩
  -- Thresholds:
  --   t = (7 * H) / (8 * Q)         (so 8 * Q * t ≤ 7 * H and 8 * Q * t + 8 * Q > 7 * H)
  --   K = H / (4 * Q)               (so 4 * Q * K ≤ H and K ≥ 250 * b + 4 ≥ 1)
  --   T = 2 * t - K                 (check: 2 * Q * T + 2 * Q ≥ 3 * H? Let's verify cleanly!)
  -- Wait: 2 * (7/8) - 1/4 = 3/2! Check exact integer rounding:
  --   8 * Q * t ≥ 7 * H - 8 * Q  =>  4 * Q * (2*t) ≥ 7 * H - 8 * Q
  --   4 * Q * K ≤ H
  --   Wait: 4 * Q * (2*t - K) ≥ 6 * H - 8 * Q  =>  2 * Q * (2*t - K) + 4 * Q ≥ 3 * H!
  --   To get `2 * Q * T + 2 * Q ≥ 3 * H`, pick `t = (7 * H) / (8 * Q)` and `K = (H / (4 * Q)) - 2`!
  --   Check: 4 * Q * K ≤ H - 4 * Q (since K ≤ H/(4Q) - 1), so 4 * Q * (2*t - K) ≥ 6 * H - 4 * Q,
  --   hence 2 * Q * (2*t - K) + 2 * Q ≥ 3 * H!! EXACT!
  let t := (7 * H) / (8 * Q)
  let K := H / (4 * Q) - 1
  have hBge : 16 ≤ B := Nat.le_trans (by omega) (Nat.le_max_right ..)
  have hHge16Q : 16 * Q ≤ H := Nat.le_trans (Nat.mul_le_mul_right Q hBge) hHQ
  have hKpos : 1 ≤ K := by
    have h4 : 4 ≤ H / (4 * Q) := by
      have : 4 * (4 * Q) ≤ H := by omega
      exact (Nat.le_div_iff_mul_le (by omega)).mpr this
    omega
  have h4QK : 4 * Q * K + 4 * Q ≤ H := by
    have h1 : (4 * Q) * (H / (4 * Q)) ≤ H := Nat.mul_div_le H (4 * Q)
    have h2 : K + 1 = H / (4 * Q) := by omega
    calc 4 * Q * K + 4 * Q = (4 * Q) * (K + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ = (4 * Q) * (H / (4 * Q)) := by rw [h2]
      _ ≤ H := h1
  have h8Qt_le : 8 * Q * t ≤ 7 * H := Nat.mul_div_le (7 * H) (8 * Q)
  have h8Qt_gt : 7 * H < 8 * Q * t + 8 * Q := by
    have hm : 8 * Q * t + (7 * H) % (8 * Q) = 7 * H := Nat.div_add_mod (7 * H) (8 * Q)
    have hlt := Nat.mod_lt (7 * H) (by omega : 0 < 8 * Q)
    omega
  have hKle2t : K ≤ 2 * t := by
    have h1 : 4 * Q * K ≤ H - 4 * Q := by omega
    have h2 : H ≤ 7 * H - 8 * Q := by omega
    have : 4 * Q * K ≤ 8 * Q * t := by omega
    have h1 : 4 * Q * K ≤ 4 * Q * (2 * t) := by
      calc 4 * Q * K ≤ 8 * Q * t := this
        _ = 4 * Q * (2 * t) := by ac_rfl
    exact Nat.le_of_mul_le_mul_left h1 (by omega)
  let T := 2 * t - K
  have hT_cond : 3 * H ≤ 2 * Q * T + 2 * Q := by
    have h4QT : 4 * Q * T = 8 * Q * t - 4 * Q * K := by
      simp only [T]
      rw [Nat.mul_sub]
      have h8 : 4 * Q * (2 * t) = 8 * Q * t := by
        calc 4 * Q * (2 * t) = (4 * 2) * Q * t := by ac_rfl
          _ = 8 * Q * t := rfl
      rw [h8]
    have h6H : 6 * H ≤ 4 * Q * T + 4 * Q := by omega
    have h2 : 2 * (3 * H) ≤ 2 * (2 * Q * T + 2 * Q) := by
      rw [Nat.mul_add]
      have e1 : 2 * (2 * Q * T) = 4 * Q * T := by
        calc 2 * (2 * Q * T) = (2 * 2) * Q * T := by ac_rfl
          _ = 4 * Q * T := rfl
      have e2 : 2 * (2 * Q) = 4 * Q := by
        calc 2 * (2 * Q) = (2 * 2) * Q := by ac_rfl
          _ = 4 * Q := rfl
      rw [e1, e2]; omega
    exact Nat.le_of_mul_le_mul_left h2 (by decide)
  -- Partition multTableList X Y into 4 buckets:
  --   B1: a has ω_P(a) < t  (at most badA * Y pairs)
  --   B2: b has ω_P(b) < t  (at most X * badB pairs)
  --   B3: ω_P(gcd(a, b)) ≥ K (at most (X*Y)/K pairs)
  --   B4: remaining products z = a*b ∈ [1, X*Y] have ω_P(z) ≥ 2*t - K = T (at most highZ distinct values!)
  let badA := (interval1 X).filter fun u => decide (omegaP P u < t)
  let badB := (interval1 Y).filter fun v => decide (omegaP P v < t)
  let pairs := (interval1 X).flatMap fun u => (interval1 Y).map fun v => (u, v)
  let badG := pairs.filter fun p => decide (K ≤ omegaP P (Nat.gcd p.1 p.2))
  let highZ := (interval1 (X * Y)).filter fun z => decide (T ≤ omegaP P z)
  let coverList :=
    (badA.flatMap fun u => (interval1 Y).map fun v => u * v) ++
    ((interval1 X).flatMap fun u => badB.map fun v => u * v) ++
    (badG.map fun p => p.1 * p.2) ++
    highZ
  have hcover : ∀ z ∈ multTableList X Y, z ∈ coverList := by
    intro z hz
    rcases (mem_multTableList_iff X Y z).mp hz with ⟨u, v, hu1, huX, hv1, hvY, rfl⟩
    by_cases h1 : omegaP P u < t
    · simp only [coverList, List.mem_append]
      left; left; left
      rw [List.mem_flatMap]
      refine ⟨u, List.mem_filter.mpr ⟨(mem_interval1_iff X u).mpr ⟨hu1, huX⟩, decide_eq_true h1⟩, ?_⟩
      exact List.mem_map.mpr ⟨v, (mem_interval1_iff Y v).mpr ⟨hv1, hvY⟩, rfl⟩
    · by_cases h2 : omegaP P v < t
      · simp only [coverList, List.mem_append]
        left; left; right
        rw [List.mem_flatMap]
        refine ⟨u, (mem_interval1_iff X u).mpr ⟨hu1, huX⟩, ?_⟩
        exact List.mem_map.mpr ⟨v, List.mem_filter.mpr ⟨(mem_interval1_iff Y v).mpr ⟨hv1, hvY⟩, decide_eq_true h2⟩, rfl⟩
      · by_cases h3 : K ≤ omegaP P (Nat.gcd u v)
        · simp only [coverList, List.mem_append]
          left; right
          rw [List.mem_map]
          refine ⟨(u, v), List.mem_filter.mpr ⟨?_, decide_eq_true h3⟩, rfl⟩
          simp only [pairs, List.mem_flatMap, List.mem_map, mem_interval1_iff]
          exact ⟨u, ⟨hu1, huX⟩, v, ⟨hv1, hvY⟩, rfl⟩
        · simp only [coverList, List.mem_append]
          right
          rw [List.mem_filter, mem_interval1_iff]
          have huv1 : 1 ≤ u * v := Nat.mul_pos hu1 hv1
          have huvXY : u * v ≤ X * Y := Nat.mul_le_mul huX hvY
          have hom := omegaP_mul_ge P hP_pr u v
          have hTz : T ≤ omegaP P (u * v) := by omega
          exact ⟨⟨huv1, huvXY⟩, decide_eq_true hTz⟩
  have hlen_cov : multTableSize X Y ≤ badA.length * Y + X * badB.length + badG.length + highZ.length := by
    have h1 := length_dedup_le_of_subset hcover
    have hlen1 : (badA.flatMap fun u => (interval1 Y).map fun v => u * v).length = badA.length * Y := by
      have haux : ∀ L : List Nat, (L.flatMap fun u => (interval1 Y).map fun v => u * v).length = L.length * Y := by
        intro L; induction L with
        | nil => simp
        | cons x xs ih => simp [List.flatMap_cons, length_interval1, ih, Nat.succ_mul, Nat.add_comm]
      exact haux badA
    have hlen2 : ((interval1 X).flatMap fun u => badB.map fun v => u * v).length = X * badB.length := by
      have haux : ∀ L : List Nat, (L.flatMap fun u => badB.map fun v => u * v).length = L.length * badB.length := by
        intro L; induction L with
        | nil => simp
        | cons x xs ih => simp [List.flatMap_cons, ih, Nat.succ_mul, Nat.add_comm]
      rw [haux (interval1 X), length_interval1]
    have hlen3 : (badG.map fun p => p.1 * p.2).length = badG.length := List.length_map _
    simp only [coverList, List.length_append, hlen1, hlen2, hlen3] at h1
    exact h1
  -- Bound each of the 4 terms cleanly!
  have hB1 : badA.length * H ≤ 192 * Q * X :=
    turan_small_omega_bound P hP_nd hP_pr X t (by omega) h8Qt_le
  have hB2 : badB.length * H ≤ 192 * Q * Y :=
    turan_small_omega_bound P hP_nd hP_pr Y t (by omega) h8Qt_le
  have hB3 : badG.length * K ≤ X * Y :=
    gcd_omega_tail_bound P hP_inc hP_pr X Y K
  have hHk : 2 * Q * k ≤ H := by
    have h2kB : 2 * k ≤ B := Nat.le_max_left ..
    calc 2 * Q * k = (2 * k) * Q := by ac_rfl
      _ ≤ B * Q := Nat.mul_le_mul_right Q h2kB
      _ ≤ H := hHQ
  have hB4 : highZ.length * 9 ^ k ≤ 4 * (X * Y) * 8 ^ k :=
    exp_moment_omega_tail P hP_nd hP_pr (X * Y) T k hHk hT_cond
  -- Now bound each piece * (8 * b) ≤ (a * X * Y) (wait: sum of 4 pieces * b ≤ a * X * Y!):
  -- Piece 1: badA.length * Y * (8 * b) ≤ X * Y (since H ≥ (1000*b + 16)*Q => 192 * 8 * b * Q ≤ 1536 * b * Q... wait!)
  -- Let's make the constants crystal-clear:
  --   badA * Y * (4 * b) ≤ (4 * b * 192 * Q / H) * X * Y = (768 * b * Q / H) * X * Y ≤ (768 / 1000) * X * Y!
  --   Even cleaner: bound EACH of the 4 pieces by:
  --     (1) 5 * b * (badA.length * Y) ≤ X * Y  (since 5 * 192 = 960 ≤ 1000!)
  --     (2) 5 * b * (X * badB.length) ≤ X * Y  (since 5 * 192 = 960 ≤ 1000!)
  --     (3) 5 * b * badG.length       ≤ X * Y  (since K ≥ 250 * b + 3 ≥ 5 * b!)
  --     (4) 2 * b * highZ.length      ≤ X * Y  (since 2 * b * 4 * 8^k = 8 * b * 8^k ≤ 9^k!)
  --   WAIT: 1/5 + 1/5 + 1/5 + 1/2 = 1.1 > 1! Change 5 to 6? 1/6 + 1/6 + 1/6 + 1/2 = 1.0 EXACTLY!!
  --   Check 6 * 192 = 1152 > 1000 -> just use 8 * b for badA, badB, badG, and 2 * b for highZ:
  --     1/8 + 1/8 + 1/8 + 1/2 = 7/8 < 1!
  --     For 8 * 192 = 1536, we need B ≥ 1600 * b + 16! Wait: above we wrote 1000 * b + 16.
  --     Let's just use `4 * 192 = 768 < 1000` => 1/4 + 1/4 + 1/4 + 1/4 = 1!
  --     Check `4 * b * highZ.length`: need `4 * b * 4 * 8^k = 16 * b * 8^k ≤ 9^k`!
  --     Wait: we ALREADY have `a ≥ 1`, so `16 * b` works directly for `a = 1`, hence for ALL `a ≥ 1`!
  --     Wait: above we called `exists_pow_eight_nine_le (8 * b)`. Let's prove each piece ≤ (1/4) * X * Y using `8` or adjust above!
  --     Wait: `badG.length * K ≤ X * Y` with `K ≥ 250 * b`: `100 * b * badG.length ≤ X * Y` (only 1/100)!
  --     And `5 * 192 = 960 ≤ 1000`, so:
  --       badA * Y ≤ (1 / (5*b)) * X * Y  (0.20)
  --       X * badB ≤ (1 / (5*b)) * X * Y  (0.20)
  --       badG     ≤ (1 / (10*b)) * X * Y (0.10)
  --       highZ    ≤ (1 / (2*b)) * X * Y  (0.50)
  --     TOTAL = 0.20 + 0.20 + 0.10 + 0.50 = 1.00 EXACTLY!!
  have hB1000 : 1000 * b + 16 ≤ B := Nat.le_max_right ..
  have hH1000 : (1000 * b + 16) * Q ≤ H := Nat.le_trans (Nat.mul_le_mul_right Q hB1000) hHQ
  have hP1 : 5 * b * (badA.length * Y) ≤ X * Y := by
    have hmul : (5 * b * (badA.length * Y)) * H ≤ (X * Y) * H := by
      calc (5 * b * (badA.length * Y)) * H
          = 5 * b * Y * (badA.length * H) := by ac_rfl
        _ ≤ 5 * b * Y * (192 * Q * X) := Nat.mul_le_mul_left _ hB1
        _ = (X * Y) * (960 * b * Q) := by ac_rfl
        _ ≤ (X * Y) * H := Nat.mul_le_mul_left _ (by
            calc 960 * b * Q ≤ (1000 * b + 16) * Q := Nat.mul_le_mul_right Q (by omega)
              _ ≤ H := hH1000)
    exact Nat.le_of_mul_le_mul_right hmul (by omega : 0 < H)
  have hP2 : 5 * b * (X * badB.length) ≤ X * Y := by
    have hmul : (5 * b * (X * badB.length)) * H ≤ (X * Y) * H := by
      calc (5 * b * (X * badB.length)) * H
          = 5 * b * X * (badB.length * H) := by ac_rfl
        _ ≤ 5 * b * X * (192 * Q * Y) := Nat.mul_le_mul_left _ hB2
        _ = (X * Y) * (960 * b * Q) := by ac_rfl
        _ ≤ (X * Y) * H := Nat.mul_le_mul_left _ (by
            calc 960 * b * Q ≤ (1000 * b + 16) * Q := Nat.mul_le_mul_right Q (by omega)
              _ ≤ H := hH1000)
    exact Nat.le_of_mul_le_mul_right hmul (by omega : 0 < H)
  have hP3 : 10 * b * badG.length ≤ X * Y := by
    have h10bK : 10 * b ≤ K := by
      have hdiv : 250 * b + 4 ≤ H / (4 * Q) := by
        apply (Nat.le_div_iff_mul_le (by omega : 0 < 4 * Q)).mpr
        calc (250 * b + 4) * (4 * Q) = (250 * 4) * b * Q + (4 * 4) * Q := by rw [Nat.add_mul]; ac_rfl
          _ = (1000 * b + 16) * Q := by rw [Nat.add_mul]
          _ ≤ H := hH1000
      omega
    calc 10 * b * badG.length = badG.length * (10 * b) := Nat.mul_comm _ _
      _ ≤ badG.length * K := Nat.mul_le_mul_left _ h10bK
      _ ≤ X * Y := hB3
  have hP4 : 2 * b * highZ.length ≤ X * Y := by
    have hmul : (2 * b * highZ.length) * 9 ^ k ≤ (X * Y) * 9 ^ k := by
      calc (2 * b * highZ.length) * 9 ^ k
          = 2 * b * (highZ.length * 9 ^ k) := by ac_rfl
        _ ≤ 2 * b * (4 * (X * Y) * 8 ^ k) := Nat.mul_le_mul_left _ hB4
        _ = (X * Y) * ((2 * 4) * b * 8 ^ k) := by ac_rfl
        _ = (X * Y) * (8 * b * 8 ^ k) := rfl
        _ ≤ (X * Y) * 9 ^ k := Nat.mul_le_mul_left _ hk
    exact Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos (by decide))
  -- Combine: 10 * (b * multTableSize X Y) ≤ 10 * (X * Y) ≤ 10 * (a * (X * Y))!
  have h10 : 10 * (b * multTableSize X Y) ≤ 10 * (X * Y) := by
    have hle := Nat.mul_le_mul_left (10 * b) hlen_cov
    calc 10 * (b * multTableSize X Y)
        = 10 * b * multTableSize X Y := by ac_rfl
      _ ≤ 10 * b * (badA.length * Y + X * badB.length + badG.length + highZ.length) := hle
      _ = 2 * (5 * b * (badA.length * Y)) + 2 * (5 * b * (X * badB.length)) +
          (10 * b * badG.length) + 5 * (2 * b * highZ.length) := by
          simp only [Nat.mul_add]
          have e1 : 10 * b * (badA.length * Y) = 2 * (5 * b * (badA.length * Y)) := by
            calc 10 * b * (badA.length * Y) = (2 * 5) * b * (badA.length * Y) := rfl
              _ = 2 * (5 * b * (badA.length * Y)) := by ac_rfl
          have e2 : 10 * b * (X * badB.length) = 2 * (5 * b * (X * badB.length)) := by
            calc 10 * b * (X * badB.length) = (2 * 5) * b * (X * badB.length) := rfl
              _ = 2 * (5 * b * (X * badB.length)) := by ac_rfl
          have e4 : 10 * b * highZ.length = 5 * (2 * b * highZ.length) := by
            calc 10 * b * highZ.length = (5 * 2) * b * highZ.length := rfl
              _ = 5 * (2 * b * highZ.length) := by ac_rfl
          rw [e1, e2, e4]
      _ ≤ 2 * (X * Y) + 2 * (X * Y) + (X * Y) + 5 * (X * Y) := by
          have := Nat.mul_le_mul_left 2 hP1
          have := Nat.mul_le_mul_left 2 hP2
          have := Nat.mul_le_mul_left 5 hP4
          omega
      _ = 10 * (X * Y) := by omega
  have h1 : b * multTableSize X Y ≤ X * Y := Nat.le_of_mul_le_mul_left h10 (by decide)
  exact Nat.le_trans h1 (Nat.le_mul_of_pos_left (X * Y) ha)

end CrownSweep.ErdosMultiplicationTable
