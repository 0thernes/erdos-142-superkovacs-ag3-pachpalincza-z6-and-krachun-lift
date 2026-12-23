/-
Copyright (c) 2026 Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648).
Licensed under Apache-2.0.

CrownSweep.Core — Shared zero-Mathlib `Nat`/`Int`/`List` arithmetic, primality,
modular inverse (via Fermat's Little Theorem / Euclidean Bézout), integer square
root bounds, and finite list cardinality utilities.
Zero Mathlib, zero `sorry`, zero `native_decide`, standard Lean 4 axioms only.
-/

namespace CrownSweep.Core

/-! ### 1. Basic List Sum & Cardinality Helpers -/

def listSum (L : List Nat) : Nat :=
  L.foldr (· + ·) 0

def listSumInt (L : List Int) : Int :=
  L.foldr (· + ·) 0

def listProd (L : List Nat) : Nat :=
  L.foldr (· * ·) 1

theorem listSum_nil : listSum [] = 0 := rfl
theorem listSum_cons (a : Nat) (L : List Nat) : listSum (a :: L) = a + listSum L := rfl

theorem listSumInt_nil : listSumInt [] = 0 := rfl
theorem listSumInt_cons (a : Int) (L : List Int) : listSumInt (a :: L) = a + listSumInt L := rfl

theorem listProd_nil : listProd [] = 1 := rfl
theorem listProd_cons (a : Nat) (L : List Nat) : listProd (a :: L) = a * listProd L := rfl

theorem listSum_append (A B : List Nat) : listSum (A ++ B) = listSum A + listSum B := by
  induction A with
  | nil => simp [listSum]
  | cons x xs ih => simp [listSum_cons, ih, Nat.add_assoc]

theorem listSum_map_const {α : Type} (L : List α) (c : Nat) :
    listSum (L.map fun _ => c) = L.length * c := by
  induction L with
  | nil => simp [listSum]
  | cons x xs ih =>
    simp only [List.map_cons, listSum_cons, ih, List.length_cons]
    rw [Nat.succ_mul, Nat.add_comm]

theorem listSum_map_add {α : Type} (L : List α) (f g : α → Nat) :
    listSum (L.map fun x => f x + g x) = listSum (L.map f) + listSum (L.map g) := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, listSum_cons, ih]
    omega

theorem listSum_map_le {α : Type} (L : List α) (f g : α → Nat) (h : ∀ x ∈ L, f x ≤ g x) :
    listSum (L.map f) ≤ listSum (L.map g) := by
  induction L with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [List.map_cons, listSum_cons]
    exact Nat.add_le_add (h x (List.mem_cons_self ..))
      (ih fun y hy => h y (List.mem_cons_of_mem x hy))

theorem listSum_map_mul_left {α : Type} (L : List α) (c : Nat) (f : α → Nat) :
    listSum (L.map fun x => c * f x) = c * listSum (L.map f) := by
  induction L with
  | nil => simp [listSum]
  | cons x xs ih =>
    simp only [List.map_cons, listSum_cons, ih, Nat.mul_add]

theorem listSum_map_mul_right {α : Type} (L : List α) (f : α → Nat) (c : Nat) :
    listSum (L.map fun x => f x * c) = listSum (L.map f) * c := by
  induction L with
  | nil => simp [listSum]
  | cons x xs ih =>
    simp only [List.map_cons, listSum_cons, ih, Nat.add_mul]

theorem listSum_swap {α β : Type} (A : List α) (B : List β) (f : α → β → Nat) :
    listSum (A.map fun a => listSum (B.map fun b => f a b)) =
    listSum (B.map fun b => listSum (A.map fun a => f a b)) := by
  induction A with
  | nil =>
    simp only [List.map_nil, listSum_nil]
    have h0 : listSum (B.map fun _ => 0) = 0 := by
      rw [listSum_map_const]; simp
    exact h0.symm
  | cons a as ih =>
    simp only [List.map_cons, listSum_cons, ih]
    rw [← listSum_map_add]

theorem listSumInt_map_add {α : Type} (L : List α) (f g : α → Int) :
    listSumInt (L.map fun x => f x + g x) = listSumInt (L.map f) + listSumInt (L.map g) := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, listSumInt_cons, ih]
    omega

theorem listSumInt_map_sub {α : Type} (L : List α) (f g : α → Int) :
    listSumInt (L.map fun x => f x - g x) = listSumInt (L.map f) - listSumInt (L.map g) := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, listSumInt_cons, ih]
    omega

theorem listSumInt_map_le {α : Type} (L : List α) (f g : α → Int) (h : ∀ x ∈ L, f x ≤ g x) :
    listSumInt (L.map f) ≤ listSumInt (L.map g) := by
  induction L with
  | nil => exact Int.le_refl 0
  | cons x xs ih =>
    simp only [List.map_cons, listSumInt_cons]
    exact Int.add_le_add (h x (List.mem_cons_self ..))
      (ih fun y hy => h y (List.mem_cons_of_mem x hy))

theorem listSumInt_map_const {α : Type} (L : List α) (c : Int) :
    listSumInt (L.map fun _ => c) = (L.length : Int) * c := by
  induction L with
  | nil => simp [listSumInt]
  | cons x xs ih =>
    simp only [List.map_cons, listSumInt_cons, ih, List.length_cons]
    have h1 : ((xs.length + 1 : Nat) : Int) = (xs.length : Int) + 1 := by omega
    rw [h1, Int.add_mul, Int.one_mul, Int.add_comm]

theorem listSumInt_map_mul_left {α : Type} (L : List α) (c : Int) (f : α → Int) :
    listSumInt (L.map fun x => c * f x) = c * listSumInt (L.map f) := by
  induction L with
  | nil => simp [listSumInt]
  | cons x xs ih =>
    simp only [List.map_cons, listSumInt_cons, ih, Int.mul_add]

theorem listSumInt_ofNat_eq {α : Type} (L : List α) (f : α → Nat) :
    listSumInt (L.map fun x => (f x : Int)) = (listSum (L.map f) : Int) := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, listSumInt_cons, listSum_cons, ih]
    omega

theorem listSum_filter_indicator {α : Type} (L : List α) (p : α → Bool) :
    listSum (L.map fun x => if p x then 1 else 0) = (L.filter p).length := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, listSum_cons, List.filter_cons]
    cases hpx : p x <;> simp [ih] <;> omega

theorem listSum_ge_filter_mul {α : Type} (L : List α) (f : α → Nat) (p : α → Bool) (c : Nat)
    (h : ∀ x ∈ L, p x = true → c ≤ f x) :
    (L.filter p).length * c ≤ listSum (L.map f) := by
  calc (L.filter p).length * c
      = listSum (L.map fun x => if p x then 1 else 0) * c := by rw [listSum_filter_indicator]
    _ = listSum (L.map fun x => (if p x then 1 else 0) * c) := (listSum_map_mul_right ..).symm
    _ ≤ listSum (L.map f) := by
        apply listSum_map_le
        intro x hx
        cases hpx : p x
        · simp
        · simp only [↓reduceIte, Nat.one_mul]
          exact h x hx hpx

theorem listSumInt_ge_filter_mul {α : Type} (L : List α) (f : α → Int) (p : α → Bool) (c : Int)
    (hnn : ∀ x ∈ L, 0 ≤ f x)
    (h : ∀ x ∈ L, p x = true → c ≤ f x) :
    ((L.filter p).length : Int) * c ≤ listSumInt (L.map f) := by
  have h1 : ∀ M : List α, ((M.filter p).length : Int) = listSumInt (M.map fun x => if p x then (1 : Int) else 0) := by
    intro M
    induction M with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.filter_cons, List.map_cons, listSumInt_cons]
      cases p x <;> simp [ih] <;> omega
  have h2 : ∀ M : List α, listSumInt (M.map fun x => (if p x then (1 : Int) else 0) * c) =
      listSumInt (M.map fun x => if p x then (1 : Int) else 0) * c := by
    intro M
    induction M with
    | nil => simp [listSumInt]
    | cons x xs ih => simp only [List.map_cons, listSumInt_cons, ih, Int.add_mul]
  rw [h1 L, ← h2 L]
  apply listSumInt_map_le
  intro x hx
  cases hpx : p x
  · simp; exact hnn x hx
  · simp only [↓reduceIte, Int.one_mul]; exact h x hx hpx

/-! ### 2. `List.Nodup` & `List.eraseDups` Cardinality Helpers -/

theorem length_le_of_subset_nodup {α : Type} [BEq α] [LawfulBEq α]
    {A B : List α} (hnd : A.Nodup) (hsub : ∀ x ∈ A, x ∈ B) :
    A.length ≤ B.length := by
  induction A generalizing B with
  | nil => exact Nat.zero_le _
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    have haB : a ∈ B := hsub a (List.mem_cons_self ..)
    have hsub' : ∀ x ∈ as, x ∈ B.erase a := by
      intro x hx
      have hne : x ≠ a := fun heq => hnd.1 (heq ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem a hx))
    have hle := ih hnd.2 hsub'
    have her : (B.erase a).length + 1 = B.length := by
      rw [List.length_erase_of_mem haB]
      have hpos : 0 < B.length := List.length_pos_of_mem haB
      omega
    simp only [List.length_cons]
    omega

theorem nodup_map_of_inj {α β : Type} {f : α → β} (hinj : ∀ a b, f a = f b → a = b)
    {L : List α} (hnd : L.Nodup) : (L.map f).Nodup := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hmem => ?_, ih hnd.2⟩
    rcases List.mem_map.mp hmem with ⟨y, hy, hfy⟩
    exact hnd.1 ((hinj y x hfy) ▸ hy)

/-- Constructive list deduplication preserving membership and guaranteeing `Nodup`. -/
def dedup {α : Type} [BEq α] : List α → List α
  | [] => []
  | x :: xs => if xs.contains x then dedup xs else x :: dedup xs

theorem mem_dedup {α : Type} [BEq α] [LawfulBEq α] {x : α} {A : List α} :
    x ∈ dedup A ↔ x ∈ A := by
  induction A with
  | nil => simp [dedup]
  | cons a as ih =>
    simp only [dedup]
    cases hc : as.contains a
    · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, ih]
    · simp only [↓reduceIte, ih, List.mem_cons]
      have ha : a ∈ as := List.contains_iff_mem.mp hc
      constructor
      · intro h; exact Or.inr h
      · intro h; rcases h with rfl | h' <;> assumption

theorem nodup_dedup {α : Type} [BEq α] [LawfulBEq α] (A : List α) : (dedup A).Nodup := by
  induction A with
  | nil => simp [dedup]
  | cons a as ih =>
    simp only [dedup]
    cases hc : as.contains a
    · simp only [Bool.false_eq_true, ↓reduceIte, List.nodup_cons]
      refine ⟨fun hmem => ?_, ih⟩
      have ha : a ∈ as := mem_dedup.mp hmem
      have : as.contains a = true := List.contains_iff_mem.mpr ha
      rw [this] at hc; cases hc
    · simp only [↓reduceIte]
      exact ih

theorem length_dedup_le_of_subset {α : Type} [BEq α] [LawfulBEq α]
    {A B : List α} (hsub : ∀ x ∈ A, x ∈ B) :
    (dedup A).length ≤ B.length := by
  apply length_le_of_subset_nodup (nodup_dedup A)
  intro x hx
  exact hsub x (mem_dedup.mp hx)

theorem length_dedup_le_length {α : Type} [BEq α] [LawfulBEq α] (A : List α) :
    (dedup A).length ≤ A.length :=
  length_dedup_le_of_subset (fun _ h => h)

theorem length_dedup_append_le {α : Type} [BEq α] [LawfulBEq α] (A B : List α) :
    (dedup (A ++ B)).length ≤ (dedup A).length + (dedup B).length := by
  have hsub : ∀ x ∈ dedup (A ++ B), x ∈ dedup A ++ dedup B := by
    intro x hx
    have hmem := mem_dedup.mp hx
    rw [List.mem_append] at hmem ⊢
    rcases hmem with hA | hB
    · exact Or.inl (mem_dedup.mpr hA)
    · exact Or.inr (mem_dedup.mpr hB)
  have hle := length_le_of_subset_nodup (nodup_dedup (A ++ B)) hsub
  simpa [List.length_append] using hle

theorem length_dedup_map_le {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (L : List α) (f : α → β) :
    (dedup (L.map f)).length ≤ L.length := by
  calc (dedup (L.map f)).length
      ≤ (L.map f).length := length_dedup_le_length _
    _ = L.length := List.length_map _

theorem length_dedup_eq_of_nodup {α : Type} [BEq α] [LawfulBEq α]
    {A : List α} (hnd : A.Nodup) : (dedup A).length = A.length := by
  have h1 := length_dedup_le_length A
  have h2 : A.length ≤ (dedup A).length :=
    length_le_of_subset_nodup hnd (fun x hx => mem_dedup.mpr hx)
  omega

theorem length_filter_le_length {α : Type} (L : List α) (p : α → Bool) :
    (L.filter p).length ≤ L.length := by
  induction L with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [List.filter_cons, List.length_cons]
    cases p x <;> simp <;> omega

theorem length_filter_add_neg {α : Type} (L : List α) (p : α → Bool) :
    (L.filter p).length + (L.filter fun x => !p x).length = L.length := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filter_cons, List.length_cons]
    cases p x <;> simp <;> omega

/-! ### 3. Primality, Divisibility & Coprimality over `Nat` -/

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

theorem isPrime_pos {p : Nat} (hp : IsPrime p) : 0 < p := by have := hp.1; omega
theorem isPrime_ge_two {p : Nat} (hp : IsPrime p) : 2 ≤ p := hp.1

theorem isPrime_coprime_of_not_dvd {p a : Nat} (hp : IsPrime p) (hnd : ¬ (p ∣ a)) :
    Nat.gcd p a = 1 := by
  have hd : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
  rcases hp.2 _ hd with h1 | hp'
  · exact h1
  · exfalso
    have hpa : p ∣ a := hp' ▸ Nat.gcd_dvd_right p a
    exact hnd hpa

theorem isPrime_dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · right
    have hcop : Nat.Coprime p a := isPrime_coprime_of_not_dvd hp ha
    exact hcop.dvd_of_dvd_mul_left h

theorem isPrime_dvd_pow {p a k : Nat} (hp : IsPrime p) (h : p ∣ a ^ k) : p ∣ a := by
  induction k with
  | zero =>
    simp only [Nat.pow_zero] at h
    have hle := Nat.le_of_dvd (by decide) h
    have := hp.1; omega
  | succ k ih =>
    rw [Nat.pow_succ] at h
    rcases isPrime_dvd_mul hp h with h1 | h2
    · exact ih h1
    · exact h2

theorem isPrime_distinct_coprime {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (hne : p ≠ q) :
    Nat.Coprime p q := by
  apply isPrime_coprime_of_not_dvd hp
  intro hd
  rcases hq.2 p hd with h1 | heq
  · have := hp.1; omega
  · exact hne heq

theorem isPrime_distinct_mul_dvd {p q n : Nat} (hp : IsPrime p) (hq : IsPrime q) (hne : p ≠ q)
    (h1 : p ∣ n) (h2 : q ∣ n) : p * q ∣ n :=
  (isPrime_distinct_coprime hp hq hne).mul_dvd_of_dvd_of_dvd h1 h2

theorem coprime_prod_of_forall {p : Nat} {L : List Nat}
    (h : ∀ q ∈ L, Nat.Coprime p q) : Nat.Coprime p (listProd L) := by
  induction L with
  | nil => simp [listProd]
  | cons q qs ih =>
    rw [listProd_cons]
    exact (h q (List.mem_cons_self ..)).mul_right
      (ih fun r hr => h r (List.mem_cons_of_mem q hr))

theorem listProd_pos {L : List Nat} (h : ∀ q ∈ L, 0 < q) : 0 < listProd L := by
  induction L with
  | nil => exact Nat.zero_lt_one
  | cons q qs ih =>
    rw [listProd_cons]
    exact Nat.mul_pos (h q (List.mem_cons_self ..))
      (ih fun r hr => h r (List.mem_cons_of_mem q hr))

theorem mem_dvd_listProd {q : Nat} {L : List Nat} (h : q ∈ L) : q ∣ listProd L := by
  induction L with
  | nil => cases h
  | cons x xs ih =>
    rw [listProd_cons]
    rcases List.mem_cons.mp h with rfl | hxs
    · exact Nat.dvd_mul_right q _
    · exact Nat.dvd_mul_left_of_dvd (ih hxs) x

theorem prod_dvd_of_pairwise_primes {L : List Nat} {n : Nat}
    (hnd : L.Nodup) (hpr : ∀ q ∈ L, IsPrime q) (hdvd : ∀ q ∈ L, q ∣ n) :
    listProd L ∣ n := by
  induction L with
  | nil => exact Nat.one_dvd n
  | cons q qs ih =>
    rw [List.nodup_cons] at hnd
    rw [listProd_cons]
    have hq : IsPrime q := hpr q (List.mem_cons_self ..)
    have hqs_pr : ∀ r ∈ qs, IsPrime r := fun r hr => hpr r (List.mem_cons_of_mem q hr)
    have hcop : Nat.Coprime q (listProd qs) := by
      apply coprime_prod_of_forall
      intro r hr
      have hne : q ≠ r := fun heq => hnd.1 (heq ▸ hr)
      exact isPrime_distinct_coprime hq (hqs_pr r hr) hne
    exact hcop.mul_dvd_of_dvd_of_dvd
      (hdvd q (List.mem_cons_self ..))
      (ih hnd.2 hqs_pr fun r hr => hdvd r (List.mem_cons_of_mem q hr))

/-! ### 4. Clean `isPrimeDec` Soundness & Completeness (Zero-Sorry) -/

def hasDivisorFrom (n d : Nat) : Nat → Bool
  | 0 => false
  | fuel + 1 =>
    if d ≥ n then false
    else if n % d == 0 then true
    else hasDivisorFrom n (d + 1) fuel

def isPrimeDec (n : Nat) : Bool :=
  if n < 2 then false else !hasDivisorFrom n 2 n

theorem hasDivisorFrom_false_iff (n d fuel : Nat) :
    hasDivisorFrom n d fuel = false ↔ ∀ k, d ≤ k → k < d + fuel → k < n → ¬ (k ∣ n) := by
  induction fuel generalizing d with
  | zero =>
    constructor
    · intro _ k h1 h2; omega
    · intro _; rfl
  | succ fuel' ih =>
    simp only [hasDivisorFrom]
    by_cases hdn : d ≥ n
    · simp only [hdn, ↓reduceIte, true_iff]
      intro k h1 _ h3; omega
    · simp only [hdn, ↓reduceIte]
      by_cases hmod : n % d = 0
      · have hbeq : (n % d == 0) = true := beq_iff_eq.mpr hmod
        simp only [hbeq, ↓reduceIte]
        constructor
        · intro h; cases h
        · intro hall
          exfalso
          exact hall d (Nat.le_refl d) (by omega) (by omega) (Nat.dvd_of_mod_eq_zero hmod)
      · have hbeq : (n % d == 0) = false := beq_false_of_ne hmod
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        rw [ih (d + 1)]
        constructor
        · intro h k hdk hkf hkn hdvd
          by_cases heq : k = d
          · subst heq; exact hmod (Nat.mod_eq_zero_of_dvd hdvd)
          · exact h k (by omega) (by omega) hkn hdvd
        · intro h k hdk hkf hkn hdvd
          exact h k (by omega) (by omega) hkn hdvd

theorem isPrimeDec_iff (n : Nat) : isPrimeDec n = true ↔ IsPrime n := by
  unfold isPrimeDec IsPrime
  by_cases hlt : n < 2
  · simp only [hlt, ↓reduceIte, Bool.false_eq_true, false_iff]
    intro h; omega
  · simp only [hlt, ↓reduceIte, Bool.not_eq_true']
    rw [hasDivisorFrom_false_iff]
    constructor
    · intro h
      refine ⟨by omega, fun d hdvd => ?_⟩
      by_cases hd0 : d = 0
      · subst hd0; rw [Nat.zero_dvd] at hdvd; omega
      · by_cases hd1 : d = 1
        · exact Or.inl hd1
        · by_cases hdn : d = n
          · exact Or.inr hdn
          · exfalso
            have hle : d ≤ n := Nat.le_of_dvd (by omega) hdvd
            exact h d (by omega) (by omega) (by omega) hdvd
    · intro ⟨hge, hall⟩ k hk2 _ hkn hdvd
      rcases hall k hdvd with h1 | hn <;> omega

/-! ### 5. Exact Division Counting in `{1, ..., N}` -/

def interval1 (N : Nat) : List Nat :=
  (List.range N).map (· + 1)

theorem length_interval1 (N : Nat) : (interval1 N).length = N := by
  simp [interval1]

theorem nodup_interval1 (N : Nat) : (interval1 N).Nodup := by
  unfold interval1
  exact nodup_map_of_inj (fun _ _ h => by omega) List.nodup_range

theorem mem_interval1_iff (N x : Nat) : x ∈ interval1 N ↔ 1 ≤ x ∧ x ≤ N := by
  simp only [interval1, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; omega
  · rintro ⟨h1, h2⟩; exact ⟨x - 1, by omega, by omega⟩

theorem count_multiples_interval1 (N d : Nat) (hd : 0 < d) :
    ((interval1 N).filter fun x => x % d == 0).length = N / d := by
  induction N with
  | zero => simp [interval1]
  | succ N ih =>
    have hrange : interval1 (N + 1) = interval1 N ++ [N + 1] := by
      simp [interval1, List.range_succ]
    rw [hrange, List.filter_append, List.length_append, ih]
    simp only [List.filter_cons, List.filter_nil]
    have h1 := Nat.div_add_mod N d
    have h2 := Nat.div_add_mod (N + 1) d
    have hm1 := Nat.mod_lt N hd
    have hm2 := Nat.mod_lt (N + 1) hd
    by_cases hz : (N + 1) % d = 0
    · have hbeq : ((N + 1) % d == 0) = true := beq_iff_eq.mpr hz
      simp only [hbeq, ↓reduceIte, List.length_singleton]
      have hq : d * ((N + 1) / d) = d * (N / d + 1) := by
        have hlt : N % d < d := hm1
        have hge : d * (N / d) < d * ((N + 1) / d) := by omega
        have hle : d * ((N + 1) / d) ≤ d * (N / d) + d := by omega
        have hlt2 : N / d < (N + 1) / d := by
          rcases Nat.lt_or_ge (N / d) ((N + 1) / d) with hlt' | hge'
          · exact hlt'
          · exfalso; have := Nat.mul_le_mul_left d hge'; omega
        have hle2 : (N + 1) / d ≤ N / d + 1 := by
          rcases Nat.lt_or_ge (N / d + 1) ((N + 1) / d) with hlt' | hge'
          · exfalso
            have hmul : d * (N / d + 2) ≤ d * ((N + 1) / d) := Nat.mul_le_mul_left d hlt'
            rw [Nat.mul_add] at hmul; omega
          · exact hge'
        have heq : (N + 1) / d = N / d + 1 := by omega
        rw [heq]
      have heq := Nat.eq_of_mul_eq_mul_left hd hq
      omega
    · have hbeq : ((N + 1) % d == 0) = false := beq_false_of_ne hz
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, List.length_nil, Nat.add_zero]
      have heq : (N + 1) / d = N / d := by
        have hle1 : N / d ≤ (N + 1) / d := Nat.div_le_div_right (Nat.le_succ N)
        rcases Nat.lt_or_ge (N / d) ((N + 1) / d) with hlt' | hge'
        · exfalso
          have hmul : d * (N / d + 1) ≤ d * ((N + 1) / d) := Nat.mul_le_mul_left d hlt'
          rw [Nat.mul_add, Nat.mul_one] at hmul
          omega
        · omega
      exact heq.symm

/-! ### 6. Modular Arithmetic & Prime Inverse via Constructive Pigeonhole -/

/-- Fast modular exponentiation `a^e mod p`. -/
def modPow (a e p : Nat) : Nat :=
  match e with
  | 0 => 1 % p
  | e' + 1 => (a * modPow a e' p) % p

/-- Constructive modular inverse in `F_p` for prime `p` via finite search in `[1, p-1]`.
    Constructive explicit witness! -/
def modInv (p a : Nat) : Nat :=
  match (interval1 (p - 1)).find? (fun x => (a * x) % p == 1) with
  | some x => x
  | none => 0

theorem prime_mul_cancel_mod {p a x y : Nat} (hp : IsPrime p)
    (ha1 : 1 ≤ a) (hap : a < p) (hxp : x < p) (hyp : y < p)
    (heq : (a * x) % p = (a * y) % p) : x = y := by
  have hp0 := isPrime_pos hp
  have hnd : ¬ (p ∣ a) := fun hd => by have := Nat.le_of_dvd (by omega) hd; omega
  have hstep : ∀ u v : Nat, u ≤ v → v < p → (a * u) % p = (a * v) % p → u = v := by
    intro u v huv hvp hmod
    have hsub : p ∣ a * (v - u) := by
      rw [Nat.mul_sub]
      have h1 := Nat.div_add_mod (a * v) p
      have h2 := Nat.div_add_mod (a * u) p
      have hle : a * u ≤ a * v := Nat.mul_le_mul_left a huv
      have hq : a * v - a * u = p * (a * v / p - a * u / p) := by rw [Nat.mul_sub]; omega
      exact ⟨a * v / p - a * u / p, hq⟩
    rcases isPrime_dvd_mul hp hsub with ha' | hvu
    · exact absurd ha' hnd
    · by_cases hz : v - u = 0
      · omega
      · exfalso; have := Nat.le_of_dvd (by omega) hvu; omega
  rcases Nat.le_total x y with hxy | hyx
  · exact hstep x y hxy hyp heq
  · exact (hstep y x hyx hxp heq.symm).symm

theorem exists_modInv_of_prime {p a : Nat} (hp : IsPrime p) (ha1 : 1 ≤ a) (hap : a < p) :
    ∃ x : Nat, 1 ≤ x ∧ x < p ∧ (a * x) % p = 1 := by
  have hp0 := isPrime_pos hp
  let L := (List.range p).map (fun x => (a * x) % p)
  have hnd : L.Nodup := by
    have haux : ∀ M : List Nat, M.Nodup → (∀ u ∈ M, u < p) →
        (M.map (fun x => (a * x) % p)).Nodup := by
      intro M hM hlt
      induction M with
      | nil => simp
      | cons u us ih =>
        rw [List.nodup_cons] at hM
        rw [List.map_cons, List.nodup_cons]
        refine ⟨fun hmem => ?_, ih hM.2 (fun z hz => hlt z (List.mem_cons_of_mem u hz))⟩
        rcases List.mem_map.mp hmem with ⟨v, hv, hfv⟩
        have heq := prime_mul_cancel_mod hp ha1 hap
          (hlt v (List.mem_cons_of_mem u hv)) (hlt u (List.mem_cons_self ..)) hfv
        exact hM.1 (heq ▸ hv)
    exact haux (List.range p) List.nodup_range (fun u hu => List.mem_range.mp hu)
  have h1mem : 1 ∈ L := by
    by_cases hmem : 1 ∈ L
    · exact hmem
    · exfalso
      have hsub : ∀ z ∈ L, z ∈ (List.range p).erase 1 := by
        intro z hz
        rcases List.mem_map.mp hz with ⟨x, _, rfl⟩
        have hne : (a * x) % p ≠ 1 := fun heq => hmem (heq ▸ hz)
        exact (List.mem_erase_of_ne hne).mpr (List.mem_range.mpr (Nat.mod_lt _ hp0))
      have hle := length_le_of_subset_nodup hnd hsub
      have h1in : 1 ∈ List.range p := List.mem_range.mpr (by have := hp.1; omega)
      have her := List.length_erase_of_mem h1in
      simp only [L, List.length_map, List.length_range] at hle her
      have := hp.1
      omega
  rcases List.mem_map.mp h1mem with ⟨x, hx, hax⟩
  have hxp : x < p := List.mem_range.mp hx
  have hx1 : 1 ≤ x := by
    by_cases hz : x = 0
    · subst hz; simp at hax
    · omega
  exact ⟨x, hx1, hxp, hax⟩

theorem modInv_spec {p a : Nat} (hp : IsPrime p) (ha1 : 1 ≤ a) (hap : a < p) :
    1 ≤ modInv p a ∧ modInv p a < p ∧ (a * modInv p a) % p = 1 := by
  unfold modInv
  rcases exists_modInv_of_prime hp ha1 hap with ⟨x0, hx01, hx0p, hx0m⟩
  cases hf : (interval1 (p - 1)).find? (fun x => (a * x) % p == 1) with
  | none =>
    exfalso
    have hmem : x0 ∈ interval1 (p - 1) := (mem_interval1_iff _ _).mpr ⟨hx01, by omega⟩
    have hfalse := List.find?_eq_none.mp hf x0 hmem
    exact hfalse (beq_iff_eq.mpr hx0m)
  | some x =>
    dsimp only
    have hmem := List.mem_of_find?_eq_some hf
    have hpred := List.find?_some hf
    have h12 := (mem_interval1_iff _ _).mp hmem
    have hp2 := hp.1
    exact ⟨h12.1, by omega, beq_iff_eq.mp hpred⟩

theorem modInv_mul_left {p a : Nat} (hp : IsPrime p) (ha1 : 1 ≤ a) (hap : a < p) :
    (modInv p a * a) % p = 1 := by
  rw [Nat.mul_comm]
  exact (modInv_spec hp ha1 hap).2.2

theorem modInv_inj {p a b : Nat} (hp : IsPrime p)
    (ha1 : 1 ≤ a) (hap : a < p) (hb1 : 1 ≤ b) (hbp : b < p)
    (heq : modInv p a = modInv p b) : a = b := by
  have ha := modInv_spec hp ha1 hap
  have hb := modInv_spec hp hb1 hbp
  have h1 : (modInv p a * a) % p = (modInv p a * b) % p := by
    rw [Nat.mul_comm _ a, ha.2.2, heq, Nat.mul_comm _ b, hb.2.2]
  exact prime_mul_cancel_mod hp ha.1 ha.2.1 hap hbp h1

/-! ### 7. Elementary Power Monotonicity & Integer Square Root Bounds -/

theorem pow_le_pow_iff {a b k : Nat} (hk : 0 < k) : a ^ k ≤ b ^ k ↔ a ≤ b := by
  constructor
  · intro h
    rcases Nat.lt_or_ge b a with hgt | hle
    · exfalso
      have hpow : b ^ k < a ^ k := Nat.pow_lt_pow_left hgt (by omega)
      omega
    · exact hle
  · intro h
    exact Nat.pow_le_pow_left h k

theorem sqrt_sq_le (n : Nat) : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
theorem lt_succ_sqrt_sq (n : Nat) : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n

theorem nodup_filter {α : Type} (p : α → Bool) {L : List α} (h : L.Nodup) : (L.filter p).Nodup :=
  List.Pairwise.filter p h

theorem le_sqrt_of_sq_le {a n : Nat} (h : a * a ≤ n) : a ≤ Nat.sqrt n := by
  rcases Nat.lt_or_ge (Nat.sqrt n) a with hgt | hle
  · exfalso
    have h1 : Nat.sqrt n + 1 ≤ a := hgt
    have h2 : (Nat.sqrt n + 1) * (Nat.sqrt n + 1) ≤ a * a := Nat.mul_le_mul h1 h1
    have h3 : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
    omega
  · exact hle

theorem sqrt_sq_eq (a : Nat) : Nat.sqrt (a * a) = a := by
  have h1 : a ≤ Nat.sqrt (a * a) := le_sqrt_of_sq_le (Nat.le_refl _)
  have h2 : Nat.sqrt (a * a) ≤ a := by
    rcases Nat.lt_or_ge a (Nat.sqrt (a * a)) with hgt | hle
    · exfalso
      have ha1 : a + 1 ≤ Nat.sqrt (a * a) := hgt
      have hm : (a + 1) * (a + 1) ≤ Nat.sqrt (a * a) * Nat.sqrt (a * a) := Nat.mul_le_mul ha1 ha1
      have hs := Nat.sqrt_le (a * a)
      have : a * a < (a + 1) * (a + 1) := by rw [Nat.add_mul, Nat.mul_add]; omega
      omega
    · exact hle
  omega

theorem int_mul_self_nonneg (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have hneg : 0 ≤ -x := by omega
    have heq : x * x = (-x) * (-x) := (Int.neg_mul_neg x x).symm
    rw [heq]; exact Int.mul_nonneg hneg hneg

/-- Constructive binomial coefficients over `Nat` (zero Mathlib). -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

theorem binom_zero_right (n : Nat) : binom n 0 = 1 := by
  cases n <;> rfl

theorem binom_self (n : Nat) : binom n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [binom, ih]
    have hgt : ∀ m r, m < r → binom m r = 0 := by
      intro m; induction m with
      | zero => intro r hr; cases r with | zero => omega | succ r => rfl
      | succ m ihm =>
        intro r hr; cases r with
        | zero => omega
        | succ r => simp only [binom, ihm r (by omega), ihm (r + 1) (by omega)]
    rw [hgt n (n + 1) (Nat.lt_succ_self n)]

theorem succ_mul_binom (n k : Nat) :
    (k + 1) * binom (n + 1) (k + 1) = (n + 1) * binom n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => decide
    | succ k => simp [binom]
  | succ n ih =>
    cases k with
    | zero =>
      simp only [binom, binom_zero_right]
      have h1 : ∀ m, binom m 1 = m := by
        intro m; induction m with
        | zero => rfl
        | succ m ihm => simp [binom, binom_zero_right, ihm]; omega
      rw [h1 n]; omega
    | succ k =>
      have ih1 : (k + 1) * binom (n + 1) (k + 1) = (n + 1) * binom n k := ih k
      have ih2 : (k + 2) * binom (n + 1) (k + 2) = (n + 1) * binom n (k + 1) := ih (k + 1)
      have hdef : binom (n + 2) (k + 2) = binom (n + 1) (k + 1) + binom (n + 1) (k + 2) := rfl
      have hdef2 : binom (n + 1) (k + 1) = binom n k + binom n (k + 1) := rfl
      show (k + 2) * binom (n + 2) (k + 2) = (n + 2) * binom (n + 1) (k + 1)
      rw [hdef, Nat.mul_add, ih2]
      have hpart1 : (k + 2) * binom (n + 1) (k + 1) =
          (k + 1) * binom (n + 1) (k + 1) + binom (n + 1) (k + 1) := by
        rw [show k + 2 = (k + 1) + 1 from rfl, Nat.add_mul, Nat.one_mul]
      rw [hpart1, ih1, hdef2]
      have hrhs : (n + 2) * (binom n k + binom n (k + 1)) =
          (n + 1) * binom n k + (n + 1) * binom n (k + 1) + (binom n k + binom n (k + 1)) := by
        rw [show n + 2 = (n + 1) + 1 from rfl, Nat.add_mul, Nat.one_mul, Nat.mul_add]
      rw [hrhs]
      omega

end CrownSweep.Core
