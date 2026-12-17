import GroupApproximation.Contracting.Counter
import GroupApproximation.Manuscript.NonMFNotes.Full.Kharlampovich.Minsky
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Tactic.Ring

/-!
# Minsky machines as multiplication by fractions

A configuration of a Minsky machine consists of a command number `s` and of the numbers `v k` of coins in the glasses.
Take different primes `p s` for the commands and `p k` for the glasses, and write the configuration as the natural
number `p s * ∏ p k ^ v k` (`code`). Let `P` be the product of all these primes. The residue of the code modulo `P`
shows which command is to be executed and which glasses are empty. And a step of the machine multiplies the code by a
fraction that depends only on this residue. So the machine is a map `n ↦ u n * n / P` as in the file `Counter.lean`
(this is Conway's idea). `haltsAt_code_iff`: the code of a configuration halts if and only if the machine takes the
configuration to the stop configuration.
-/

set_option autoImplicit false

open GroupApproximation.Full.Kharlampovich

namespace ContractingGroup.Conjugacy

/-- Different primes for the elements of a finite set. -/
theorem exists_primes (I : Type) [Finite I] : ∃ p : I → ℕ, Function.Injective p ∧ ∀ i, (p i).Prime := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin I
  exact ⟨fun i => (Nat.infinite_setOf_prime.natEmbedding _ (e i)).1,
    fun i j h => e.injective (Fin.ext ((Nat.infinite_setOf_prime.natEmbedding _).injective (Subtype.ext h))),
    fun i => (Nat.infinite_setOf_prime.natEmbedding _ (e i)).2⟩

section Glasses

variable {K : ℕ}

/-- The part of the code that belongs to the glasses. -/
def glasses (q : Fin K → ℕ) (v : Fin K → ℕ) : ℕ := ∏ k, q k ^ v k

theorem glasses_add (q v : Fin K → ℕ) (k : Fin K) :
    glasses q (Function.update v k (v k + 1)) = q k * glasses q v := by
  have h1 : q k ^ Function.update v k (v k + 1) k * ∏ l ∈ Finset.univ.erase k, q l ^ Function.update v k (v k + 1) l =
      ∏ l, q l ^ Function.update v k (v k + 1) l :=
    Finset.mul_prod_erase Finset.univ (fun l => q l ^ Function.update v k (v k + 1) l) (Finset.mem_univ k)
  have h2 : q k ^ v k * ∏ l ∈ Finset.univ.erase k, q l ^ v l = ∏ l, q l ^ v l :=
    Finset.mul_prod_erase Finset.univ (fun l => q l ^ v l) (Finset.mem_univ k)
  have h3 : ∏ l ∈ Finset.univ.erase k, q l ^ Function.update v k (v k + 1) l = ∏ l ∈ Finset.univ.erase k, q l ^ v l :=
    Finset.prod_congr rfl fun l hl => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
  rw [glasses, glasses, ← h1, ← h2, h3, Function.update_self, pow_succ', mul_assoc]

theorem glasses_sub (q v : Fin K → ℕ) (k : Fin K) (h : 0 < v k) :
    glasses q v = q k * glasses q (Function.update v k (v k - 1)) := by
  rw [← glasses_add]
  congr 1
  funext l
  by_cases hl : l = k
  · subst hl
    rw [Function.update_self, Function.update_self]
    omega
  · rw [Function.update_of_ne hl, Function.update_of_ne hl]

theorem glasses_pos {q : Fin K → ℕ} (hq : ∀ k, 0 < q k) (v : Fin K → ℕ) : 0 < glasses q v :=
  Finset.prod_pos fun k _ => pow_pos (hq k) (v k)

end Glasses

section Code

variable {K N : ℕ}

/-- The code of a configuration. -/
def code (p : Fin (N + 1) ⊕ Fin K → ℕ) (c : Minsky.Cfg K N) : ℕ :=
  p (.inl c.state) * glasses (fun k => p (.inr k)) c.glass

/-- The product of all primes. -/
def modulus (p : Fin (N + 1) ⊕ Fin K → ℕ) : ℕ := ∏ i, p i

/-- The residue `m` allows the instruction `R.2` for the command number `R.1`. -/
def Allowed (p : Fin (N + 1) ⊕ Fin K → ℕ) (R : Fin (N + 1) × Minsky.Instr K N) (m : ℕ) : Prop :=
  p (.inl R.1) ∣ m ∧
    match R.2 with
    | .add _ _ => True
    | .sub k _ => p (.inr k) ∣ m
    | .zero k _ => ¬p (.inr k) ∣ m

/-- The product of all primes times the fraction by which the instruction multiplies the code. -/
def factor (p : Fin (N + 1) ⊕ Fin K → ℕ) (R : Fin (N + 1) × Minsky.Instr K N) : ℕ :=
  match R.2 with
  | .add k j => modulus p / p (.inl R.1) * (p (.inr k) * p (.inl j))
  | .sub k j => modulus p / (p (.inl R.1) * p (.inr k)) * p (.inl j)
  | .zero _ j => modulus p / p (.inl R.1) * p (.inl j)

open Classical in
/-- The function `u` of the machine: the factor of an instruction that is allowed, `0` at the stop configuration, and
the product of all primes otherwise. -/
noncomputable def rate (M : Minsky.Machine K N) (p : Fin (N + 1) ⊕ Fin K → ℕ) (r : ZMod (modulus p)) : ℕ :=
  if h : ∃ R ∈ M.prog, Allowed p R r.val then factor p h.choose
  else if p (.inl 0) ∣ r.val ∧ ∀ k, ¬p (.inr k) ∣ r.val then 0 else modulus p

variable {p : Fin (N + 1) ⊕ Fin K → ℕ}

theorem dvd_modulus (i : Fin (N + 1) ⊕ Fin K) : p i ∣ modulus p := Finset.dvd_prod_of_mem p (Finset.mem_univ i)

theorem modulus_pos (hp : ∀ i, (p i).Prime) : 0 < modulus p := Finset.prod_pos fun i _ => (hp i).pos

theorem one_lt_modulus (hp : ∀ i, (p i).Prime) : 1 < modulus p :=
  (hp (.inl 0)).one_lt.trans_le (Nat.le_of_dvd (modulus_pos hp) (dvd_modulus _))

/-- A divisor of the modulus sees only the residue. -/
theorem dvd_mod_iff_dvd {k m n : ℕ} (h : k ∣ n) : k ∣ m % n ↔ k ∣ m := by
  have h1 : m % n % k = m % k := Nat.mod_mod_of_dvd m h
  constructor
  · intro h2
    exact Nat.dvd_of_mod_eq_zero (h1.symm.trans (Nat.mod_eq_zero_of_dvd h2))
  · intro h2
    exact Nat.dvd_of_mod_eq_zero (h1.trans (Nat.mod_eq_zero_of_dvd h2))

theorem dvd_val_iff (i : Fin (N + 1) ⊕ Fin K) (n : ℕ) : p i ∣ (n : ZMod (modulus p)).val ↔ p i ∣ n := by
  rw [ZMod.val_natCast, dvd_mod_iff_dvd (dvd_modulus i)]

theorem code_pos (hp : ∀ i, (p i).Prime) (c : Minsky.Cfg K N) : 0 < code p c :=
  Nat.mul_pos (hp _).pos (glasses_pos (fun k => (hp (.inr k)).pos) _)

theorem eq_of_dvd_glasses (hinj : Function.Injective p) (hp : ∀ i, (p i).Prime) (i : Fin (N + 1) ⊕ Fin K)
    (v : Fin K → ℕ) (h : p i ∣ glasses (fun k => p (.inr k)) v) : ∃ k, i = .inr k ∧ 0 < v k := by
  obtain ⟨k, _, hk⟩ := (hp i).prime.exists_mem_finset_dvd h
  refine ⟨k, hinj ((Nat.prime_dvd_prime_iff_eq (hp i) (hp _)).1 ((hp i).dvd_of_dvd_pow hk)), ?_⟩
  refine Nat.pos_of_ne_zero fun h0 => ?_
  have hk' : p i ∣ p (.inr k) ^ v k := hk
  rw [h0, pow_zero] at hk'
  exact (hp i).one_lt.ne' (Nat.dvd_one.1 hk')

theorem state_dvd_iff (hinj : Function.Injective p) (hp : ∀ i, (p i).Prime) (c : Minsky.Cfg K N) (t : Fin (N + 1)) :
    p (.inl t) ∣ code p c ↔ t = c.state := by
  constructor
  · intro h
    rcases (hp _).dvd_mul.1 h with h1 | h1
    · exact Sum.inl.inj (hinj ((Nat.prime_dvd_prime_iff_eq (hp _) (hp _)).1 h1))
    · obtain ⟨k, h2, _⟩ := eq_of_dvd_glasses hinj hp _ _ h1
      exact absurd h2 Sum.inl_ne_inr
  · rintro rfl
    exact dvd_mul_right _ _

theorem glass_dvd_iff (hinj : Function.Injective p) (hp : ∀ i, (p i).Prime) (c : Minsky.Cfg K N) (k : Fin K) :
    p (.inr k) ∣ code p c ↔ 0 < c.glass k := by
  constructor
  · intro h
    rcases (hp _).dvd_mul.1 h with h1 | h1
    · exact absurd (hinj ((Nat.prime_dvd_prime_iff_eq (hp _) (hp _)).1 h1)) Sum.inr_ne_inl
    · obtain ⟨l, h2, h3⟩ := eq_of_dvd_glasses hinj hp _ _ h1
      rwa [Sum.inr.inj h2]
  · intro h
    rw [code, glasses_sub (fun k => p (.inr k)) c.glass k h]
    exact Dvd.dvd.mul_left (dvd_mul_right _ _) _

/-! ### The factors -/

theorem pair_dvd_modulus (hinj : Function.Injective p) (hp : ∀ i, (p i).Prime) (t : Fin (N + 1)) (k : Fin K) {m : ℕ}
    (h1 : p (.inl t) ∣ m) (h2 : p (.inr k) ∣ m) : p (.inl t) * p (.inr k) ∣ m :=
  Nat.Coprime.mul_dvd_of_dvd_of_dvd
    ((Nat.coprime_primes (hp _) (hp _)).2 fun h => Sum.inl_ne_inr (hinj h)) h1 h2

/-- The product of all primes divides the factor times the residue. -/
theorem modulus_dvd (hinj : Function.Injective p) (hp : ∀ i, (p i).Prime) (R : Fin (N + 1) × Minsky.Instr K N) (m : ℕ)
    (h : Allowed p R m) : modulus p ∣ factor p R * m := by
  have key : ∀ a b : ℕ, a ∣ modulus p → a ∣ m → modulus p ∣ modulus p / a * b * m := by
    rintro a b ha ⟨m', rfl⟩
    refine ⟨b * m', ?_⟩
    calc modulus p / a * b * (a * m') = modulus p / a * a * (b * m') := by ring
      _ = modulus p * (b * m') := by rw [Nat.div_mul_cancel ha]
  obtain ⟨t, I⟩ := R
  obtain ⟨h1, h2⟩ := h
  cases I with
  | add k j => exact key _ _ (dvd_modulus _) h1
  | sub k j =>
    exact key _ _ (pair_dvd_modulus hinj hp t k (dvd_modulus _) (dvd_modulus _)) (pair_dvd_modulus hinj hp t k h1 h2)
  | zero k j => exact key _ _ (dvd_modulus _) h1

/-- An allowed instruction can be executed, and it multiplies the code by its fraction. -/
theorem exists_step (hinj : Function.Injective p) (hp : ∀ i, (p i).Prime) (R : Fin (N + 1) × Minsky.Instr K N)
    (c : Minsky.Cfg K N) (h : Allowed p R (code p c)) :
    ∃ d : Minsky.Cfg K N, R.1 = c.state ∧ R.2.Fires c d ∧ factor p R * code p c = modulus p * code p d := by
  obtain ⟨t, I⟩ := R
  obtain ⟨h1, h2⟩ := h
  have ht : t = c.state := (state_dvd_iff hinj hp c t).1 h1
  subst ht
  have h3 : modulus p / p (.inl c.state) * p (.inl c.state) = modulus p := Nat.div_mul_cancel (dvd_modulus _)
  cases I with
  | add k j =>
    refine ⟨⟨j, Function.update c.glass k (c.glass k + 1)⟩, rfl, ⟨rfl, rfl⟩, ?_⟩
    show modulus p / p (.inl c.state) * (p (.inr k) * p (.inl j)) *
        (p (.inl c.state) * glasses (fun k => p (.inr k)) c.glass) =
      modulus p * (p (.inl j) * glasses (fun k => p (.inr k)) (Function.update c.glass k (c.glass k + 1)))
    rw [glasses_add]
    calc modulus p / p (.inl c.state) * (p (.inr k) * p (.inl j)) *
          (p (.inl c.state) * glasses (fun k => p (.inr k)) c.glass)
        = modulus p / p (.inl c.state) * p (.inl c.state) *
          (p (.inl j) * (p (.inr k) * glasses (fun k => p (.inr k)) c.glass)) := by ring
      _ = modulus p * (p (.inl j) * (p (.inr k) * glasses (fun k => p (.inr k)) c.glass)) := by rw [h3]
  | sub k j =>
    have h4 : 0 < c.glass k := (glass_dvd_iff hinj hp c k).1 h2
    have h5 : modulus p / (p (.inl c.state) * p (.inr k)) * (p (.inl c.state) * p (.inr k)) = modulus p :=
      Nat.div_mul_cancel (pair_dvd_modulus hinj hp _ k (dvd_modulus _) (dvd_modulus _))
    refine ⟨⟨j, Function.update c.glass k (c.glass k - 1)⟩, rfl, ⟨h4, rfl, rfl⟩, ?_⟩
    show modulus p / (p (.inl c.state) * p (.inr k)) * p (.inl j) *
        (p (.inl c.state) * glasses (fun k => p (.inr k)) c.glass) =
      modulus p * (p (.inl j) * glasses (fun k => p (.inr k)) (Function.update c.glass k (c.glass k - 1)))
    rw [glasses_sub (fun k => p (.inr k)) c.glass k h4]
    calc modulus p / (p (.inl c.state) * p (.inr k)) * p (.inl j) *
          (p (.inl c.state) * (p (.inr k) *
            glasses (fun k => p (.inr k)) (Function.update c.glass k (c.glass k - 1))))
        = modulus p / (p (.inl c.state) * p (.inr k)) * (p (.inl c.state) * p (.inr k)) *
          (p (.inl j) * glasses (fun k => p (.inr k)) (Function.update c.glass k (c.glass k - 1))) := by ring
      _ = modulus p * (p (.inl j) *
          glasses (fun k => p (.inr k)) (Function.update c.glass k (c.glass k - 1))) := by rw [h5]
  | zero k j =>
    have h4 : c.glass k = 0 := Nat.eq_zero_of_not_pos fun h5 => h2 ((glass_dvd_iff hinj hp c k).2 h5)
    refine ⟨⟨j, c.glass⟩, rfl, ⟨h4, rfl, rfl⟩, ?_⟩
    show modulus p / p (.inl c.state) * p (.inl j) * (p (.inl c.state) * glasses (fun k => p (.inr k)) c.glass) =
      modulus p * (p (.inl j) * glasses (fun k => p (.inr k)) c.glass)
    calc modulus p / p (.inl c.state) * p (.inl j) * (p (.inl c.state) * glasses (fun k => p (.inr k)) c.glass)
        = modulus p / p (.inl c.state) * p (.inl c.state) *
          (p (.inl j) * glasses (fun k => p (.inr k)) c.glass) := by ring
      _ = modulus p * (p (.inl j) * glasses (fun k => p (.inr k)) c.glass) := by rw [h3]

/-- An instruction that is executed is allowed. -/
theorem allowed_of_fires (hinj : Function.Injective p) (hp : ∀ i, (p i).Prime) (R : Fin (N + 1) × Minsky.Instr K N)
    (c d : Minsky.Cfg K N) (h1 : R.1 = c.state) (h2 : R.2.Fires c d) : Allowed p R (code p c) := by
  obtain ⟨t, I⟩ := R
  refine ⟨(state_dvd_iff hinj hp c t).2 h1, ?_⟩
  cases I with
  | add k j => exact trivial
  | sub k j =>
    obtain ⟨h3, _⟩ := h2
    exact (glass_dvd_iff hinj hp c k).2 h3
  | zero k j =>
    obtain ⟨h3, _⟩ := h2
    exact fun h4 => ((glass_dvd_iff hinj hp c k).1 h4).ne' h3

theorem allowed_val_iff (R : Fin (N + 1) × Minsky.Instr K N) (n : ℕ) :
    Allowed p R (n : ZMod (modulus p)).val ↔ Allowed p R n := by
  obtain ⟨t, I⟩ := R
  cases I with
  | add k j => exact and_congr (dvd_val_iff _ n) Iff.rfl
  | sub k j => exact and_congr (dvd_val_iff _ n) (dvd_val_iff _ n)
  | zero k j => exact and_congr (dvd_val_iff _ n) (not_congr (dvd_val_iff _ n))

/-! ### The machine and the map -/

variable {M : Minsky.Machine K N}

/-- The condition on `u` in the file `Counter.lean`. -/
theorem rate_mul_self (hinj : Function.Injective p) (hp : ∀ i, (p i).Prime) (r : ZMod (modulus p)) :
    ((rate M p r : ℕ) : ZMod (modulus p)) * r = 0 := by
  haveI : NeZero (modulus p) := ⟨(modulus_pos hp).ne'⟩
  have h : modulus p ∣ rate M p r * r.val := by
    rw [rate]
    split_ifs with h1
    · exact modulus_dvd hinj hp _ _ h1.choose_spec.2
    · rw [Nat.zero_mul]
      exact dvd_zero _
    · exact dvd_mul_right _ _
  have h3 := (ZMod.natCast_eq_zero_iff (rate M p r * r.val) (modulus p)).2 h
  rwa [Nat.cast_mul, ZMod.natCast_zmod_val] at h3

/-- If an instruction is allowed, the map does the step of the machine. -/
theorem next_of_allowed (hinj : Function.Injective p) (hp : ∀ i, (p i).Prime) (c : Minsky.Cfg K N)
    (h : ∃ R ∈ M.prog, Allowed p R (code p c)) :
    0 < rate M p (code p c : ZMod (modulus p)) ∧
      ∃ d : Minsky.Cfg K N, M.Step c d ∧ next (rate M p) (code p c) = code p d := by
  have h1 : ∃ R ∈ M.prog, Allowed p R (code p c : ZMod (modulus p)).val := by
    obtain ⟨R, hR, h2⟩ := h
    exact ⟨R, hR, (allowed_val_iff R _).2 h2⟩
  have h2 : rate M p (code p c : ZMod (modulus p)) = factor p h1.choose := dif_pos h1
  obtain ⟨h3, h4⟩ := h1.choose_spec
  obtain ⟨d, h5, h6, h7⟩ := exists_step hinj hp h1.choose c ((allowed_val_iff _ _).1 h4)
  rw [← h2] at h7
  refine ⟨Nat.pos_of_ne_zero fun h8 => ?_, d, ⟨_, h3, h5, h6⟩, ?_⟩
  · rw [h8, Nat.zero_mul] at h7
    exact (Nat.mul_pos (modulus_pos hp) (code_pos hp d)).ne h7
  · rw [next, h7, Nat.mul_div_cancel_left _ (modulus_pos hp)]

theorem not_step_of_not_allowed (hinj : Function.Injective p) (hp : ∀ i, (p i).Prime) (c : Minsky.Cfg K N)
    (h : ¬∃ R ∈ M.prog, Allowed p R (code p c)) (d : Minsky.Cfg K N) : ¬M.Step c d := by
  rintro ⟨R, hR, h1, h2⟩
  exact h ⟨R, hR, allowed_of_fires hinj hp R c d h1 h2⟩

theorem stop_iff (hinj : Function.Injective p) (hp : ∀ i, (p i).Prime) (c : Minsky.Cfg K N) :
    (p (.inl 0) ∣ (code p c : ZMod (modulus p)).val ∧ ∀ k, ¬p (.inr k) ∣ (code p c : ZMod (modulus p)).val) ↔
      c = Minsky.stopCfg K N := by
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : 0 = c.state := (state_dvd_iff hinj hp c 0).1 ((dvd_val_iff _ _).1 h1)
    have h4 : c.glass = fun _ => 0 := funext fun k => Nat.eq_zero_of_not_pos fun h5 =>
      h2 k ((dvd_val_iff _ _).2 ((glass_dvd_iff hinj hp c k).2 h5))
    obtain ⟨s, v⟩ := c
    have h3' : (0 : Fin (N + 1)) = s := h3
    have h4' : v = fun _ => 0 := h4
    show (⟨s, v⟩ : Minsky.Cfg K N) = ⟨0, fun _ => 0⟩
    rw [← h3', h4']
  · rintro rfl
    exact ⟨(dvd_val_iff _ _).2 ((state_dvd_iff hinj hp _ 0).2 rfl), fun k h =>
      Nat.lt_irrefl 0 ((glass_dvd_iff hinj hp (Minsky.stopCfg K N) k).1 ((dvd_val_iff _ _).1 h))⟩

theorem rate_stop (hinj : Function.Injective p) (hp : ∀ i, (p i).Prime) :
    rate M p (code p (Minsky.stopCfg K N) : ZMod (modulus p)) = 0 := by
  have h1 : ¬∃ R ∈ M.prog, Allowed p R (code p (Minsky.stopCfg K N) : ZMod (modulus p)).val := by
    rintro ⟨R, hR, h2⟩
    obtain ⟨d, h3, h4, _⟩ := exists_step hinj hp R _ ((allowed_val_iff R _).1 h2)
    exact M.not_step_stopCfg d ⟨R, hR, h3, h4⟩
  exact (dif_neg h1).trans (if_pos ((stop_iff hinj hp _).2 rfl))

/-- If no instruction is allowed and the machine has not stopped, the map stands still. -/
theorem next_of_stuck (hinj : Function.Injective p) (hp : ∀ i, (p i).Prime) (c : Minsky.Cfg K N)
    (h : ¬∃ R ∈ M.prog, Allowed p R (code p c)) (hc : c ≠ Minsky.stopCfg K N) :
    0 < rate M p (code p c : ZMod (modulus p)) ∧ next (rate M p) (code p c) = code p c := by
  have h1 : ¬∃ R ∈ M.prog, Allowed p R (code p c : ZMod (modulus p)).val := by
    rintro ⟨R, hR, h2⟩
    exact h ⟨R, hR, (allowed_val_iff R _).1 h2⟩
  have h2 : rate M p (code p c : ZMod (modulus p)) = modulus p :=
    (dif_neg h1).trans (if_neg fun h3 => hc ((stop_iff hinj hp c).1 h3))
  refine ⟨(modulus_pos hp).trans_eq h2.symm, ?_⟩
  rw [next, h2, Nat.mul_div_cancel_left _ (modulus_pos hp)]

/-- **The map halts at the code of a configuration if and only if the machine stops.** -/
theorem haltsAt_code_iff (hinj : Function.Injective p) (hp : ∀ i, (p i).Prime) (hM : M.Deterministic)
    (c : Minsky.Cfg K N) : HaltsAt (rate M p) (code p c) ↔ M.Reaches c (Minsky.stopCfg K N) := by
  constructor
  · rintro ⟨k, hk⟩
    induction k generalizing c with
    | zero =>
      have h0 : rate M p (code p c : ZMod (modulus p)) = 0 := hk
      by_cases h : ∃ R ∈ M.prog, Allowed p R (code p c)
      · exact absurd h0 (next_of_allowed hinj hp c h).1.ne'
      · by_cases hc : c = Minsky.stopCfg K N
        · rw [hc]
          exact Relation.ReflTransGen.refl
        · exact absurd h0 (next_of_stuck hinj hp c h hc).1.ne'
    | succ k ih =>
      rw [Function.iterate_succ_apply] at hk
      by_cases h : ∃ R ∈ M.prog, Allowed p R (code p c)
      · obtain ⟨_, d, h1, h2⟩ := next_of_allowed hinj hp c h
        rw [h2] at hk
        exact Relation.ReflTransGen.head h1 (ih d hk)
      · by_cases hc : c = Minsky.stopCfg K N
        · rw [hc]
          exact Relation.ReflTransGen.refl
        · rw [(next_of_stuck hinj hp c h hc).2] at hk
          exact ih c hk
  · intro h0
    have h : Relation.ReflTransGen M.Step c (Minsky.stopCfg K N) := h0
    clear h0
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨0, rate_stop hinj hp⟩
    | @head a b h1 _ ih =>
      have h2 : ∃ R ∈ M.prog, Allowed p R (code p a) := by
        by_contra h3
        exact not_step_of_not_allowed hinj hp a h3 b h1
      obtain ⟨_, d, h3, h4⟩ := next_of_allowed hinj hp a h2
      refine haltsAt_next _ ?_
      rw [h4, ← hM a b d h1 h3]
      exact ih

end Code

end ContractingGroup.Conjugacy
