import GroupApproximation.Growth.Exact.Coins
import GroupApproximation.Growth.Exact.Push
import GroupApproximation.Growth.Variance.Box

/-!
# All fronts, grouped by the height at a site, and Harris' inequality

Fix the site `y = k - N` of the box.  A tidy front is given by its height at `y` and by the set `A`
of its steps up.  The weight of the box is then a function of the height at `y` times the weight of
independent steps, where a step goes up with the probability `stepUp a` on the left of `y` and
`stepUp b` on the right (`hasSum_kink`).

Given the height at `y`, and that `y` is low, the change of `U` at `y` falls with every step that
raises the other heights if `U` is `Arched`, and the change of `V` grows if `V` is `Bowed`.  So by
Harris' inequality (`push_le`)

  `push N a b y U V ≤ push N a b y U (height at y) * meanSwing / 2`,

where `meanSwing` is the mean change of `V` at `y`, for a front that is low at `y` and has
independent steps with the kink at `y`.  Here the changes of `V` do not depend on the height at `y`.
-/

set_option autoImplicit false

open Finset

namespace GroupApproximation.Growth.Exact

open Variance Corner

/-! ### Moving a step up through a set -/

section Climb

variable {Φ : Finset ℕ → ℝ} {l n : ℕ}

/-- If a step up may move to the left, and the last step may go up, then every step may go up. -/
theorem climb_right (h1 : ∀ j A, l ≤ j → j + 1 < n → j ∉ A → j + 1 ∈ A →
      Φ A ≤ Φ (insert j (A.erase (j + 1))))
    (h2 : ∀ j A, l ≤ j → j + 1 = n → j ∉ A → Φ A ≤ Φ (insert j A)) :
    ∀ (i j : ℕ), l ≤ j → j + 1 + i = n → ∀ A, Φ A ≤ Φ (insert j A) := by
  intro i
  induction i with
  | zero =>
    intro j hl hj A
    by_cases h3 : j ∈ A
    · rw [insert_eq_of_mem h3]
    · exact h2 j A hl hj h3
  | succ i ih =>
    intro j hl hj A
    have ih' := ih (j + 1) (by omega) (by omega)
    by_cases h3 : j ∈ A
    · rw [insert_eq_of_mem h3]
    · by_cases h4 : j + 1 ∈ A
      · refine (h1 j A hl (by omega) h3 h4).trans ((ih' _).trans (le_of_eq (congrArg Φ ?_)))
        rw [insert_comm, insert_erase h4]
      · have h5 : j ∉ insert (j + 1) A := fun h6 ↦ by
          rcases mem_insert.1 h6 with h7 | h7
          · omega
          · exact h3 h7
        refine (ih' A).trans ((h1 j _ hl (by omega) h5 (mem_insert_self _ _)).trans
          (le_of_eq (congrArg Φ ?_)))
        rw [erase_insert h4]

/-- If a step up may move to the left, and the first step may go down, then every step may go
down. -/
theorem climb_left (h1 : ∀ j A, j + 1 < l → j ∉ A → j + 1 ∈ A →
      Φ A ≤ Φ (insert j (A.erase (j + 1))))
    (h2 : ∀ A, 0 < l → 0 ∈ A → Φ A ≤ Φ (A.erase 0)) :
    ∀ j : ℕ, j < l → ∀ A, Φ (insert j A) ≤ Φ A := by
  intro j
  induction j with
  | zero =>
    intro hl A
    by_cases h3 : 0 ∈ A
    · rw [insert_eq_of_mem h3]
    · refine (h2 _ hl (mem_insert_self _ _)).trans (le_of_eq (congrArg Φ ?_))
      rw [erase_insert h3]
  | succ j ih =>
    intro hl A
    have ih' := ih (by omega)
    by_cases h3 : j + 1 ∈ A
    · rw [insert_eq_of_mem h3]
    · by_cases h4 : j ∈ A
      · have e1 : insert j (insert (j + 1) (A.erase j)) = insert (j + 1) A := by
          rw [insert_comm, insert_erase h4]
        have h5 : j ∉ insert (j + 1) (A.erase j) := fun h6 ↦ by
          rcases mem_insert.1 h6 with h7 | h7
          · omega
          · exact notMem_erase j A h7
        have h6 : j + 1 ∉ A.erase j := fun h7 ↦ h3 (mem_of_mem_erase h7)
        have h7 := ih' (insert (j + 1) (A.erase j))
        rw [e1] at h7
        refine h7.trans ((h1 j _ hl h5 (mem_insert_self _ _)).trans (le_of_eq (congrArg Φ ?_)))
        rw [erase_insert h6, insert_erase h4]
      · have h5 : j ∉ insert (j + 1) A := fun h6 ↦ by
          rcases mem_insert.1 h6 with h7 | h7
          · omega
          · exact h4 h7
        refine (h1 j _ hl h5 (mem_insert_self _ _)).trans ?_
        rw [erase_insert h3]
        exact ih' A

end Climb

/-! ### A low site and the steps next to it -/

section Dip

variable {p : ℕ → ℝ} {k n : ℕ}

/-- The step before the site `k` goes down, and the step after it goes up.  A step outside of
`0, ..., n - 1` does not count. -/
def Dips (k n : ℕ) (A : Finset ℕ) : Prop :=
  (0 < k → k - 1 ∉ A) ∧ (k < n → k ∈ A)

/-- The two steps next to the site `k` are changed such that `k` is low. -/
def dip (k n : ℕ) (A : Finset ℕ) : Finset ℕ :=
  {i ∈ A | i ≠ k - 1 ∧ i ≠ k} ∪ if k < n then {k} else ∅

theorem mem_dip {A : Finset ℕ} {i : ℕ} :
    i ∈ dip k n A ↔ (i ∈ A ∧ i ≠ k - 1 ∧ i ≠ k) ∨ (i = k ∧ k < n) := by
  unfold dip
  rw [mem_union, mem_filter]
  refine or_congr Iff.rfl ?_
  split_ifs with h
  · rw [mem_singleton]
    exact (and_iff_left h).symm
  · exact ⟨fun h1 ↦ absurd h1 (notMem_empty i), fun h1 ↦ absurd h1.2 h⟩

theorem dips_dip (hkn : k ≤ n) (A : Finset ℕ) : Dips k n (dip k n A) := by
  refine ⟨fun h1 h2 ↦ ?_, fun h1 ↦ mem_dip.2 (Or.inr ⟨rfl, h1⟩)⟩
  rcases mem_dip.1 h2 with h3 | h3
  · exact h3.2.1 rfl
  · omega

theorem dip_of_dips {A : Finset ℕ} (hA : A ⊆ range n) (h : Dips k n A) : dip k n A = A := by
  ext i
  rw [mem_dip]
  constructor
  · rintro (h1 | ⟨rfl, h2⟩)
    · exact h1.1
    · exact h.2 h2
  · intro h1
    have h2 := mem_range.1 (hA h1)
    by_cases h3 : i = k
    · exact Or.inr ⟨h3, h3 ▸ h2⟩
    · refine Or.inl ⟨h1, fun h4 ↦ ?_, h3⟩
      by_cases h5 : 0 < k
      · exact h.1 h5 (h4 ▸ h1)
      · omega

theorem dip_insert_near {j : ℕ} (hj : j = k - 1 ∨ j = k) (A : Finset ℕ) :
    dip k n (insert j A) = dip k n A := by
  ext i
  rw [mem_dip, mem_dip, mem_insert]
  constructor
  · rintro (⟨h1 | h1, h2, h3⟩ | h1)
    · exfalso
      omega
    · exact Or.inl ⟨h1, h2, h3⟩
    · exact Or.inr h1
  · rintro (⟨h1, h2⟩ | h1)
    · exact Or.inl ⟨Or.inr h1, h2⟩
    · exact Or.inr h1

theorem dip_insert_far {j : ℕ} (hj : j ≠ k - 1 ∧ j ≠ k) (A : Finset ℕ) :
    dip k n (insert j A) = insert j (dip k n A) := by
  ext i
  rw [mem_dip, mem_insert, mem_insert, mem_dip]
  constructor
  · rintro (⟨h1 | h1, h2⟩ | h1)
    · exact Or.inl h1
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · exact Or.inr (Or.inr h1)
  · rintro (h1 | ⟨h1, h2⟩ | h1)
    · exact Or.inl ⟨Or.inl h1, by rw [h1]; exact hj⟩
    · exact Or.inl ⟨Or.inr h1, h2⟩
    · exact Or.inr h1

theorem dip_erase_far {j : ℕ} (hj : j ≠ k) (A : Finset ℕ) :
    dip k n (A.erase j) = (dip k n A).erase j := by
  ext i
  rw [mem_dip, mem_erase, mem_erase, mem_dip]
  constructor
  · rintro (⟨⟨h1, h2⟩, h3⟩ | h1)
    · exact ⟨h1, Or.inl ⟨h2, h3⟩⟩
    · exact ⟨fun h2 ↦ hj (h2.symm.trans h1.1), Or.inr h1⟩
  · rintro ⟨h1, ⟨h2, h3⟩ | h2⟩
    · exact Or.inl ⟨⟨h1, h2⟩, h3⟩
    · exact Or.inr h2

theorem mem_dip_far {j : ℕ} (hj : j ≠ k - 1 ∧ j ≠ k) (A : Finset ℕ) : j ∈ dip k n A ↔ j ∈ A := by
  rw [mem_dip]
  exact ⟨fun h1 ↦ h1.elim (fun h2 ↦ h2.1) fun h2 ↦ absurd h2.1 hj.2, fun h1 ↦ Or.inl ⟨h1, hj⟩⟩

open Classical in
/-- Whether `k` is low does not depend on the other steps. -/
theorem coin_dip {F : Finset ℕ → ℝ} (hF : ∀ A ⊆ range n, ¬ Dips k n A → F A = 0) :
    coin p n F = (coin p n fun A ↦ if Dips k n A then 1 else 0) *
      coin p n fun A ↦ F (dip k n A) := by
  have h1 : coin p n F = coin p n fun A ↦ (if Dips k n A then 1 else 0) * F (dip k n A) :=
    coin_congr fun A hA ↦ by
      by_cases h : Dips k n A
      · rw [if_pos h, one_mul, dip_of_dips hA h]
      · rw [if_neg h, zero_mul, hF A hA h]
  refine h1.trans (coin_indep fun j _ ↦ ?_)
  by_cases hj : j = k - 1 ∨ j = k
  · exact Or.inr fun A ↦ by rw [dip_insert_near hj]
  · refine Or.inl fun A ↦ if_congr ?_ rfl rfl
    have h2 : j ≠ k - 1 ∧ j ≠ k := not_or.1 hj
    refine and_congr (forall_congr' fun _ ↦ not_congr ?_) (forall_congr' fun _ ↦ ?_)
    · rw [mem_insert]
      exact or_iff_right h2.1.symm
    · rw [mem_insert]
      exact or_iff_right h2.2.symm

end Dip

/-! ### Fronts with a given height at a site -/

variable {L k : ℕ} {a b : ℝ} {u : ℤ} {A : Finset ℕ}

theorem two_dvd_path (A : Finset ℕ) (x : ℕ) : (2 : ℤ) ∣ path A x - x := by
  induction x with
  | zero => simp
  | succ x ih =>
    rw [path_succ]
    split_ifs <;> omega

/-- The parity of the heights at the site `k - (L + 1)`. -/
def base (L k : ℕ) : ℤ :=
  ((k : ℤ) + L + 1) % 2

/-- The tidy front in the box of size `L + 1` with the steps up `A` and with the height
`base L k + 2 * u` at the site `k - (L + 1)`. -/
noncomputable def rooted (L k : ℕ) (u : ℤ) (A : Finset ℕ) : Front :=
  (cornerFront L fun j ↦ decide ((j : ℕ) ∈ A)).shift
    (u + (base L k - (path A k - path A (L + 1))) / 2)

theorem rooted_apply {x : ℕ} (hx : x ≤ 2 * (L + 1)) (u : ℤ) (A : Finset ℕ) :
    rooted L k u A ((x : ℤ) - ((L + 1 : ℕ) : ℤ)) =
      base L k + 2 * u + (path A x - path A k) := by
  have h2 : ∀ z ≤ 2 * (L + 1),
      path (upSet fun j : Fin (2 * L + 1 + 1) ↦ decide ((j : ℕ) ∈ A)) z = path A z :=
    fun z hz ↦ path_congr fun i hi ↦
      (mem_upSet (fun j : Fin (2 * L + 1 + 1) ↦ decide ((j : ℕ) ∈ A)) ⟨i, by omega⟩).trans
        decide_eq_true_iff
  have h1 : cornerFront L (fun j ↦ decide ((j : ℕ) ∈ A)) ((x : ℤ) - ((L + 1 : ℕ) : ℤ)) =
      path A x - path A (L + 1) := by
    have h3 := view_cornerFront (fun j : Fin (2 * L + 1 + 1) ↦ decide ((j : ℕ) ∈ A)) hx
    rw [h2 x hx, h2 (L + 1) (by omega)] at h3
    exact h3
  have h4 := two_dvd_path A k
  have h5 := two_dvd_path A (L + 1)
  unfold rooted
  rw [Front.shift_apply, h1]
  unfold base
  omega

/-- The same for a site of the box. -/
theorem rooted_site {s : ℤ} (h1 : -((L + 1 : ℕ) : ℤ) ≤ s) (h2 : s ≤ ((L + 1 : ℕ) : ℤ)) (u : ℤ)
    (A : Finset ℕ) : rooted L k u A s =
      base L k + 2 * u + (path A (s + ((L + 1 : ℕ) : ℤ)).toNat - path A k) := by
  have h3 := rooted_apply (k := k) (x := (s + ((L + 1 : ℕ) : ℤ)).toNat) (by omega) u A
  have h4 : (((s + ((L + 1 : ℕ) : ℤ)).toNat : ℕ) : ℤ) - ((L + 1 : ℕ) : ℤ) = s := by omega
  rwa [h4] at h3

theorem tidy_rooted (L k : ℕ) (u : ℤ) (A : Finset ℕ) : Tidy (L + 1) (rooted L k u A) := by
  intro x hx
  unfold rooted
  rw [Front.shift_apply, Front.shift_apply, tidy_cornerFront L _ x hx]
  ring

theorem rooted_shift (L k : ℕ) (u : ℤ) (A : Finset ℕ) :
    rooted L k u A = (rooted L k 0 A).shift u := by
  unfold rooted
  refine Front.ext_iff'.2 fun z ↦ ?_
  rw [Front.shift_apply, Front.shift_apply, Front.shift_apply]
  ring

/-! ### The weight -/

theorem stepUp_mul (a : ℝ) : stepUp a * (2 * Real.cosh a) = Real.exp a := by
  exact div_mul_cancel₀ _ (mul_pos two_pos (Real.cosh_pos a)).ne'

theorem stepUp_mul' (a : ℝ) : (1 - stepUp a) * (2 * Real.cosh a) = Real.exp (-a) := by
  rw [← stepUp_neg, ← Real.cosh_neg]
  exact stepUp_mul (-a)

theorem prod_up (a : ℝ) (A : Finset ℕ) (n : ℕ) :
    (∏ j ∈ range n, if j ∈ A then stepUp a else 1 - stepUp a) * (2 * Real.cosh a) ^ n =
      Real.exp (a * path A n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, pow_succ, mul_mul_mul_comm, ih, path_succ]
    split_ifs
    · rw [stepUp_mul, ← Real.exp_add]
      congr 1
      push_cast
      ring
    · rw [stepUp_mul', ← Real.exp_add]
      congr 1
      push_cast
      ring

theorem prod_kink (a b : ℝ) (A : Finset ℕ) {n : ℕ} (hk : k ≤ n) :
    (∏ j ∈ range n, if j ∈ A then split k (stepUp a) (stepUp b) j else
      1 - split k (stepUp a) (stepUp b) j) *
        ((2 * Real.cosh a) ^ k * (2 * Real.cosh b) ^ (n - k)) =
      Real.exp (a * path A k + b * (path A n - path A k)) := by
  induction n, hk using Nat.le_induction with
  | base =>
    have e : (∏ j ∈ range k, if j ∈ A then split k (stepUp a) (stepUp b) j else
        1 - split k (stepUp a) (stepUp b) j) =
        ∏ j ∈ range k, if j ∈ A then stepUp a else 1 - stepUp a :=
      prod_congr rfl fun j hj ↦ by rw [split_left (mem_range.1 hj)]
    rw [e, Nat.sub_self, pow_zero, mul_one, prod_up, sub_self, mul_zero, add_zero]
  | succ n hn ih =>
    have e : n + 1 - k = n - k + 1 := by omega
    rw [prod_range_succ, split_right hn, e, pow_succ, ← mul_assoc ((2 * Real.cosh a) ^ k),
      mul_mul_mul_comm, ih, path_succ]
    split_ifs
    · rw [stepUp_mul, ← Real.exp_add]
      congr 1
      push_cast
      ring
    · rw [stepUp_mul', ← Real.exp_add]
      congr 1
      push_cast
      ring

/-- The weight of the height `base L k + 2 * u` at the site `k - (L + 1)`. -/
noncomputable def kinkWeight (L k : ℕ) (a b : ℝ) (u : ℤ) : ℝ :=
  Real.exp ((b - a) * (base L k + 2 * u)) *
    ((2 * Real.cosh a) ^ k * (2 * Real.cosh b) ^ (2 * (L + 1) - k) /
      ((2 * Real.cosh a) ^ (L + 1) * (2 * Real.cosh b) ^ (L + 1)))

theorem kinkWeight_nonneg (L k : ℕ) (a b : ℝ) (u : ℤ) : 0 ≤ kinkWeight L k a b u := by
  have h1 := Real.cosh_pos a
  have h2 := Real.cosh_pos b
  unfold kinkWeight
  positivity

theorem weight_rooted (hk : k ≤ 2 * (L + 1)) (a b : ℝ) (u : ℤ) (A : Finset ℕ) :
    boxWeight (L + 1) a b (rooted L k u A) = kinkWeight L k a b u *
      ∏ j ∈ range (2 * (L + 1)), if j ∈ A then split k (stepUp a) (stepUp b) j else
        1 - split k (stepUp a) (stepUp b) j := by
  have h1 : rooted L k u A ((L + 1 : ℕ) : ℤ) =
      base L k + 2 * u + (path A (2 * (L + 1)) - path A k) := by
    have h3 := rooted_apply (L := L) (k := k) (x := 2 * (L + 1)) le_rfl u A
    have h4 : ((2 * (L + 1) : ℕ) : ℤ) - ((L + 1 : ℕ) : ℤ) = ((L + 1 : ℕ) : ℤ) := by omega
    rwa [h4] at h3
  have h2 : rooted L k u A (-((L + 1 : ℕ) : ℤ)) = base L k + 2 * u - path A k := by
    have h3 := rooted_apply (L := L) (k := k) (x := 0) (Nat.zero_le _) u A
    have h4 : ((0 : ℕ) : ℤ) - ((L + 1 : ℕ) : ℤ) = -((L + 1 : ℕ) : ℤ) := by omega
    rw [h4, path_zero] at h3
    omega
  have h5 := prod_kink a b A hk
  have h6 : Real.exp (b * rooted L k u A ((L + 1 : ℕ) : ℤ) -
      a * rooted L k u A (-((L + 1 : ℕ) : ℤ))) =
      Real.exp ((b - a) * (base L k + 2 * u)) *
        Real.exp (a * path A k + b * (path A (2 * (L + 1)) - path A k)) := by
    rw [← Real.exp_add, h1, h2]
    congr 1
    push_cast
    ring
  rw [Front.boxWeight_of_tidy (tidy_rooted L k u A), h6, ← h5, kinkWeight]
  ring

/-! ### All fronts -/

/-- `coin` as a sum over all sequences of steps. -/
theorem coin_eq_bool (p : ℕ → ℝ) (n : ℕ) (f : Finset ℕ → ℝ) :
    ∑ σ : Fin n → Bool, (∏ j ∈ range n, if j ∈ upSet σ then p j else 1 - p j) * f (upSet σ) =
      coin p n f := by
  rw [coin_eq_sum]
  refine sum_nbij' (fun σ ↦ upSet σ) (fun A j ↦ decide ((j : ℕ) ∈ A)) ?_ ?_ ?_ ?_ ?_
  · intro σ _
    refine mem_powerset.2 fun k hk ↦ ?_
    obtain ⟨j, _, rfl⟩ := exists_of_mem_upSet hk
    exact mem_range.2 j.isLt
  · intro A _
    exact mem_univ _
  · intro σ _
    funext j
    change decide ((j : ℕ) ∈ upSet σ) = σ j
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    exact mem_upSet σ j
  · intro A hA
    change upSet (fun j : Fin n ↦ decide ((j : ℕ) ∈ A)) = A
    ext k
    constructor
    · intro hk
      obtain ⟨j, hj, rfl⟩ := exists_of_mem_upSet hk
      exact of_decide_eq_true hj
    · intro hk
      have h1 := mem_range.1 (mem_powerset.1 hA hk)
      exact (mem_upSet (fun j : Fin n ↦ decide ((j : ℕ) ∈ A)) ⟨k, h1⟩).2 (decide_eq_true hk)
  · exact fun σ _ ↦ rfl

theorem rooted_injective (hk : k ≤ 2 * (L + 1)) : Function.Injective
    fun q : ℤ × (Fin (2 * L + 1 + 1) → Bool) ↦ rooted L k q.1 (upSet q.2) := by
  rintro ⟨u, σ⟩ ⟨v, τ⟩ h
  have h : rooted L k u (upSet σ) = rooted L k v (upSet τ) := h
  have h1 : ∀ x ≤ 2 * (L + 1), base L k + 2 * u + (path (upSet σ) x - path (upSet σ) k) =
      base L k + 2 * v + (path (upSet τ) x - path (upSet τ) k) := fun x hx ↦ by
    rw [← rooted_apply hx u (upSet σ), ← rooted_apply hx v (upSet τ), h]
  have h2 := h1 k hk
  have h3 := h1 0 (Nat.zero_le _)
  rw [path_zero, path_zero] at h3
  have e : u = v := by omega
  refine Prod.ext e (funext fun j ↦ ?_)
  have hj := j.isLt
  have h4 := h1 j (by omega)
  have h5 := h1 (j + 1) (by omega)
  rw [path_succ, path_succ] at h5
  change σ j = τ j
  rw [Bool.eq_iff_iff, ← mem_upSet σ j, ← mem_upSet τ j]
  by_cases k1 : (j : ℕ) ∈ upSet σ
  · by_cases k2 : (j : ℕ) ∈ upSet τ
    · exact iff_of_true k1 k2
    · rw [if_pos k1, if_neg k2] at h5
      omega
  · by_cases k2 : (j : ℕ) ∈ upSet τ
    · rw [if_neg k1, if_pos k2] at h5
      omega
    · exact iff_of_false k1 k2

theorem exists_rooted (L k : ℕ) {h : Front} (ht : Tidy (L + 1) h) :
    ∃ (u : ℤ) (σ : Fin (2 * L + 1 + 1) → Bool), rooted L k u (upSet σ) = h := by
  obtain ⟨r, hr⟩ := h.2.1.two_dvd
  have hr : h 0 = 2 * r := hr
  have h1 : Tidy (L + 1) (h.shift (-r)) := fun x hx ↦ by
    rw [Front.shift_apply, Front.shift_apply, ht x hx]
    ring
  have h2 : (h.shift (-r)) 0 = 0 := by
    rw [Front.shift_apply, hr]
    ring
  obtain ⟨σ, hσ⟩ := exists_cornerFront L h1 h2
  obtain ⟨w, hw⟩ : ∃ w : ℤ, w = (base L k - (path (upSet σ) k - path (upSet σ) (L + 1))) / 2 :=
    ⟨_, rfl⟩
  refine ⟨r - w, σ, ?_⟩
  have e : (fun j : Fin (2 * L + 1 + 1) ↦ decide ((j : ℕ) ∈ upSet σ)) = σ := funext fun j ↦ by
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    exact mem_upSet σ j
  unfold rooted
  rw [e, hσ, ← hw]
  refine Front.ext_iff'.2 fun z ↦ ?_
  rw [Front.shift_apply, Front.shift_apply]
  ring

/-- All other fronts have the weight zero. -/
theorem weight_eq_zero (L k : ℕ) (a b : ℝ) (f : Front → ℝ) :
    ∀ h ∉ Set.range fun q : ℤ × (Fin (2 * L + 1 + 1) → Bool) ↦ rooted L k q.1 (upSet q.2),
      boxWeight (L + 1) a b h * f h = 0 := fun h hh ↦ by
  have h1 : ¬ Tidy (L + 1) h := fun ht ↦ by
    obtain ⟨u, σ, e⟩ := exists_rooted L k ht
    exact hh ⟨(u, σ), e⟩
  rw [Front.boxWeight_of_not_tidy h1, zero_mul]

/-- The sum over all fronts with a given height at the site `k - (L + 1)`. -/
theorem sum_rooted (hk : k ≤ 2 * (L + 1)) (a b : ℝ) (f : Front → ℝ) (u : ℤ) :
    ∑ σ : Fin (2 * L + 1 + 1) → Bool, boxWeight (L + 1) a b (rooted L k u (upSet σ)) *
      f (rooted L k u (upSet σ)) = kinkWeight L k a b u *
        coin (split k (stepUp a) (stepUp b)) (2 * (L + 1)) fun A ↦ f (rooted L k u A) := by
  have e1 : 2 * (L + 1) = 2 * L + 1 + 1 := by omega
  rw [e1, ← coin_eq_bool, mul_sum]
  refine sum_congr rfl fun σ _ ↦ ?_
  rw [weight_rooted hk, e1]
  ring

/-- **The sum over all fronts, grouped by the height at the site `k - (L + 1)`.** -/
theorem hasSum_kink (hk : k ≤ 2 * (L + 1)) {f : Front → ℝ}
    (hs : Summable fun h ↦ boxWeight (L + 1) a b h * f h) :
    HasSum (fun u : ℤ ↦ kinkWeight L k a b u *
      coin (split k (stepUp a) (stepUp b)) (2 * (L + 1)) fun A ↦ f (rooted L k u A))
      (∑' h, boxWeight (L + 1) a b h * f h) := by
  have h1 := ((rooted_injective hk).hasSum_iff (weight_eq_zero L k a b f)).2 hs.hasSum
  refine HasSum.prod_fiberwise h1 fun u ↦ ?_
  have h2 : HasSum (fun σ : Fin (2 * L + 1 + 1) → Bool ↦
      boxWeight (L + 1) a b (rooted L k u (upSet σ)) * f (rooted L k u (upSet σ)))
      (kinkWeight L k a b u *
        coin (split k (stepUp a) (stepUp b)) (2 * (L + 1)) fun A ↦ f (rooted L k u A)) := by
    rw [← sum_rooted hk a b f u]
    exact hasSum_fintype _
  exact h2

/-- It is enough that the sum over the heights converges. -/
theorem summable_kink (hk : k ≤ 2 * (L + 1)) {f : Front → ℝ} (f0 : ∀ h, 0 ≤ f h)
    (hs : Summable fun u : ℤ ↦ kinkWeight L k a b u *
      coin (split k (stepUp a) (stepUp b)) (2 * (L + 1)) fun A ↦ f (rooted L k u A)) :
    Summable fun h ↦ boxWeight (L + 1) a b h * f h := by
  refine ((rooted_injective hk).summable_iff (weight_eq_zero L k a b f)).1 ?_
  refine (summable_prod_of_nonneg fun q ↦ mul_nonneg (weight_nonneg (L + 1) a b _) (f0 _)).2
    ⟨fun u ↦ (hasSum_fintype _).summable, hs.congr fun u ↦ ?_⟩
  rw [tsum_fintype]
  exact (sum_rooted hk a b f u).symm

/-! ### Low sites and raised sites -/

/-- The site of the box with the number `k`. -/
def siteOf (L k : ℕ) : ℤ :=
  (k : ℤ) - ((L + 1 : ℕ) : ℤ)

theorem siteOf_mem (hk : k ≤ 2 * (L + 1)) : siteOf L k ∈ boxSites (L + 1) := by
  refine mem_Icc.2 ?_
  unfold siteOf
  omega

theorem path_pred (hk : 0 < k) (A : Finset ℕ) :
    path A k = path A (k - 1) + if k - 1 ∈ A then 1 else -1 := by
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  exact path_succ A i

/-- The site with the number `j` is low if the steps next to it are. -/
theorem low_rooted {j : ℕ} (hj : j ≤ 2 * (L + 1)) :
    Low (L + 1) (rooted L k u A) (siteOf L j) ↔ Dips j (2 * (L + 1)) A := by
  have h0 := rooted_apply (k := k) hj u A
  have h1 : 0 < j → (rooted L k u A (siteOf L j - 1) = rooted L k u A (siteOf L j) + 1 ↔
      j - 1 ∉ A) := fun h2 ↦ by
    have e : siteOf L j - 1 = ((j - 1 : ℕ) : ℤ) - ((L + 1 : ℕ) : ℤ) := by
      unfold siteOf
      omega
    have h3 := rooted_apply (k := k) (x := j - 1) (by omega) u A
    have h4 := path_pred h2 A
    rw [e, h3, siteOf, h0]
    by_cases h5 : j - 1 ∈ A
    · rw [if_pos h5] at h4
      exact iff_of_false (by omega) (not_not.2 h5)
    · rw [if_neg h5] at h4
      exact iff_of_true (by omega) h5
  have h2 : j < 2 * (L + 1) → (rooted L k u A (siteOf L j + 1) =
      rooted L k u A (siteOf L j) + 1 ↔ j ∈ A) := fun h2 ↦ by
    have e : siteOf L j + 1 = ((j + 1 : ℕ) : ℤ) - ((L + 1 : ℕ) : ℤ) := by
      unfold siteOf
      omega
    have h3 := rooted_apply (k := k) (x := j + 1) (by omega) u A
    have h4 := path_succ A j
    rw [e, h3, siteOf, h0]
    by_cases h5 : j ∈ A
    · rw [if_pos h5] at h4
      exact iff_of_true (by omega) h5
    · rw [if_neg h5] at h4
      exact iff_of_false (by omega) h5
  have h3 := mem_Icc.1 (siteOf_mem hj)
  have h4 : -((L + 1 : ℕ) : ℤ) < siteOf L j ↔ 0 < j := by
    unfold siteOf
    omega
  have h5 : siteOf L j < ((L + 1 : ℕ) : ℤ) ↔ j < 2 * (L + 1) := by
    unfold siteOf
    omega
  constructor
  · intro h
    exact ⟨fun h6 ↦ (h1 h6).1 (h.2.2.1 (h4.2 h6)), fun h6 ↦ (h2 h6).1 (h.2.2.2 (h5.2 h6))⟩
  · intro h
    exact ⟨h3.1, h3.2, fun h6 ↦ (h1 (h4.1 h6)).2 (h.1 (h4.1 h6)),
      fun h6 ↦ (h2 (h5.1 h6)).2 (h.2 (h5.1 h6))⟩

/-- If the path of `B` is that of `A`, raised by two at `j`, then the same holds for the fronts. -/
theorem raised_rooted {j : ℕ} {B : Finset ℕ} {e : ℤ}
    (h : ∀ x ≤ 2 * (L + 1), path B x = path A x + e + if x = j then 2 else 0)
    (hk : path B k = path A k + e) (u : ℤ) :
    Raised (L + 1) (siteOf L j) (rooted L k u A) (rooted L k u B) := by
  intro s h1 h2
  rw [rooted_site h1 h2, rooted_site h1 h2, h (s + ((L + 1 : ℕ) : ℤ)).toNat (by omega), hk]
  have h3 : (s + ((L + 1 : ℕ) : ℤ)).toNat = j ↔ s = siteOf L j := by
    unfold siteOf
    omega
  rw [if_congr h3 rfl rfl]
  ring

/-- Moving a step up to the left raises one site. -/
theorem path_swap {j : ℕ} (h1 : j ∉ A) (h2 : j + 1 ∈ A) (x : ℕ) :
    path (insert j (A.erase (j + 1))) x = path A x + 0 + if x = j + 1 then 2 else 0 := by
  rw [path_insert fun h3 ↦ h1 (mem_of_mem_erase h3), path_erase h2]
  split_ifs <;> omega

/-! ### The change at one site after a rise at another one -/

section Swing

variable {N : ℕ} {y z : ℤ} {h g : Front} {U V : Front → ℝ}

theorem low_of_raised (hyz : y + 1 < z ∨ z + 1 < y) (ly : Low N h y) (hg : Raised N z h g) :
    Low N g y := by
  obtain ⟨h1, h2, h3, h4⟩ := ly
  have e0 := hg y h1 h2
  rw [if_neg (by omega), add_zero] at e0
  refine ⟨h1, h2, fun h5 ↦ ?_, fun h5 ↦ ?_⟩
  · have e1 := hg (y - 1) (by omega) (by omega)
    rw [if_neg (by omega), add_zero] at e1
    rw [e0, e1, h3 h5]
  · have e1 := hg (y + 1) (by omega) (by omega)
    rw [if_neg (by omega), add_zero] at e1
    rw [e0, e1, h4 h5]

theorem Bowed.swing_le (hN : 0 < N) (hV : Bowed N V) (hyz : y + 1 < z ∨ z + 1 < y)
    (ly : Low N h y) (lz : Low N h z) (hg : Raised N z h g) : swing N y V h ≤ swing N y V g := by
  have ly' := low_of_raised hyz ly hg
  have r1 := raise_raised hN ly
  have r2 := raise_raised hN ly'
  have key : V (raise N y h) + V g ≤ V h + V (raise N y g) := by
    rcases hyz with hyz | hyz
    · refine hV hyz ly lz r1 hg fun s h1 h2 ↦ ?_
      rw [r2 s h1 h2, hg s h1 h2, r1 s h1 h2]
      ring
    · have k1 := hV hyz lz ly hg r1 r2
      linarith
  unfold swing
  linarith

theorem Arched.neg (hU : Arched N U) : Bowed N fun h ↦ -U h := by
  intro h f g k y z h1 h2 h3 h4 h5 h6
  have h7 := hU h1 h2 h3 h4 h5 h6
  change -U f + -U g ≤ -U h + -U k
  linarith

theorem swing_neg (N : ℕ) (y : ℤ) (U : Front → ℝ) (h : Front) :
    swing N y (fun h ↦ -U h) h = -swing N y U h := by
  change -U (raise N y h) - -U h = -(U (raise N y h) - U h)
  ring

theorem Arched.le_swing (hN : 0 < N) (hU : Arched N U) (hyz : y + 1 < z ∨ z + 1 < y)
    (ly : Low N h y) (lz : Low N h z) (hg : Raised N z h g) : swing N y U g ≤ swing N y U h := by
  have h1 := hU.neg.swing_le hN hyz ly lz hg
  rw [swing_neg, swing_neg] at h1
  linarith

end Swing

/-! ### Harris' inequality at a site -/

section Harris

variable {U V : Front → ℝ}

/-- The change at the site `k`, which is made low, grows with every rise elsewhere. -/
theorem Bowed.steps (hV : Bowed (L + 1) V) (hk : k ≤ 2 * (L + 1)) (u : ℤ) {j : ℕ}
    (hj : j < 2 * (L + 1)) :
    (k < j → ∀ A, swing (L + 1) (siteOf L k) V (rooted L k u (dip k (2 * (L + 1)) A)) ≤
      swing (L + 1) (siteOf L k) V (rooted L k u (dip k (2 * (L + 1)) (insert j A)))) ∧
    (j + 1 < k → ∀ A,
      swing (L + 1) (siteOf L k) V (rooted L k u (dip k (2 * (L + 1)) (insert j A))) ≤
        swing (L + 1) (siteOf L k) V (rooted L k u (dip k (2 * (L + 1)) A))) := by
  obtain ⟨n, hn⟩ : ∃ n, n = 2 * (L + 1) := ⟨_, rfl⟩
  rw [← hn] at hk hj ⊢
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Finset ℕ → ℝ, ∀ A,
      Φ A = swing (L + 1) (siteOf L k) V (rooted L k u (dip k n A)) := ⟨_, fun _ ↦ rfl⟩
  have low : ∀ A, Low (L + 1) (rooted L k u (dip k n A)) (siteOf L k) := fun A ↦
    (low_rooted (by omega)).2 (by rw [← hn]; exact dips_dip hk A)
  -- one site rises
  have one : ∀ (i : ℕ) (A B : Finset ℕ) (e : ℤ), k + 1 < i ∨ i + 1 < k → i ≤ n →
      Dips i n (dip k n A) →
      (∀ x ≤ n, path (dip k n B) x = path (dip k n A) x + e + if x = i then 2 else 0) →
      Φ A ≤ Φ B := fun i A B e h1 h2 h3 h4 ↦ by
    rw [hΦ, hΦ]
    refine hV.swing_le (z := siteOf L i) (Nat.succ_pos L) ?_ (low A)
      ((low_rooted (by omega)).2 (by rw [← hn]; exact h3)) (raised_rooted (e := e)
        (fun x hx ↦ h4 x (by omega)) ?_ u)
    · unfold siteOf
      omega
    · rw [h4 k hk, if_neg (by omega), add_zero]
  -- a step up moves to the left
  have move : ∀ (i : ℕ) (A : Finset ℕ), k < i ∨ i + 2 < k → i + 1 < n → i ∉ A → i + 1 ∈ A →
      Φ A ≤ Φ (insert i (A.erase (i + 1))) := fun i A h1 h2 h3 h4 ↦ by
    have n1 : i ≠ k - 1 ∧ i ≠ k := by omega
    have n2 : i + 1 ≠ k - 1 ∧ i + 1 ≠ k := by omega
    have k1 : i ∉ dip k n A := fun h5 ↦ h3 ((mem_dip_far n1 A).1 h5)
    have k2 : i + 1 ∈ dip k n A := (mem_dip_far n2 A).2 h4
    refine one (i + 1) A _ 0 (by omega) (by omega) ⟨fun _ ↦ ?_, fun _ ↦ k2⟩ fun x _ ↦ ?_
    · rw [Nat.add_sub_cancel]
      exact k1
    · rw [dip_insert_far n1, dip_erase_far n2.2]
      exact path_swap k1 k2 x
  constructor
  · intro h1 A
    rw [← hΦ, ← hΦ]
    refine climb_right (l := k + 1) (n := n) (fun i B h2 h3 h4 h5 ↦
      move i B (Or.inl (by omega)) h3 h4 h5) (fun i B h2 h3 h4 ↦ ?_) (n - (j + 1)) j h1
      (by omega) A
    have n1 : i ≠ k - 1 ∧ i ≠ k := by omega
    have k1 : i ∉ dip k n B := fun h5 ↦ h4 ((mem_dip_far n1 B).1 h5)
    refine one n B _ 0 (by omega) le_rfl ⟨fun _ ↦ ?_, fun h5 ↦ absurd h5 (lt_irrefl n)⟩
      fun x hx ↦ ?_
    · rw [show n - 1 = i by omega]
      exact k1
    · rw [dip_insert_far n1, path_insert k1, add_zero]
      exact congrArg (path (dip k n B) x + ·) (if_congr (by omega) rfl rfl)
  · intro h1 A
    rw [← hΦ, ← hΦ]
    refine climb_left (l := k - 1) (fun i B h2 h4 h5 ↦
      move i B (Or.inr (by omega)) (by omega) h4 h5) (fun B h2 h4 ↦ ?_) j (by omega) A
    have n1 : 0 ≠ k - 1 ∧ 0 ≠ k := by omega
    have k1 : 0 ∈ dip k n B := (mem_dip_far n1 B).2 h4
    refine one 0 B _ (-2) (by omega) (Nat.zero_le n) ⟨fun h5 ↦ absurd h5 (lt_irrefl 0), fun _ ↦ k1⟩
      fun x hx ↦ ?_
    rw [dip_erase_far n1.2, path_erase k1]
    split_ifs <;> omega

/-- The change at the site `k`, which is made low, shrinks with every rise elsewhere. -/
theorem Arched.steps (hU : Arched (L + 1) U) (hk : k ≤ 2 * (L + 1)) (u : ℤ) {j : ℕ}
    (hj : j < 2 * (L + 1)) :
    (k < j → ∀ A, swing (L + 1) (siteOf L k) U (rooted L k u (dip k (2 * (L + 1)) (insert j A))) ≤
      swing (L + 1) (siteOf L k) U (rooted L k u (dip k (2 * (L + 1)) A))) ∧
    (j + 1 < k → ∀ A, swing (L + 1) (siteOf L k) U (rooted L k u (dip k (2 * (L + 1)) A)) ≤
      swing (L + 1) (siteOf L k) U (rooted L k u (dip k (2 * (L + 1)) (insert j A)))) := by
  obtain ⟨h1, h2⟩ := hU.neg.steps hk u hj
  refine ⟨fun h3 A ↦ ?_, fun h3 A ↦ ?_⟩
  · have h4 := h1 h3 A
    rw [swing_neg, swing_neg] at h4
    linarith
  · have h4 := h2 h3 A
    rw [swing_neg, swing_neg] at h4
    linarith

/-- The mean change of `V` at the site with the number `k`, if this site is low and the other steps
are independent, with the kink at this site. -/
noncomputable def meanSwing (L k : ℕ) (a b : ℝ) (V : Front → ℝ) : ℝ :=
  coin (split k (stepUp a) (stepUp b)) (2 * (L + 1)) fun A ↦
    swing (L + 1) (siteOf L k) V (rooted L k 0 (dip k (2 * (L + 1)) A))

theorem stepUp_mem (a : ℝ) : 0 ≤ stepUp a ∧ stepUp a ≤ 1 := by
  have h1 := stepUp_neg a
  have h2 := stepUp_nonneg (-a)
  exact ⟨stepUp_nonneg a, by linarith⟩

/-- A change is zero if the site is not low. -/
theorem swing_rooted_zero (hk : k ≤ 2 * (L + 1)) (V : Front → ℝ) (u : ℤ) {A : Finset ℕ}
    (h : ¬ Dips k (2 * (L + 1)) A) : swing (L + 1) (siteOf L k) V (rooted L k u A) = 0 := by
  unfold swing
  rw [raise_not_low (Nat.succ_pos L) (siteOf_mem hk) (tidy_rooted L k u A)
    fun h1 ↦ h ((low_rooted hk).1 h1), sub_self]

/-- **Harris' inequality, given the height at the site.** -/
theorem coin_swing_le (hU : Arched (L + 1) U) (hV : Bowed (L + 1) V) (hk : k ≤ 2 * (L + 1))
    (hs : ∀ (v : ℤ) (h : Front),
      swing (L + 1) (siteOf L k) V (h.shift v) = swing (L + 1) (siteOf L k) V h) (u : ℤ) :
    coin (split k (stepUp a) (stepUp b)) (2 * (L + 1)) (fun A ↦
        swing (L + 1) (siteOf L k) U (rooted L k u A) *
          swing (L + 1) (siteOf L k) V (rooted L k u A)) ≤
      coin (split k (stepUp a) (stepUp b)) (2 * (L + 1)) (fun A ↦
        swing (L + 1) (siteOf L k) U (rooted L k u A)) * meanSwing L k a b V := by
  classical
  have hp : ∀ j < 2 * (L + 1), 0 ≤ split k (stepUp a) (stepUp b) j ∧
      split k (stepUp a) (stepUp b) j ≤ 1 := fun j _ ↦ split_mem (stepUp_mem a) (stepUp_mem b) j
  have e1 := coin_dip (p := split k (stepUp a) (stepUp b)) (k := k) (n := 2 * (L + 1))
    (F := fun A ↦ swing (L + 1) (siteOf L k) U (rooted L k u A) *
      swing (L + 1) (siteOf L k) V (rooted L k u A)) fun A _ h ↦ by
        rw [swing_rooted_zero hk U u h, zero_mul]
  have e2 := coin_dip (p := split k (stepUp a) (stepUp b)) (k := k) (n := 2 * (L + 1))
    (F := fun A ↦ swing (L + 1) (siteOf L k) U (rooted L k u A)) fun A _ h ↦
      swing_rooted_zero hk U u h
  have e3 : meanSwing L k a b V = coin (split k (stepUp a) (stepUp b)) (2 * (L + 1)) fun A ↦
      swing (L + 1) (siteOf L k) V (rooted L k u (dip k (2 * (L + 1)) A)) := by
    unfold meanSwing
    refine congrArg (coin _ _) (funext fun A ↦ ?_)
    rw [rooted_shift L k u, hs]
  have h1 := coin_harris (p := split k (stepUp a) (stepUp b)) (n := 2 * (L + 1))
    (f := fun A ↦ swing (L + 1) (siteOf L k) U (rooted L k u (dip k (2 * (L + 1)) A)))
    (g := fun A ↦ swing (L + 1) (siteOf L k) V (rooted L k u (dip k (2 * (L + 1)) A))) hp
    fun j hj ↦ by
      by_cases h2 : j = k - 1 ∨ j = k
      · exact Or.inl fun A ↦ by
          rw [dip_insert_near h2]
          exact ⟨le_rfl, le_rfl⟩
      · rcases lt_or_ge k j with h3 | h3
        · exact Or.inl fun A ↦ ⟨(hU.steps hk u hj).1 h3 A, (hV.steps hk u hj).1 h3 A⟩
        · have h4 : j + 1 < k := by omega
          exact Or.inr fun A ↦ ⟨(hU.steps hk u hj).2 h4 A, (hV.steps hk u hj).2 h4 A⟩
  have h2 : 0 ≤ coin (split k (stepUp a) (stepUp b)) (2 * (L + 1)) fun A ↦
      if Dips k (2 * (L + 1)) A then (1 : ℝ) else 0 := coin_nonneg hp fun A _ ↦ by
    split_ifs
    · exact zero_le_one
    · exact le_rfl
  rw [e1, e2, e3, mul_assoc]
  exact mul_le_mul_of_nonneg_left h1 h2

/-- **The push at a site is at most the push on the height there, times half the mean change.** -/
theorem push_le (hU : Arched (L + 1) U) (hV : Bowed (L + 1) V) (hk : k ≤ 2 * (L + 1))
    (hs : ∀ (v : ℤ) (h : Front),
      swing (L + 1) (siteOf L k) V (h.shift v) = swing (L + 1) (siteOf L k) V h) {M : ℝ}
    (hM : ∀ h, Tidy (L + 1) h → |swing (L + 1) (siteOf L k) V h| ≤ M)
    (sU : Summable fun h ↦ boxWeight (L + 1) a b h * |U h|) :
    push (L + 1) a b (siteOf L k) U V ≤
      push (L + 1) a b (siteOf L k) U (fun g ↦ (g (siteOf L k) : ℝ)) *
        (meanSwing L k a b V / 2) := by
  have hN : 0 < L + 1 := Nat.succ_pos L
  have hy := siteOf_mem hk
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = raiseRate (L + 1) a b (siteOf L k) := ⟨_, rfl⟩
  have hκ0 : 0 ≤ κ := by
    rw [hκ]
    exact raiseRate_nonneg _ _ _ _
  have s1 := (stir_parts hN hy (summable_stir_height hN hy sU)).1
  -- the height changes by two at a low site
  have e1 : ∀ h, boxWeight (L + 1) a b h * (κ * (swing (L + 1) (siteOf L k) U h *
      swing (L + 1) (siteOf L k) (fun g ↦ (g (siteOf L k) : ℝ)) h)) =
      boxWeight (L + 1) a b h * (2 * κ * swing (L + 1) (siteOf L k) U h) := fun h ↦ by
    by_cases ht : Tidy (L + 1) h
    · by_cases hl : Low (L + 1) h (siteOf L k)
      · rw [swing_height hN hl]
        ring
      · have h1 : swing (L + 1) (siteOf L k) U h = 0 := by
          unfold swing
          rw [raise_not_low hN hy ht hl, sub_self]
        rw [h1]
        ring
    · rw [Front.boxWeight_of_not_tidy ht, zero_mul, zero_mul]
  rw [← hκ] at s1
  have s2 := s1.congr e1
  have s3 : Summable fun h ↦ boxWeight (L + 1) a b h * (κ * (swing (L + 1) (siteOf L k) U h *
      swing (L + 1) (siteOf L k) V h)) := by
    refine Summable.of_norm_bounded (s2.abs.mul_left (M / 2)) fun h ↦ ?_
    by_cases ht : Tidy (L + 1) h
    swap
    · exact le_of_eq (by
        rw [Front.boxWeight_of_not_tidy ht, zero_mul, zero_mul, norm_zero, abs_zero, mul_zero])
    have h1 := mul_le_mul_of_nonneg_left (hM h ht) (mul_nonneg (mul_nonneg
      (weight_nonneg (L + 1) a b h) hκ0) (abs_nonneg (swing (L + 1) (siteOf L k) U h)))
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (weight_nonneg (L + 1) a b h), abs_of_nonneg hκ0, abs_two]
    linarith
  have t2 := hasSum_kink hk s2
  have t3 := hasSum_kink hk s3
  have p2 : push (L + 1) a b (siteOf L k) U (fun g ↦ (g (siteOf L k) : ℝ)) =
      ∑' h, boxWeight (L + 1) a b h * (2 * κ * swing (L + 1) (siteOf L k) U h) := by
    unfold push
    rw [← hκ]
    exact tsum_congr e1
  have p3 : push (L + 1) a b (siteOf L k) U V = ∑' h, boxWeight (L + 1) a b h *
      (κ * (swing (L + 1) (siteOf L k) U h * swing (L + 1) (siteOf L k) V h)) := by
    unfold push
    rw [← hκ]
  rw [p2, p3]
  refine hasSum_le (fun u ↦ ?_) t3 (t2.mul_right (meanSwing L k a b V / 2))
  have h1 := mul_le_mul_of_nonneg_left (coin_swing_le (a := a) (b := b) hU hV hk hs u)
    (mul_nonneg (kinkWeight_nonneg L k a b u) hκ0)
  rw [coin_mul_left, coin_mul_left]
  linarith

end Harris

end GroupApproximation.Growth.Exact
