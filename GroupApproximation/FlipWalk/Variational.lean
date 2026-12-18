import GroupApproximation.FlipWalk.CladoStatement
import GroupApproximation.FlipWalk.Gap

/-!
# The spectral gap as a best constant, and how the statements are related

`Gap` proves `(1 - λ₂) * ∑ (f - mean)² ≤ energy P f`. Here is the other direction: every constant
`c` with `c * ∑ f² ≤ energy P f` for all `f` with the sum 0 is at most `1 - λ₂`
(`le_gap_of_poincare`). So `1 - λ₂` is the largest such constant (`isGreatest_gap`), and the
relaxation time `1 / (1 - λ₂)` is the one of the variational description.

For both chains the statement with `n ^ (3/2 + ε)` gives the one with `n ^ (3/2) * log n`.
-/

set_option autoImplicit false

namespace GroupApproximation.FlipWalk

open Finset Filter

section Gap

variable {α : Type*} [Fintype α]

/-- If there are two states, then there is an eigenvector orthogonal to the constants. -/
theorem spec_nonempty {P : Matrix α α ℝ} (h : IsWalk P) {x y : α} (hxy : x ≠ y) :
    (spec P).Nonempty := by
  classical
  obtain ⟨l, b, hb0, hb, hs⟩ := exists_eigenbasis h
  by_cases hl : ∃ i, l i ≠ 1
  · obtain ⟨i, hi⟩ := hl
    exact ⟨l i, b i, hb0 i, sum_eq_zero_of_eigen h (hb i) hi, hb i⟩
  · have hl1 : ∀ i, l i = 1 := fun i => not_not.1 fun hi => hl ⟨i, hi⟩
    have hfix : ∀ f : α → ℝ, P.mulVec f = f := by
      intro f
      have h1 : ∀ g : α → ℝ, ∑ z, g z * P.mulVec f z = ∑ z, g z * f z := by
        intro g
        rw [← hs g (P.mulVec f), ← hs g f]
        refine sum_congr rfl fun i _ => ?_
        rw [sum_mul_mulVec h, hb, hl1, one_smul]
      have h2 : ∑ z, (P.mulVec f z - f z) * P.mulVec f z = ∑ z, (P.mulVec f z - f z) * f z :=
        h1 fun z => P.mulVec f z - f z
      have h3 : ∑ z, (P.mulVec f z - f z) * (P.mulVec f z - f z) = 0 := by
        rw [sum_congr rfl fun z _ => mul_sub (P.mulVec f z - f z) (P.mulVec f z) (f z),
          sum_sub_distrib, h2, sub_self]
      funext z
      have h4 := (sum_eq_zero_iff_of_nonneg fun z _ =>
        mul_self_nonneg (P.mulVec f z - f z)).1 h3 z (mem_univ z)
      exact sub_eq_zero.1 (mul_self_eq_zero.1 h4)
    refine ⟨1, fun z => (if z = x then 1 else 0) - if z = y then 1 else 0, fun h0 => ?_, ?_, ?_⟩
    · have h5 := congrFun h0 x
      simp [hxy] at h5
    · rw [sum_sub_distrib]
      simp
    · rw [hfix, one_smul]

/-- **The converse of the variational bound.** A Poincaré inequality with the constant `c` shows that
the gap is at least `c`. -/
theorem le_gap_of_poincare [Nontrivial α] {P : Matrix α α ℝ} (h : IsWalk P) {c : ℝ}
    (hc : ∀ f : α → ℝ, ∑ x, f x = 0 → c * ∑ x, f x ^ 2 ≤ energy P f) :
    c ≤ 1 - secondEigenvalue P := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne α
  have hmem : secondEigenvalue P ∈ spec P := by
    classical
    exact (spec_nonempty h hxy).csSup_mem (spec_finite h)
  obtain ⟨f, hf0, hsum, hf⟩ := hmem
  obtain ⟨z, hz⟩ : ∃ z, f z ≠ 0 := by
    by_contra hcon
    exact hf0 (funext fun z => not_not.1 fun hz => hcon ⟨z, hz⟩)
  have hpos : 0 < ∑ x, f x ^ 2 :=
    sum_pos' (fun x _ => sq_nonneg (f x)) ⟨z, mem_univ z, by positivity⟩
  have h1 : ∑ x, f x * P.mulVec f x = secondEigenvalue P * ∑ x, f x ^ 2 := by
    rw [hf, mul_sum]
    exact sum_congr rfl fun x _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
  have h2 := hc f hsum
  rw [energy_eq h, h1] at h2
  exact le_of_mul_le_mul_right (by linarith) hpos

/-- `1 - λ₂` is the largest constant in the Poincaré inequality. -/
theorem isGreatest_gap [Nontrivial α] {P : Matrix α α ℝ} (h : IsWalk P)
    (conn : ∀ f : α → ℝ, P.mulVec f = f → ∀ x y, f x = f y) :
    IsGreatest {c : ℝ | ∀ f : α → ℝ, ∑ x, f x = 0 → c * ∑ x, f x ^ 2 ≤ energy P f}
      (1 - secondEigenvalue P) := by
  refine ⟨fun f hf => ?_, fun c hc => le_gap_of_poincare h hc⟩
  have h1 := gap_mul_variance_le h conn f 0 (by simpa only [sub_zero] using hf)
  simpa only [sub_zero] using h1

/-- A Poincaré inequality with the constant `c > 0` bounds the relaxation time by `1 / c`. -/
theorem relaxationTime_le_of_poincare [Nontrivial α] {P : Matrix α α ℝ} (h : IsWalk P) {c : ℝ}
    (hc0 : 0 < c) (hc : ∀ f : α → ℝ, ∑ x, f x = 0 → c * ∑ x, f x ^ 2 ≤ energy P f) :
    relaxationTime P ≤ 1 / c := by
  rw [relaxationTime]
  exact one_div_le_one_div_of_le hc0 (le_gap_of_poincare h hc)

end Gap

/-- A lower bound of the order `n ^ (3/2 + ε)` is stronger than one of the order
`n ^ (3/2) * log n`. -/
theorem log_of_power {τ : ℕ → ℝ} (h : ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧ ∀ᶠ n : ℕ in atTop,
      c * (n : ℝ) ^ (3 / 2 + ε : ℝ) ≤ τ n) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ (3 / 2 : ℝ) * Real.log n ≤ τ n := by
  obtain ⟨c, ε, hc, hε, h⟩ := h
  refine ⟨c * ε, mul_pos hc hε, ?_⟩
  filter_upwards [h, eventually_ge_atTop 1] with n hn hn1
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn1
  have h1 : ε * Real.log n ≤ (n : ℝ) ^ ε := by
    have h2 : Real.log n ≤ (n : ℝ) ^ ε / ε := Real.log_le_rpow_div hn0.le hε
    rw [le_div_iff₀ hε] at h2
    linarith
  calc c * ε * (n : ℝ) ^ (3 / 2 : ℝ) * Real.log n
      = c * (n : ℝ) ^ (3 / 2 : ℝ) * (ε * Real.log n) := by ring
    _ ≤ c * (n : ℝ) ^ (3 / 2 : ℝ) * (n : ℝ) ^ ε := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = c * (n : ℝ) ^ (3 / 2 + ε : ℝ) := by rw [Real.rpow_add hn0, mul_assoc]
    _ ≤ τ n := hn

theorem slowerThanThreeHalves_of_power (h : SlowerByAPower) : SlowerThanThreeHalves :=
  log_of_power h

theorem rotationSlowerThanThreeHalves_of_power (h : RotationSlowerByAPower) :
    RotationSlowerThanThreeHalves :=
  log_of_power h

end GroupApproximation.FlipWalk
