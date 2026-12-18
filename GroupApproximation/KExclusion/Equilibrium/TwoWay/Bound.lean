import GroupApproximation.KExclusion.Both.Main
import GroupApproximation.KExclusion.Equilibrium.Bound
import GroupApproximation.KExclusion.Equilibrium.TwoWay.Clocks
import GroupApproximation.KExclusion.Equilibrium.TwoWay.Line

/-!
# Long stretches have the right number of particles, with jumps in both directions

Particles jump to the right with the rate `p` and to the left with the rate `q`, and there are at
most `K` at a place.  From an even start of the density `ρ`, the number of particles in `k`
neighbouring places stays within `C * √k` of `ρ * k` in the mean, at all times and with one constant
`C` for all `p`, `q` and `ρ` (`exists_spread_le`).

For finitely many clocks this is `Both.numbersStayClose`.  Here it is carried over to the row on the
line: the mean in a large box is the mean of the process with finitely many clocks
(`mean_spread_rowBox`), and the rows in large boxes converge to the row on the line.
-/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace GroupApproximation.KExclusion.Equilibrium.TwoWay

open Growth (Rings)

variable {K : ℕ} {p q : ℝ}

/-! ### No place gets too full -/

/-- A ring keeps every bound that is nowhere below `K`. -/
theorem hop_le_of_le {B x : ℤ → ℕ} (hB : ∀ j, K ≤ B j) (h : ∀ j, x j ≤ B j) (c : ℤ × Bool)
    (j : ℤ) : hop K c x j ≤ B j := by
  obtain ⟨i, _ | _⟩ := c
  · have e : hop K (i, false) x = Both.leap K (i + 1) i x := if_neg Bool.false_ne_true
    rw [e]
    exact Both.leap_le hB h (i + 1) i j
  · have e : hop K (i, true) x = Both.leap K i (i + 1) x := if_pos rfl
    rw [e]
    exact Both.leap_le hB h i (i + 1) j

theorem run_rowRings_le_of_le {B : ℤ → ℕ} (hB : ∀ j, K ≤ B j) (A : Finset (ℤ × Bool))
    (l : List A) : ∀ {x : ℤ → ℕ}, (∀ j, x j ≤ B j) →
      ∀ j, (rowRings K p q A).run x l j ≤ B j := by
  induction l with
  | nil => exact fun h ↦ h
  | cons c l ih => exact fun h ↦ ih (hop_le_of_le hB h c)

/-- The spread has a mean for every start, also for one with more than `K` particles somewhere. -/
theorem tame_spread (K : ℕ) (p q : ℝ) (A : Finset (ℤ × Bool)) (ρ : ℝ) (z : ℤ) (k : ℕ) :
    (rowRings K p q A).Tame fun y ↦ |spread ρ z k y| := by
  intro x
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = ∑ i ∈ Finset.range k, ((max (x (z + i)) K : ℕ) : ℝ) := ⟨_, rfl⟩
  have hW₀ : 0 ≤ W := by
    rw [hW]
    exact Finset.sum_nonneg fun i _ ↦ Nat.cast_nonneg _
  refine ⟨W + |ρ * k|, 1, add_nonneg hW₀ (abs_nonneg _), zero_le_one, fun l ↦ ?_⟩
  obtain ⟨y, hy⟩ : ∃ y : ℤ → ℕ, y = (rowRings K p q A).run x l := ⟨_, rfl⟩
  have h₁ : ∀ j, y j ≤ max (x j) K := by
    rw [hy]
    exact run_rowRings_le_of_le (B := fun j ↦ max (x j) K) (fun j ↦ le_max_right _ _) A l
      fun j ↦ le_max_left _ _
  have h₂ : ∑ i ∈ Finset.range k, (y (z + i) : ℝ) ≤ W := by
    rw [hW]
    exact Finset.sum_le_sum fun i _ ↦ Nat.cast_le.2 (h₁ (z + i))
  have h₃ : 0 ≤ ∑ i ∈ Finset.range k, (y (z + i) : ℝ) :=
    Finset.sum_nonneg fun i _ ↦ Nat.cast_nonneg _
  have h₄ : |spread ρ z k y| ≤ W + |ρ * k| := by
    have h₅ := abs_le.1 (le_refl |ρ * k|)
    rw [spread]
    exact abs_le.2 ⟨by linarith [h₅.2], by linarith [h₅.1]⟩
  have h₅ : |(|spread ρ z k y|)| ≤ (W + |ρ * k|) * 1 ^ l.length := by
    rw [one_pow, mul_one, abs_abs]
    exact h₄
  rw [hy] at h₅
  exact h₅

/-! ### From finitely many clocks to the line -/

/-- The mean spread in a box is that of the process with finitely many clocks. -/
theorem mean_spread_rowBox (hp : 0 ≤ p) (hq : 0 ≤ q) (n : ℕ) (t : ℝ≥0) (x : ℤ → ℕ) (ρ : ℝ)
    (z : ℤ) (k : ℕ) :
    ∫ ω, |spread ρ z k (rowBox K p q n t (x, ω))| ∂law p q =
      (rowRings K p q (box n)).semi t (fun y ↦ |spread ρ z k y|) x := by
  have h : ∫ ω, |spread ρ z k (rowBox K p q n t (x, ω))| ∂law p q =
      ∫ ω, |spread ρ z k ((rowRings K p q (box n)).run x
        (heard (box n) ⌈(t : ℝ)⌉₊ ((t : ℝ), true) ω))| ∂law p q := by
    refine integral_congr_ae ((ae_good p q).mono fun ω hω ↦ ?_)
    exact congrArg (fun y ↦ |spread ρ z k y|) (rowBox_of_good hω n t x)
  have e := (isRecord_heard (box n) ⌈(t : ℝ)⌉₊).mean (R := rowRings K p q (box n))
    (f := fun y ↦ |spread ρ z k y|) (rate_nonneg hp hq) t.coe_nonneg (Nat.le_ceil _)
    (fun _ ↦ rfl) (tame_spread K p q (box n) ρ z k) x
  rw [h]
  exact e

/-- **Long stretches have the right number of particles at all times**, with one constant for all
rates and all densities. -/
theorem exists_spread_le (K : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {p q ρ : ℝ}, 0 ≤ p → 0 ≤ q → 0 ≤ ρ →
    ρ ≤ K → ∀ x : ℤ → ℕ, (∀ j, x j ≤ K) →
      (∀ (a : ℤ) (k : ℕ), |∑ j ∈ Finset.range k, (x (a + j) : ℝ) - ρ * k| ≤ 1) →
        ∀ (t : ℝ≥0) (z : ℤ) {k : ℕ}, 1 ≤ k →
          ∫ ω, |spread ρ z k (rowAfter K p q t (x, ω))| ∂law p q ≤ C * √(k : ℝ) := by
  obtain ⟨C, hC, H⟩ := Both.numbersStayClose K 1
  refine ⟨C, hC, fun {p q ρ} hp hq hρ hρK x hx hev t z {k} hk ↦
    le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
  obtain ⟨m₀, hm⟩ := H p q ρ hp hq hρ hρK t z k hk ε hε
  have hms : Measurable fun y ↦ |spread ρ z k y| :=
    continuous_abs.measurable.comp (measurable_spread ρ z k)
  -- the bound in large boxes
  have h1 : ∀ᶠ n : ℕ in atTop,
      ∫ ω, |spread ρ z k (rowBox K p q n t (x, ω))| ∂law p q ≤ C * √(k : ℝ) + ε := by
    filter_upwards [eventually_ge_atTop m₀.toNat] with n hn
    have hn' : m₀ ≤ n := Int.toNat_le.1 hn
    have a1 := hm n hn' x ⟨hx, hev⟩ t ⟨t.coe_nonneg, le_rfl⟩
    simp only [pow_one] at a1
    rw [mean_spread_rowBox hp hq n t x ρ z k, semi_rowRings]
    exact a1
  -- the limit
  have h2 : Tendsto (fun n : ℕ ↦ ∫ ω, |spread ρ z k (rowBox K p q n t (x, ω))| ∂law p q) atTop
      (𝓝 (∫ ω, |spread ρ z k (rowAfter K p q t (x, ω))| ∂law p q)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ ((K : ℝ) + ρ) * k) (fun n ↦ ?_)
      (integrable_const _) (fun n ↦ ae_of_all _ fun ω ↦ ?_) (ae_of_all _ fun ω ↦ ?_)
    · exact (hms.comp
        ((measurable_rowBox K p q n t).comp measurable_prodMk_left)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_abs]
      exact abs_spread_le hρ (rowBox_le hx n t ω) _ _
    · have h3 : Tendsto (fun n : ℕ ↦ rowBox K p q n t (x, ω)) atTop
          (𝓝 (rowAfter K p q t (x, ω))) := tendsto_rowBox tendsto_const_nhds K p q t ω
      exact ((continuous_abs.comp (continuous_spread ρ z k)).tendsto _).comp h3
  exact le_of_tendsto h2 h1

end GroupApproximation.KExclusion.Equilibrium.TwoWay
