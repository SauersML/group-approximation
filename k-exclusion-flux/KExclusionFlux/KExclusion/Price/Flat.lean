/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Price.Contact
public import KExclusionFlux.KExclusion.Price.Heights
public import KExclusionFlux.KExclusion.Price.Near

/-!
# Ways to a flat end

`flat K p ω m n x` is the least price of a way that starts at the place `x` at the time `m` and goes
on for `n` units of time, to any place.

* `exists_flat`, `exists_best`: the least price is attained, at the end and at every time between.
* `flat_congr`, `price_congr_early`: the flat end depends only on the clocks after its start, prices
  only on the clocks before their end.  So the two are independent.
* `flat_shift`: all places and all units of time are alike.
* `best_of_exchange`: best ways from two starts keep their order, if two ways that keep the order
  never cost more than two that change it.  This holds for almost all clocks (`Price/Monge`).
* `HeightsArePrices.shortWays`: if the increments of `flat` have at most the size of a random walk,
  in all moments (`FlatMoments`, proved in `Price/FlatEnd`), then a best way doesn't go farther than
  a constant times `R` in `R` units of time, up to a probability smaller than every power of `R`.

*Proof of the last point.*  A way to the place `y` pays at least a constant times `|y - x|` for its
steps.  To wait at `x` for `R` units of time costs less than `2 * R`, up to a small probability.  So
a far place `y` is good only if the flat end is much cheaper from `y` than from `x`, by a constant
times `|y - x|`.

That heights of growth rules are least prices of ways is due to T. Seppäläinen (Ann. Probab. 27
(1999), 361-415).
-/

@[expose] public section

set_option autoImplicit false

open Filter MeasureTheory
open scoped ENNReal

namespace KExclusionFlux.KExclusion.Price

/-! ### Early and late clocks -/

section General

variable {a b : ℝ} {ω ω' : Blocks} {m n : ℕ}

theorem mem_all (k : ℕ) : ∃ i : ℤ, (i, k) ∈ (Set.univ : Set (ℤ × ℕ)) :=
  ⟨0, Set.mem_univ _⟩

/-- A price depends only on the clocks in its units of time. -/
theorem cost_congr_between (a b : ℝ) (x : ℤ)
    (h : ∀ (i : ℤ) (k : ℕ), m ≤ k → k < m + n → ω (i, k) = ω' (i, k)) :
    ∀ y, cost a b Set.univ ω m n x y = cost a b Set.univ ω' m n x y := by
  induction n with
  | zero => exact fun y ↦ by rw [cost_zero, cost_zero]
  | succ n ih =>
    intro y
    rw [cost_succ, cost_succ]
    refine iInf_congr fun z ↦ congrArg₂ (· + ·) (ih (fun i k h1 h2 ↦ h i k h1 (by omega)) z) ?_
    exact unitCost_congr (fun i _ ↦ h i (m + n) (by omega) (by omega)) z y

/-- A price depends only on the clocks before its end. -/
theorem price_congr_early (a b : ℝ) (x y : ℤ) (h : ∀ e : ℤ × ℕ, e.2 < m + n → ω e = ω' e) :
    price a b Set.univ ω m n x y = price a b Set.univ ω' m n x y :=
  congrArg ENNReal.toReal (cost_congr_between a b x (fun i k _ h2 ↦ h (i, k) h2) y)

/-- A price depends only on the clocks after its start. -/
theorem price_congr_late (a b : ℝ) (x y : ℤ) (h : ∀ e : ℤ × ℕ, m ≤ e.2 → ω e = ω' e) :
    price a b Set.univ ω m n x y = price a b Set.univ ω' m n x y :=
  congrArg ENNReal.toReal (cost_congr_between a b x (fun i k h1 _ ↦ h (i, k) h1) y)

theorem price_shift_univ (a b : ℝ) (ω : Blocks) (u : ℤ) (k m n : ℕ) (x y : ℤ) :
    price a b Set.univ (shift u k ω) m n x y =
      price a b Set.univ ω (m + k) n (x + u) (y + u) :=
  price_shift a b Set.univ ω u k m n x y

/-- A function that grows like the price of the steps has a least value. -/
theorem exists_least (ha : 0 < a) (hb : 0 < b) (x : ℤ) {g : ℤ → ℝ}
    (h : ∀ y, toll a b x y ≤ g y) : ∃ y, ∀ y', g y ≤ g y' := by
  have hab : 0 < min a b := lt_min ha hb
  obtain ⟨N, hN⟩ := exists_nat_gt (g x / min a b)
  have hfin : {y | g y ≤ g x}.Finite := by
    refine (Set.finite_Icc (x - N) (x + N)).subset fun y hy ↦ ?_
    have h1 : g y ≤ g x := hy
    have h2 := (min_mul_le_toll a b x y).trans ((h y).trans h1)
    rw [div_lt_iff₀ hab] at hN
    have h3 : min a b * |(y : ℝ) - x| ≤ min a b * N := by linarith
    have h4 : |(y : ℝ) - x| ≤ N := le_of_mul_le_mul_left h3 hab
    have h5 : |y - x| ≤ (N : ℤ) := by exact_mod_cast h4
    have h6 := abs_le.1 h5
    exact ⟨by omega, by omega⟩
  obtain ⟨y, hy, hmin⟩ := Set.exists_min_image _ g hfin ⟨x, le_refl (g x)⟩
  refine ⟨y, fun y' ↦ ?_⟩
  rcases le_total (g y') (g x) with h1 | h1
  · exact hmin y' h1
  · exact le_trans hy h1

end General

/-! ### The flat end -/

section Flat

variable {K p : ℝ} {ω ω' : Blocks} {m n n' : ℕ}

theorem flat_le_price (K p : ℝ) (ω : Blocks) (m n : ℕ) (x y : ℤ) :
    flat K p ω m n x ≤ price (K - p) p Set.univ ω m n x y :=
  ciInf_le ⟨0, by rintro _ ⟨z, rfl⟩; exact price_nonneg _ _ _ _ _ _ _ _⟩ y

theorem flat_nonneg (K p : ℝ) (ω : Blocks) (m n : ℕ) (x : ℤ) : 0 ≤ flat K p ω m n x :=
  le_ciInf fun _ ↦ price_nonneg _ _ _ _ _ _ _ _

/-- Some end is the cheapest one. -/
theorem exists_flat (hp : 0 < p) (hpK : p < K) (ω : Blocks) (m n : ℕ) (x : ℤ) :
    ∃ y, price (K - p) p Set.univ ω m n x y = flat K p ω m n x := by
  obtain ⟨y, hy⟩ := exists_least (sub_pos.2 hpK) hp x
    (toll_le_price (sub_pos.2 hpK).le hp.le mem_all ω m n x)
  exact ⟨y, le_antisymm (le_ciInf hy) (flat_le_price K p ω m n x y)⟩

theorem flat_le_toll_add (hp : 0 < p) (hpK : p < K) (ω : Blocks) (m n : ℕ) (x y : ℤ) :
    flat K p ω m n x ≤ toll (K - p) p x y + flat K p ω m n y := by
  obtain ⟨z, hz⟩ := exists_flat hp hpK ω m n y
  rw [← hz]
  exact (flat_le_price K p ω m n x z).trans
    (price_le_toll_add (sub_pos.2 hpK).le hp.le mem_all ω m n x y z)

/-- A way over the place `y` is a way. -/
theorem flat_le_add (hp : 0 < p) (hpK : p < K) (ω : Blocks) (m n n' : ℕ) (x y : ℤ) :
    flat K p ω m (n + n') x ≤
      price (K - p) p Set.univ ω m n x y + flat K p ω (m + n) n' y := by
  obtain ⟨z, hz⟩ := exists_flat hp hpK ω (m + n) n' y
  rw [← hz]
  exact (flat_le_price K p ω m (n + n') x z).trans
    (price_add_le (sub_pos.2 hpK).le hp.le mem_all ω m n n' x y z)

/-- **At every time between, a best way is somewhere.** -/
theorem exists_best (hp : 0 < p) (hpK : p < K) (ω : Blocks) (m n n' : ℕ) (x : ℤ) :
    ∃ y, price (K - p) p Set.univ ω m n x y + flat K p ω (m + n) n' y =
      flat K p ω m (n + n') x := by
  have ha := sub_pos.2 hpK
  obtain ⟨y, hy⟩ := exists_least (g := fun y ↦
    price (K - p) p Set.univ ω m n x y + flat K p ω (m + n) n' y) ha hp x fun y ↦
      (toll_le_price ha.le hp.le mem_all ω m n x y).trans
        (le_add_of_nonneg_right (flat_nonneg K p ω (m + n) n' y))
  refine ⟨y, le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    (flat_le_add hp hpK ω m n n' x y)⟩
  obtain ⟨z, hz⟩ := exists_flat hp hpK ω m (n + n') x
  obtain ⟨u, hu⟩ := exists_split ha.le hp.le mem_all ω m n n' x z hε
  have h1 := hy u
  have h2 := flat_le_price K p ω (m + n) n' u z
  have h3 : price (K - p) p Set.univ ω m n x y + flat K p ω (m + n) n' y ≤
    price (K - p) p Set.univ ω m n x u + flat K p ω (m + n) n' u := h1
  linarith

theorem measurable_flat (K p : ℝ) (m n : ℕ) (x : ℤ) : Measurable fun ω ↦ flat K p ω m n x :=
  Measurable.iInf fun y ↦ measurable_price (K - p) p Set.univ m n x y

/-- The flat end depends only on the clocks after its start. -/
theorem flat_congr (K p : ℝ) (n : ℕ) (x : ℤ) (h : ∀ e : ℤ × ℕ, m ≤ e.2 → ω e = ω' e) :
    flat K p ω m n x = flat K p ω' m n x :=
  iInf_congr fun y ↦ price_congr_late (K - p) p x y h

theorem flat_shift (K p : ℝ) (ω : Blocks) (u : ℤ) (k m n : ℕ) (x : ℤ) :
    flat K p (shift u k ω) m n x = flat K p ω (m + k) n (x + u) :=
  (Equiv.addRight u).iInf_congr fun y ↦ (price_shift_univ (K - p) p ω u k m n x y).symm

/-- **Best ways keep their order,** if two ways that keep the order never cost more than two that
change it (`h`).  Let `x ≤ x'` and `y ≤ y'`.  If a best way from `x` is at `y'` and a best way from
`x'` is at `y`, then a best way from `x` is at `y` and a best way from `x'` is at `y'`. -/
theorem best_of_exchange (hp : 0 < p) (hpK : p < K) (h : ∀ (m n : ℕ) (x x' y y' : ℤ),
      x ≤ x' → y ≤ y' → price (K - p) p Set.univ ω m n x y + price (K - p) p Set.univ ω m n x' y' ≤
        price (K - p) p Set.univ ω m n x y' + price (K - p) p Set.univ ω m n x' y)
    {x x' y y' : ℤ} (hx : x ≤ x') (hy : y ≤ y')
    (h1 : price (K - p) p Set.univ ω m n x y' + flat K p ω (m + n) n' y' =
      flat K p ω m (n + n') x)
    (h2 : price (K - p) p Set.univ ω m n x' y + flat K p ω (m + n) n' y =
      flat K p ω m (n + n') x') :
    price (K - p) p Set.univ ω m n x y + flat K p ω (m + n) n' y = flat K p ω m (n + n') x ∧
      price (K - p) p Set.univ ω m n x' y' + flat K p ω (m + n) n' y' =
        flat K p ω m (n + n') x' := by
  have h3 := h m n x x' y y' hx hy
  have h4 := flat_le_add hp hpK ω m n n' x y
  have h5 := flat_le_add hp hpK ω m n n' x' y'
  constructor <;> linarith

end Flat

/-! ### Far places -/

theorem summable_shifted_sq (x : ℤ) : Summable fun y : ℤ ↦ 1 / ((y - x : ℤ) : ℝ) ^ 2 := by
  have h := (Equiv.subRight x).summable_iff (f := fun j : ℤ ↦ 1 / (j : ℝ) ^ 2)
  exact h.2 (Real.summable_one_div_int_pow.2 one_lt_two)

theorem tsum_shifted_sq (x : ℤ) :
    ∑' y : ℤ, 1 / ((y - x : ℤ) : ℝ) ^ 2 = ∑' j : ℤ, 1 / (j : ℝ) ^ 2 :=
  (Equiv.subRight x).tsum_eq fun j : ℤ ↦ 1 / (j : ℝ) ^ 2

theorem div_pow_add_two_le {D r t : ℝ} (hD : 0 ≤ D) (hr : 0 < r) (hrt : r ≤ t) (A : ℕ) :
    D / t ^ (A + 2) ≤ D / r ^ A * (1 / t ^ 2) := by
  have ht : 0 < t := hr.trans_le hrt
  have h1 : r ^ A * t ^ 2 ≤ t ^ (A + 2) := by
    rw [pow_add t A 2]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le hrt A) (pow_pos ht 2).le
  have h2 : D / r ^ A * (1 / t ^ 2) = D / (r ^ A * t ^ 2) := by
    rw [div_mul_div_comm, mul_one]
  rw [h2]
  exact div_le_div_of_nonneg_left hD (mul_pos (pow_pos hr A) (pow_pos ht 2)) h1

/-- Probabilities that fall like a power of the distance add up to a power of the least distance. -/
theorem measure_iUnion_far_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {F : ℤ → Set Ω}
    {x : ℤ} {D r : ℝ} {A : ℕ} (hD : 0 ≤ D) (hr : 0 < r) (h : ∀ y, ∀ ω ∈ F y, r ≤ |(y : ℝ) - x|)
    (h' : ∀ y : ℤ, r ≤ |(y : ℝ) - x| →
      μ (F y) ≤ ENNReal.ofReal (D / |(y : ℝ) - x| ^ (A + 2))) :
    μ (⋃ y, F y) ≤ ENNReal.ofReal (D * (∑' j : ℤ, 1 / (j : ℝ) ^ 2) / r ^ A) := by
  have hrA : 0 ≤ D / r ^ A := div_nonneg hD (pow_nonneg hr.le A)
  obtain ⟨g, hg⟩ : ∃ g : ℤ → ℝ, ∀ y, g y = 1 / ((y - x : ℤ) : ℝ) ^ 2 := ⟨_, fun _ ↦ rfl⟩
  have e : g = fun y : ℤ ↦ 1 / ((y - x : ℤ) : ℝ) ^ 2 := funext hg
  have g0 : ∀ y, 0 ≤ g y := fun y ↦ by
    rw [hg]
    exact one_div_nonneg.2 (sq_nonneg _)
  have hs : Summable g := by
    rw [e]
    exact summable_shifted_sq x
  have ht : ∑' y, g y = ∑' j : ℤ, 1 / (j : ℝ) ^ 2 := by
    rw [e]
    exact tsum_shifted_sq x
  have h1 : ∀ y : ℤ, μ (F y) ≤ ENNReal.ofReal (D / r ^ A * g y) := by
    intro y
    by_cases hy : r ≤ |(y : ℝ) - x|
    · refine (h' y hy).trans (ENNReal.ofReal_le_ofReal ?_)
      have h2 : g y = 1 / |(y : ℝ) - x| ^ 2 := by rw [hg, Int.cast_sub, sq_abs]
      rw [h2]
      exact div_pow_add_two_le hD hr hy A
    · have h2 : F y = ∅ := Set.eq_empty_of_forall_notMem fun ω hω ↦ hy (h y ω hω)
      rw [h2, measure_empty]
      exact bot_le
  obtain ⟨S, hS⟩ : ∃ S, S = ∑' j : ℤ, 1 / (j : ℝ) ^ 2 := ⟨_, rfl⟩
  rw [← hS] at ht ⊢
  have h5 : D * S / r ^ A = ∑' y : ℤ, D / r ^ A * g y := by
    rw [tsum_mul_left, ht]
    ring
  rw [h5, ENNReal.ofReal_tsum_of_nonneg (fun y ↦ mul_nonneg hrA (g0 y)) (hs.mul_left _)]
  exact (measure_iUnion_le F).trans (ENNReal.tsum_le_tsum h1)

/-- Markov's bound for a power. -/
theorem measure_abs_ge_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}
    (hX : Measurable X) {q : ℕ} {M s : ℝ} (hs : 0 < s)
    (h : ∫⁻ ω, ENNReal.ofReal (|X ω| ^ q) ∂μ ≤ ENNReal.ofReal M) :
    μ {ω | s ≤ |X ω|} ≤ ENNReal.ofReal (M / s ^ q) := by
  have h1 : AEMeasurable (fun ω ↦ ENNReal.ofReal (|X ω| ^ q)) μ :=
    (ENNReal.measurable_ofReal.comp ((measurable_norm.comp hX).pow_const q)).aemeasurable
  have h2 : 0 < s ^ q := pow_pos hs q
  rw [ENNReal.ofReal_div_of_pos h2]
  refine (measure_mono fun ω hω ↦ ?_).trans ((meas_ge_le_lintegral_div h1
    (ENNReal.ofReal_pos.2 h2).ne' ENNReal.ofReal_ne_top).trans (ENNReal.div_le_div_right h _))
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hs.le hω q)

/-! ### Short ways -/

/-- **The increments of the flat end have at most the size of a random walk,** in all moments,
uniformly in the time. -/
def FlatMoments (K p : ℝ) : Prop :=
  ∀ q : ℕ, ∃ C : ℝ, ∀ (m n : ℕ) (x y : ℤ),
    ∫⁻ ω, ENNReal.ofReal (|flat K p ω m n x - flat K p ω m n y| ^ q) ∂blockLaw ≤
      ENNReal.ofReal (C * Real.sqrt |(x : ℝ) - y| ^ q)

variable {K p : ℝ}

/-- Large increments of the flat end are unlikely, at all distances at least `r` together. -/
theorem FlatMoments.far_le (hM : FlatMoments K p) {η : ℝ} (hη : 0 < η) (A : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m n : ℕ) (x : ℤ) (r : ℝ), 0 < r →
      blockLaw {ω | ∃ y : ℤ, r ≤ |(y : ℝ) - x| ∧
        η * |(y : ℝ) - x| ≤ |flat K p ω m n x - flat K p ω m n y|} ≤
          ENNReal.ofReal (C / r ^ A) := by
  obtain ⟨C, hC⟩ := hM (2 * (A + 2))
  obtain ⟨S, hS⟩ : ∃ S, S = ∑' j : ℤ, 1 / (j : ℝ) ^ 2 := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by
    rw [hS]
    exact tsum_nonneg fun j ↦ one_div_nonneg.2 (sq_nonneg _)
  obtain ⟨D, hD⟩ : ∃ D, D = |C| / η ^ (2 * (A + 2)) := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by
    rw [hD]
    exact div_nonneg (abs_nonneg C) (pow_pos hη _).le
  refine ⟨D * S, mul_nonneg hD0 hS0, fun m n x r hr ↦ ?_⟩
  have h1 : {ω | ∃ y : ℤ, r ≤ |(y : ℝ) - x| ∧
      η * |(y : ℝ) - x| ≤ |flat K p ω m n x - flat K p ω m n y|} =
        ⋃ y : ℤ, {ω | r ≤ |(y : ℝ) - x| ∧
          η * |(y : ℝ) - x| ≤ |flat K p ω m n x - flat K p ω m n y|} := Set.setOf_exists _
  rw [h1, hS]
  refine measure_iUnion_far_le hD0 hr (fun y ω hω ↦ hω.1) fun y hy ↦ ?_
  have ht : 0 < |(y : ℝ) - x| := hr.trans_le hy
  have h2 : ∫⁻ ω, ENNReal.ofReal (|flat K p ω m n x - flat K p ω m n y| ^ (2 * (A + 2)))
      ∂blockLaw ≤ ENNReal.ofReal (|C| * |(y : ℝ) - x| ^ (A + 2)) := by
    refine (hC m n x y).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [pow_mul, Real.sq_sqrt (abs_nonneg _), abs_sub_comm]
    exact mul_le_mul_of_nonneg_right (le_abs_self C) (pow_pos ht _).le
  have h3 := measure_abs_ge_le ((measurable_flat K p m n x).sub (measurable_flat K p m n y))
    (mul_pos hη ht) h2
  have h7 : {ω | r ≤ |(y : ℝ) - x| ∧
      η * |(y : ℝ) - x| ≤ |flat K p ω m n x - flat K p ω m n y|} ⊆
        {ω | η * |(y : ℝ) - x| ≤ |flat K p ω m n x - flat K p ω m n y|} := fun ω hω ↦ hω.2
  refine (measure_mono h7).trans (h3.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_)))
  have h4 : |(y : ℝ) - x| ^ (A + 2) ≠ 0 := (pow_pos ht _).ne'
  have h5 : η ^ (2 * (A + 2)) ≠ 0 := (pow_pos hη _).ne'
  have h6 : (η * |(y : ℝ) - x|) ^ (2 * (A + 2)) =
      η ^ (2 * (A + 2)) * (|(y : ℝ) - x| ^ (A + 2) * |(y : ℝ) - x| ^ (A + 2)) := by
    rw [mul_pow, two_mul (A + 2), pow_add |(y : ℝ) - x|]
  rw [hD, h6, div_div, ← mul_assoc]
  exact mul_div_mul_right _ _ h4

/-- To wait for `R` units of time costs less than `2 * R`, up to a probability smaller than every
power of `R`. -/
theorem HeightsArePrices.wait_le (H : HeightsArePrices K p) (hp : 0 < p) (hpK : p < K) (A : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : ℕ) (x : ℤ), 1 ≤ R →
      blockLaw.real {ω | 2 * (R : ℝ) ≤ price (K - p) p Set.univ ω 0 R x x} ≤ C / (R : ℝ) ^ A := by
  refine ⟨2 * ((A.factorial : ℝ) * 4 ^ A), by positivity, fun R x hR ↦ ?_⟩
  have hR0 : (0 : ℝ) < R := Nat.cast_pos.2 hR
  have h1 := H.price_tail hp.le hpK.le hR x x hR0.le le_rfl
  have h2 := integral_price_le (sub_pos.2 hpK).le hp.le 0 R x x
  rw [toll_self, zero_add] at h2
  refine (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _)).trans (h1.trans ?_)
  · have h3 : 2 * (R : ℝ) ≤ price (K - p) p Set.univ ω 0 R x x := hω
    have h4 : (R : ℝ) ≤ price (K - p) p Set.univ ω 0 R x x -
        ∫ ω', price (K - p) p Set.univ ω' 0 R x x ∂blockLaw := by linarith
    exact h4.trans (le_abs_self _)
  · have h3 : -(1 / 4 * (R : ℝ) ^ 2 / R) = -((R : ℝ) / 4) := by
      rw [sq, ← mul_assoc, mul_div_assoc, div_self hR0.ne']
      ring
    have h4 := Real.pow_div_factorial_le_exp ((R : ℝ) / 4) (by linarith) A
    have h5 : (0 : ℝ) < A.factorial := Nat.cast_pos.2 (Nat.factorial_pos A)
    have h6 : (0 : ℝ) < (R : ℝ) ^ A := pow_pos hR0 A
    rw [h3, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    rw [Real.exp_neg, le_div_iff₀ h6, inv_mul_le_iff₀ (Real.exp_pos _)]
    rw [div_pow, div_div, div_le_iff₀ (by positivity)] at h4
    linarith

/-- **Best ways are short,** if the increments of the flat end have at most the size of a random
walk. -/
theorem HeightsArePrices.shortWays (H : HeightsArePrices K p) (hp : 0 < p) (hpK : p < K)
    (hM : FlatMoments K p) : ShortWays K p := by
  obtain ⟨d, hd⟩ : ∃ d, d = min (K - p) p := ⟨_, rfl⟩
  have hd0 : 0 < d := by
    rw [hd]
    exact lt_min (sub_pos.2 hpK) hp
  refine ⟨4 / d, div_pos four_pos hd0, fun A ↦ ?_⟩
  obtain ⟨C₁, hC₁, h1⟩ := H.wait_le hp hpK A
  obtain ⟨C₂, hC₂, h2⟩ := hM.far_le (half_pos hd0) A
  refine ⟨C₁ + C₂ / (4 / d) ^ A, fun R N hR hRN x ↦ ?_⟩
  have hR0 : (0 : ℝ) < R := Nat.cast_pos.2 hR
  have hr0 : 0 < 4 / d * (R : ℝ) := mul_pos (div_pos four_pos hd0) hR0
  have h3 := ENNReal.toReal_le_of_le_ofReal (div_nonneg hC₂ (pow_pos hr0 A).le)
    (h2 R (N - R) x (4 / d * R) hr0)
  have h4 := h1 R x hR
  have h5 : C₂ / (4 / d * (R : ℝ)) ^ A = C₂ / (4 / d) ^ A / (R : ℝ) ^ A := by
    rw [mul_pow, div_div]
  rw [h5] at h3
  rw [add_div]
  refine le_trans ?_ (add_le_add h4 h3)
  refine (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  obtain ⟨y, hy, h6⟩ := hω
  rcases le_or_gt (2 * (R : ℝ)) (price (K - p) p Set.univ ω 0 R x x) with h7 | h7
  · exact Or.inl h7
  · refine Or.inr ⟨y, hy, ?_⟩
    have h8 := flat_le_add hp hpK ω 0 R (N - R) x x
    rw [Nat.zero_add, Nat.add_sub_cancel' hRN] at h8
    have h9 := (min_mul_le_toll (K - p) p x y).trans
      (toll_le_price (sub_pos.2 hpK).le hp.le mem_all ω 0 R x y)
    rw [← hd] at h9
    have h10 : 4 * (R : ℝ) ≤ d * |(y : ℝ) - x| := by
      have h11 := mul_le_mul_of_nonneg_left hy hd0.le
      have h12 : d * (4 / d * (R : ℝ)) = 4 * R := by
        rw [← mul_assoc, mul_div_cancel₀ _ hd0.ne']
      linarith
    refine le_trans ?_ (le_abs_self _)
    linarith

end KExclusionFlux.KExclusion.Price
