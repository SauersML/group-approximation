/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Adapted from `GroupApproximation/CoInduction/Walsh.lean` in the repository
SauersML/group-approximation (commit 00b98d18d).
-/
module

public import BurtonKechris324.Counting

/-!
# Characters with the values `1` and `-1`

Let `K` be an abelian group in which every element has order at most two. A *Walsh system* `ψ` on a
probability space assigns to each `k ∈ K` a function `ψ k` with `ψ (k + l) = ψ k * ψ l`, such that
the integral of `ψ k` is `0` for `k ≠ 0`. Only finite sums `ev ψ c = ∑ c k * ψ k` are used here.

The main result is `exists_large`: let `f₁, f₂, f₃` be such sums with the values `1` and `-1`. If
the coefficients of `fᵢ` are concentrated on a subgroup `Kᵢ`, if the three subgroups meet pairwise
only in `0`, and if `f₁ f₂ f₃` is `1` on most of the space, then `f₁` has a coefficient larger than
`9/10`.
-/

@[expose] public section

set_option autoImplicit false

namespace BurtonKechris324

open MeasureTheory

/-! ### Bounded measurable functions -/

/-- `f` is measurable and bounded. -/
def Nice {Y : Type*} [MeasurableSpace Y] (f : Y → ℝ) : Prop :=
  Measurable f ∧ ∃ C, ∀ y, |f y| ≤ C

section Nice

variable {Y : Type*} [MeasurableSpace Y] {f g : Y → ℝ}

theorem Nice.mul (hf : Nice f) (hg : Nice g) : Nice fun y => f y * g y := by
  obtain ⟨hf1, C, hC⟩ := hf
  obtain ⟨hg1, D, hD⟩ := hg
  refine ⟨hf1.mul hg1, C * D, fun y => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hC y) (hD y) (abs_nonneg _) ((abs_nonneg _).trans (hC y))

theorem Nice.sq (hf : Nice f) : Nice fun y => f y ^ 2 := by
  have h : (fun y => f y ^ 2) = fun y => f y * f y := funext fun y => pow_two (f y)
  rw [h]
  exact hf.mul hf

theorem Nice.integrable (hf : Nice f) (ν : Measure Y) [IsProbabilityMeasure ν] :
    Integrable f ν := by
  obtain ⟨hf1, C, hC⟩ := hf
  exact Integrable.of_bound hf1.aestronglyMeasurable C (ae_of_all _ hC)

/-- A form of the Cauchy-Schwarz inequality. -/
theorem integral_mul_le (ν : Measure Y) [IsProbabilityMeasure ν] (hf : Nice f) (hg : Nice g)
    (h1 : ∫ y, f y ^ 2 ∂ν ≤ 1) (h2 : ∫ y, g y ^ 2 ∂ν ≤ 1 / 10000) :
    ∫ y, f y * g y ∂ν ≤ 1 / 100 := by
  have i1 := (hf.sq.integrable ν).const_mul (1 / 200)
  have i2 := (hg.sq.integrable ν).const_mul 50
  calc ∫ y, f y * g y ∂ν ≤ ∫ y, (1 / 200 * f y ^ 2 + 50 * g y ^ 2) ∂ν := by
        have h3 : ∀ y, f y * g y ≤ 1 / 200 * f y ^ 2 + 50 * g y ^ 2 := fun y => by
          nlinarith [sq_nonneg (f y - 100 * g y)]
        exact integral_mono ((hf.mul hg).integrable ν) (i1.add i2) h3
    _ = 1 / 200 * ∫ y, f y ^ 2 ∂ν + 50 * ∫ y, g y ^ 2 ∂ν := by
        rw [integral_add i1 i2, integral_const_mul, integral_const_mul]
    _ ≤ 1 / 100 := by linarith

end Nice

/-! ### Walsh systems -/

/-- A family of characters with the values `1` and `-1`. -/
structure IsWalsh {K Y : Type*} [AddCommGroup K] [MeasurableSpace Y] (ν : Measure Y)
    (ψ : K → Y → ℝ) : Prop where
  measurable : ∀ k, Measurable (ψ k)
  map_zero : ∀ y, ψ 0 y = 1
  map_add : ∀ k l y, ψ (k + l) y = ψ k y * ψ l y
  integral_eq : ∀ k, k ≠ 0 → ∫ y, ψ k y ∂ν = 0
  add_self : ∀ k : K, k + k = 0

/-- The finite sum `∑ c k * ψ k`. -/
noncomputable def ev {K Y : Type*} (ψ : K → Y → ℝ) (c : K →₀ ℝ) (y : Y) : ℝ :=
  Finsupp.linearCombination ℝ (fun k => ψ k y) c

theorem ev_apply {K Y : Type*} (ψ : K → Y → ℝ) (c : K →₀ ℝ) (y : Y) :
    ev ψ c y = ∑ k ∈ c.support, c k * ψ k y := by
  unfold ev
  rw [Finsupp.linearCombination_apply]
  rfl

theorem ev_add {K Y : Type*} (ψ : K → Y → ℝ) (c d : K →₀ ℝ) (y : Y) :
    ev ψ (c + d) y = ev ψ c y + ev ψ d y := by
  unfold ev
  exact map_add _ c d

theorem ev_sub {K Y : Type*} (ψ : K → Y → ℝ) (c d : K →₀ ℝ) (y : Y) :
    ev ψ (c - d) y = ev ψ c y - ev ψ d y := by
  unfold ev
  exact map_sub _ c d

theorem ev_smul {K Y : Type*} (ψ : K → Y → ℝ) (r : ℝ) (c : K →₀ ℝ) (y : Y) :
    ev ψ (r • c) y = r * ev ψ c y := by
  unfold ev
  exact map_smul _ r c

theorem ev_single {K Y : Type*} (ψ : K → Y → ℝ) (k : K) (r : ℝ) (y : Y) :
    ev ψ (Finsupp.single k r) y = r * ψ k y := by
  unfold ev
  rw [Finsupp.linearCombination_single]
  rfl

namespace IsWalsh

variable {K Y : Type*} [AddCommGroup K] [MeasurableSpace Y] {ν : Measure Y} {ψ : K → Y → ℝ}

theorem mul_self (h : IsWalsh ν ψ) (k : K) (y : Y) : ψ k y * ψ k y = 1 := by
  rw [← h.map_add, h.add_self, h.map_zero]

theorem abs_eq (h : IsWalsh ν ψ) (k : K) (y : Y) : |ψ k y| = 1 := by
  rcases mul_self_eq_one_iff.mp (h.mul_self k y) with h1 | h1
  · rw [h1, abs_one]
  · rw [h1, abs_neg, abs_one]

theorem nice (h : IsWalsh ν ψ) (k : K) : Nice (ψ k) :=
  ⟨h.measurable k, 1, fun y => (h.abs_eq k y).le⟩

theorem nice_ev (h : IsWalsh ν ψ) (c : K →₀ ℝ) : Nice (ev ψ c) := by
  have h1 : ev ψ c = fun y => ∑ k ∈ c.support, c k * ψ k y := funext fun y => ev_apply ψ c y
  rw [h1]
  refine ⟨Finset.measurable_fun_sum _ fun k _ => (h.measurable k).const_mul (c k),
    ∑ k ∈ c.support, |c k|, fun y => ?_⟩
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [abs_mul, h.abs_eq, mul_one]

/-- Two elements with sum `0` are equal. -/
theorem eq_of_add_eq_zero (h : IsWalsh ν ψ) {k l : K} (hkl : k + l = 0) : l = k := by
  have h1 : k + l = k + k := hkl.trans (h.add_self k).symm
  exact add_left_cancel h1

variable [IsProbabilityMeasure ν]

/-- The coefficients of a finite sum are integrals. -/
theorem integral_mul_ev (h : IsWalsh ν ψ) (m : K) (c : K →₀ ℝ) :
    ∫ y, ψ m y * ev ψ c y ∂ν = c m := by
  have h1 : ∀ y, ψ m y * ev ψ c y = ∑ k ∈ c.support, c k * ψ (m + k) y := by
    intro y
    rw [ev_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [h.map_add]
    ring
  rw [integral_congr_ae (ae_of_all _ h1), integral_finsetSum _ fun k _ =>
    ((h.nice (m + k)).integrable ν).const_mul (c k)]
  rw [Finset.sum_eq_single m]
  · rw [integral_const_mul, h.add_self]
    have h2 : ∫ y, ψ 0 y ∂ν = 1 := by
      rw [integral_congr_ae (ae_of_all _ h.map_zero), integral_const, probReal_univ, one_smul]
    rw [h2, mul_one]
  · intro k _ hk
    have h2 : m + k ≠ 0 := fun h3 => hk (h.eq_of_add_eq_zero h3)
    rw [integral_const_mul, h.integral_eq _ h2, mul_zero]
  · intro hm
    rw [Finsupp.notMem_support_iff.mp hm]
    simp only [zero_mul, integral_zero]

theorem integral_ev (h : IsWalsh ν ψ) (c : K →₀ ℝ) : ∫ y, ev ψ c y ∂ν = c 0 := by
  have h1 : ∀ y, ev ψ c y = ψ 0 y * ev ψ c y := fun y => by rw [h.map_zero, one_mul]
  rw [← h.integral_mul_ev 0 c]
  exact integral_congr_ae (ae_of_all _ h1)

theorem integral_ev_mul (h : IsWalsh ν ψ) (c d : K →₀ ℝ) :
    ∫ y, ev ψ c y * ev ψ d y ∂ν = ∑ k ∈ c.support, c k * d k := by
  have h1 : ∀ y, ev ψ c y * ev ψ d y = ∑ k ∈ c.support, c k * (ψ k y * ev ψ d y) := by
    intro y
    rw [ev_apply ψ c, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => mul_assoc _ _ _
  rw [integral_congr_ae (ae_of_all _ h1), integral_finsetSum _ fun k _ =>
    (((h.nice k).mul (h.nice_ev d)).integrable ν).const_mul (c k)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_const_mul, h.integral_mul_ev]

/-- Parseval's identity for finite sums. -/
theorem integral_ev_sq (h : IsWalsh ν ψ) (c : K →₀ ℝ) :
    ∫ y, ev ψ c y ^ 2 ∂ν = mass Set.univ c := by
  have h1 : ∀ y, ev ψ c y ^ 2 = ev ψ c y * ev ψ c y := fun y => pow_two _
  rw [integral_congr_ae (ae_of_all _ h1), h.integral_ev_mul, mass_univ]
  exact Finset.sum_congr rfl fun k _ => (pow_two _).symm

/-- The squares of the coefficients of a function with the values `1` and `-1` add up to `1`. -/
theorem mass_eq_one (h : IsWalsh ν ψ) {c : K →₀ ℝ} (hc : ∀ y, ev ψ c y ^ 2 = 1) :
    mass Set.univ c = 1 := by
  rw [← h.integral_ev_sq, integral_congr_ae (ae_of_all _ hc), integral_const, probReal_univ,
    one_smul]

theorem integral_triple (h : IsWalsh ν ψ) (c₁ g₂ g₃ : K →₀ ℝ) :
    ∫ y, ev ψ c₁ y * (ev ψ g₂ y * ev ψ g₃ y) ∂ν
      = ∑ q ∈ g₂.support, ∑ r ∈ g₃.support, g₂ q * g₃ r * c₁ (q + r) := by
  have h1 : ∀ y, ev ψ c₁ y * (ev ψ g₂ y * ev ψ g₃ y)
      = ∑ q ∈ g₂.support, ∑ r ∈ g₃.support, g₂ q * g₃ r * (ψ (q + r) y * ev ψ c₁ y) := by
    intro y
    rw [ev_apply ψ g₂, ev_apply ψ g₃, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [h.map_add]
    ring
  have i1 : ∀ q r : K, Integrable (fun y => g₂ q * g₃ r * (ψ (q + r) y * ev ψ c₁ y)) ν :=
    fun q r => (((h.nice (q + r)).mul (h.nice_ev c₁)).integrable ν).const_mul (g₂ q * g₃ r)
  rw [integral_congr_ae (ae_of_all _ h1), integral_finsetSum g₂.support fun q _ =>
    integrable_finsetSum g₃.support fun r _ => i1 q r]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [integral_finsetSum g₃.support fun r _ => i1 q r]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [integral_const_mul, h.integral_mul_ev]

end IsWalsh

/-! ### A large coefficient -/

section Large

variable {K Y : Type*} [AddCommGroup K] [MeasurableSpace Y] {ν : Measure Y}
  [IsProbabilityMeasure ν] {ψ : K → Y → ℝ}

/-- Three functions with the values `1` and `-1`, a multiplicative relation, and coefficients that
are concentrated on three subgroups: then one coefficient is large. -/
theorem exists_large (h : IsWalsh ν ψ) {K₁ K₂ K₃ : AddSubgroup K}
    (h12 : ∀ k ∈ K₁, k ∈ K₂ → k = 0) (h13 : ∀ k ∈ K₁, k ∈ K₃ → k = 0)
    (h23 : ∀ k ∈ K₂, k ∈ K₃ → k = 0) (c₁ c₂ c₃ : K →₀ ℝ) (h1 : ∀ y, ev ψ c₁ y ^ 2 = 1)
    (h2 : ∀ y, ev ψ c₂ y ^ 2 = 1) (h3 : ∀ y, ev ψ c₃ y ^ 2 = 1)
    (o1 : mass (K₁ : Set K)ᶜ c₁ ≤ 1 / 10000) (o2 : mass (K₂ : Set K)ᶜ c₂ ≤ 1 / 10000)
    (o3 : mass (K₃ : Set K)ᶜ c₃ ≤ 1 / 10000)
    (hint : 95 / 100 ≤ ∫ y, ev ψ c₁ y * ev ψ c₂ y * ev ψ c₃ y ∂ν) : ∃ p, 9 / 10 < |c₁ p| := by
  classical
  by_contra hno
  have hM : ∀ p, |c₁ p| ≤ 9 / 10 := fun p => not_lt.mp fun hp => hno ⟨p, hp⟩
  obtain ⟨g₂, hg₂⟩ : ∃ g, g = c₂.filter fun k => k ∈ (K₂ : Set K) := ⟨_, rfl⟩
  obtain ⟨g₃, hg₃⟩ : ∃ g, g = c₃.filter fun k => k ∈ (K₃ : Set K) := ⟨_, rfl⟩
  obtain ⟨d₂, hd₂⟩ : ∃ d, d = c₂.filter fun k => ¬k ∈ (K₂ : Set K) := ⟨_, rfl⟩
  obtain ⟨d₃, hd₃⟩ : ∃ d, d = c₃.filter fun k => ¬k ∈ (K₃ : Set K) := ⟨_, rfl⟩
  have e2 : ∀ y, ev ψ c₂ y = ev ψ g₂ y + ev ψ d₂ y := by
    intro y
    rw [← ev_add, hg₂, hd₂, Finsupp.filter_add_filter_not]
  have e3 : ∀ y, ev ψ c₃ y = ev ψ g₃ y + ev ψ d₃ y := by
    intro y
    rw [← ev_add, hg₃, hd₃, Finsupp.filter_add_filter_not]
  have m2 : ∫ y, ev ψ d₂ y ^ 2 ∂ν ≤ 1 / 10000 := by
    rw [h.integral_ev_sq, hd₂, mass_filter_not (K₂ : Set K) c₂]
    exact o2
  have m3 : ∫ y, ev ψ d₃ y ^ 2 ∂ν ≤ 1 / 10000 := by
    rw [h.integral_ev_sq, hd₃, mass_filter_not (K₃ : Set K) c₃]
    exact o3
  have s2 : ∑ k ∈ g₂.support, g₂ k ^ 2 ≤ 1 := by
    rw [hg₂]
    exact (sum_filter_sq_le (K₂ : Set K) c₂).trans_eq (h.mass_eq_one h2)
  have s3 : ∑ k ∈ g₃.support, g₃ k ^ 2 ≤ 1 := by
    rw [hg₃]
    exact (sum_filter_sq_le (K₃ : Set K) c₃).trans_eq (h.mass_eq_one h3)
  have n1 := h.nice_ev c₁
  -- the first replacement
  have r1 : ∫ y, ev ψ c₁ y * ev ψ c₂ y * ev ψ d₃ y ∂ν ≤ 1 / 100 := by
    refine integral_mul_le ν (n1.mul (h.nice_ev c₂)) (h.nice_ev d₃) (le_of_eq ?_) m3
    have h4 : ∀ y, (ev ψ c₁ y * ev ψ c₂ y) ^ 2 = 1 := fun y => by rw [mul_pow, h1, h2, one_mul]
    rw [integral_congr_ae (ae_of_all _ h4), integral_const, probReal_univ, one_smul]
  -- the second replacement
  have r2 : ∫ y, ev ψ c₁ y * ev ψ g₃ y * ev ψ d₂ y ∂ν ≤ 1 / 100 := by
    refine integral_mul_le ν (n1.mul (h.nice_ev g₃)) (h.nice_ev d₂) ?_ m2
    have h4 : ∀ y, (ev ψ c₁ y * ev ψ g₃ y) ^ 2 = ev ψ g₃ y ^ 2 := fun y => by
      rw [mul_pow, h1, one_mul]
    rw [integral_congr_ae (ae_of_all _ h4), h.integral_ev_sq, mass_univ]
    exact s3
  -- the main term
  have r3 : ∫ y, ev ψ c₁ y * (ev ψ g₂ y * ev ψ g₃ y) ∂ν ≤ 9 / 10 + 1 / 100 := by
    rw [h.integral_triple]
    refine pairs_le h12 h13 h23 c₁ g₂ g₃ g₂.support g₃.support (fun k hk => ?_) (fun k hk => ?_) hM
      s2 s3 o1
    · by_contra h4
      refine Finsupp.mem_support_iff.mp hk ?_
      rw [hg₂]
      exact Finsupp.filter_apply_neg (fun k => k ∈ (K₂ : Set K)) c₂ h4
    · by_contra h4
      refine Finsupp.mem_support_iff.mp hk ?_
      rw [hg₃]
      exact Finsupp.filter_apply_neg (fun k => k ∈ (K₃ : Set K)) c₃ h4
  have i1 := ((n1.mul (h.nice_ev c₂)).mul (h.nice_ev d₃)).integrable ν
  have i2 := ((n1.mul (h.nice_ev g₃)).mul (h.nice_ev d₂)).integrable ν
  have i3 := (n1.mul ((h.nice_ev g₂).mul (h.nice_ev g₃))).integrable ν
  have hsplit : ∫ y, ev ψ c₁ y * ev ψ c₂ y * ev ψ c₃ y ∂ν
      = ∫ y, ev ψ c₁ y * ev ψ c₂ y * ev ψ d₃ y ∂ν
        + ∫ y, ev ψ c₁ y * ev ψ g₃ y * ev ψ d₂ y ∂ν
        + ∫ y, ev ψ c₁ y * (ev ψ g₂ y * ev ψ g₃ y) ∂ν := by
    have h4 : ∀ y, ev ψ c₁ y * ev ψ c₂ y * ev ψ c₃ y = ev ψ c₁ y * ev ψ c₂ y * ev ψ d₃ y
        + ev ψ c₁ y * ev ψ g₃ y * ev ψ d₂ y + ev ψ c₁ y * (ev ψ g₂ y * ev ψ g₃ y) := by
      intro y
      rw [e3 y, e2 y]
      ring
    have i4 : Integrable (fun y => ev ψ c₁ y * ev ψ c₂ y * ev ψ d₃ y
        + ev ψ c₁ y * ev ψ g₃ y * ev ψ d₂ y) ν := i1.add i2
    rw [← integral_add i1 i2, ← integral_add i4 i3]
    exact integral_congr_ae (ae_of_all _ h4)
  rw [hsplit] at hint
  linarith

end Large

end BurtonKechris324
