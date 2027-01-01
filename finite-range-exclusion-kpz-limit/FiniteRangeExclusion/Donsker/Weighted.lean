/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Donsker.Approx
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.Instances.Int
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Convergence in law in the norm `sup |f x| / (1 + |x|)`

Random continuous functions with `f 0 = 0` whose increments over short intervals and long intervals
are controlled (`Fluct`) converge in law in this norm if their increments on every finite grid
converge in law (`convLaw_wdiv`).
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped BoundedContinuousFunction

namespace FiniteRangeExclusion.Donsker

/-! ## The weighted function -/

open scoped Classical in
/-- `x ↦ f x / (1 + |x|)` as a bounded continuous function; `0` if it is not one. -/
noncomputable def wdiv (f : ℝ → ℝ) : ℝ →ᵇ ℝ :=
  if h : Continuous f ∧ ∃ C : ℝ, ∀ x, |f x / (1 + |x|)| ≤ C then
    BoundedContinuousFunction.ofNormedAddCommGroup (fun x => f x / (1 + |x|))
      (h.1.div (continuous_const.add continuous_abs) fun x => by positivity)
      h.2.choose h.2.choose_spec
  else 0

theorem wdiv_apply {f : ℝ → ℝ} (hf : Continuous f) {C : ℝ}
    (hC : ∀ x, |f x / (1 + |x|)| ≤ C) (x : ℝ) : wdiv f x = f x / (1 + |x|) := by
  have h : Continuous f ∧ ∃ C : ℝ, ∀ x, |f x / (1 + |x|)| ≤ C := ⟨hf, C, hC⟩
  rw [wdiv, dif_pos h]
  rfl

theorem abs_div_weight_le (a x : ℝ) : |a / (1 + |x|)| ≤ |a| := by
  have h1 : (1 : ℝ) ≤ 1 + |x| := le_add_of_nonneg_right (abs_nonneg x)
  rw [abs_div, abs_of_pos (lt_of_lt_of_le one_pos h1)]
  exact div_le_self (abs_nonneg a) h1

/-- A continuous function that is at most `c (1 + |x|)` outside a compact interval is bounded in
the weighted norm. -/
theorem exists_weight_bound {f : ℝ → ℝ} (hf : Continuous f) {R c : ℝ}
    (h : ∀ x, R ≤ |x| → |f x| ≤ c * (1 + |x|)) : ∃ C : ℝ, ∀ x, |f x / (1 + |x|)| ≤ C := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
    hf.continuousOn
  refine ⟨max M c, fun x => ?_⟩
  by_cases hx : R ≤ |x|
  · have w : (0 : ℝ) < 1 + |x| := by positivity
    rw [abs_div, abs_of_pos w, div_le_iff₀ w]
    exact (h x hx).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) w.le)
  · have := hM x (abs_le.1 (not_le.1 hx).le)
    exact (abs_div_weight_le _ _).trans (le_trans this (le_max_left _ _))

/-! ## The projection on a grid -/

/-- The cells `[j δ, (j+1) δ]` with `-N ≤ j < N`. -/
abbrev Cells (N : ℕ) : Type := Finset.Ico (-(N : ℤ)) N

/-- The increments of `f` over the cells. -/
def incr (δ : ℝ) (N : ℕ) (f : ℝ → ℝ) : Cells N → ℝ :=
  fun j => f (((j.1 : ℝ) + 1) * δ) - f ((j.1 : ℝ) * δ)

/-- The piecewise linear profile of one cell. -/
noncomputable def profile (δ : ℝ) (j : ℤ) (x : ℝ) : ℝ :=
  max 0 (min 1 (x / δ - j)) - if j < 0 then 1 else 0

theorem continuous_profile (δ : ℝ) (j : ℤ) : Continuous (profile δ j) :=
  (continuous_const.max (continuous_const.min
    ((continuous_id.div_const δ).sub continuous_const))).sub continuous_const

theorem abs_profile_le (δ : ℝ) (j : ℤ) (x : ℝ) : |profile δ j x| ≤ 1 := by
  have h0 : (0 : ℝ) ≤ max 0 (min 1 (x / δ - j)) := le_max_left _ _
  have h1 : max 0 (min 1 (x / δ - j)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
  unfold profile
  rw [abs_le]
  split <;> constructor <;> linarith

/-- The profile divided by the weight. -/
noncomputable def ramp (δ : ℝ) (j : ℤ) : ℝ →ᵇ ℝ := wdiv (profile δ j)

theorem ramp_apply (δ : ℝ) (j : ℤ) (x : ℝ) : ramp δ j x = profile δ j x / (1 + |x|) :=
  wdiv_apply (continuous_profile δ j)
    (fun y => (abs_div_weight_le _ _).trans (abs_profile_le δ j y)) x

/-- The function rebuilt from the increments over the cells. -/
noncomputable def proj (δ : ℝ) (N : ℕ) (v : Cells N → ℝ) : ℝ →ᵇ ℝ :=
  ∑ j : Cells N, v j • ramp δ j.1

theorem continuous_proj (δ : ℝ) (N : ℕ) : Continuous (proj δ N) :=
  continuous_finsetSum _ fun j _ => (continuous_apply j).smul continuous_const

theorem proj_apply (δ : ℝ) (N : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    proj δ N (incr δ N f) x = (∑ j ∈ Finset.Ico (-(N : ℤ)) N,
      (f (((j : ℝ) + 1) * δ) - f ((j : ℝ) * δ)) * profile δ j x) / (1 + |x|) := by
  rw [proj, BoundedContinuousFunction.coe_sum, Finset.sum_apply, Finset.sum_div,
    ← Finset.sum_coe_sort (Finset.Ico (-(N : ℤ)) N)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [BoundedContinuousFunction.coe_smul, Pi.smul_apply, ramp_apply, smul_eq_mul, mul_div_assoc]
  rfl

theorem sum_Ico_int_sub (g : ℤ → ℝ) {a b : ℤ} (h : a ≤ b) :
    ∑ j ∈ Finset.Ico a b, (g (j + 1) - g j) = g b - g a := by
  induction b, h using Int.leInduction with
  | base => simp
  | succ b hab ih =>
    rw [← Finset.insert_Ico_right_eq_Ico_add_one hab, Finset.sum_insert (by simp), ih]
    ring

/-- The sum of the increments against the profiles, for `x = (J + θ) δ` in the grid. -/
theorem sum_profile_inside {δ : ℝ} (hδ : 0 < δ) {N : ℕ} (g : ℤ → ℝ) {J : ℤ}
    (hJ : -(N : ℤ) ≤ J) (hJ' : J < N) {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) {x : ℝ}
    (hx : x = ((J : ℝ) + θ) * δ) :
    ∑ j ∈ Finset.Ico (-(N : ℤ)) N, (g (j + 1) - g j) * profile δ j x =
      g J + θ * (g (J + 1) - g J) - g 0 := by
  have hxd : x / δ = J + θ := by rw [hx, mul_div_assoc, div_self hδ.ne', mul_one]
  have hterm : ∀ j : ℤ, (g (j + 1) - g j) * profile δ j x =
      (if j < J then g (j + 1) - g j else 0) - (if j < 0 then g (j + 1) - g j else 0) +
        (if j = J then θ * (g (J + 1) - g J) else 0) := by
    intro j
    have hc : max 0 (min 1 (x / δ - j)) =
        (if j < J then (1 : ℝ) else 0) + (if j = J then θ else 0) := by
      rw [hxd]
      rcases lt_trichotomy j J with h | h | h
      · have : (j : ℝ) + 1 ≤ J := by exact_mod_cast h
        rw [if_pos h, if_neg h.ne, min_eq_left (by linarith), max_eq_right zero_le_one,
          add_zero]
      · subst h
        rw [if_neg (lt_irrefl _), if_pos rfl, add_sub_cancel_left, min_eq_right hθ',
          max_eq_right hθ, zero_add]
      · have : (J : ℝ) + 1 ≤ j := by exact_mod_cast h
        rw [if_neg (not_lt.2 h.le), if_neg h.ne', add_zero,
          max_eq_left ((min_le_right _ _).trans (by linarith))]
    unfold profile
    rw [hc]
    by_cases h : j = J
    · subst h
      by_cases h0 : j < 0
      · simp only [lt_irrefl, if_false, if_true, if_pos h0]
        ring
      · simp only [lt_irrefl, if_false, if_true, if_neg h0]
        ring
    · simp only [if_neg h]
      split_ifs <;> ring
  have htel : ∀ M : ℤ, -(N : ℤ) ≤ M → M ≤ N →
      ∑ j ∈ Finset.Ico (-(N : ℤ)) N, (if j < M then g (j + 1) - g j else 0) =
        g M - g (-N) := by
    intro M h1 h2
    rw [← Finset.sum_filter, Finset.Ico_filter_lt, min_eq_right h2, sum_Ico_int_sub g h1]
  rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    htel J hJ hJ'.le, htel 0 (by omega) (by omega), Finset.sum_ite_eq',
    if_pos (Finset.mem_Ico.2 ⟨hJ, hJ'⟩)]
  ring

/-- The sum of the increments against the profiles, to the right of the grid. -/
theorem sum_profile_right {δ : ℝ} (hδ : 0 < δ) {N : ℕ} (g : ℤ → ℝ) {x : ℝ}
    (hx : (N : ℝ) * δ ≤ x) :
    ∑ j ∈ Finset.Ico (-(N : ℤ)) N, (g (j + 1) - g j) * profile δ j x = g N - g 0 := by
  have hxd : (N : ℝ) ≤ x / δ := (le_div_iff₀ hδ).2 hx
  have hterm : ∀ j ∈ Finset.Ico (-(N : ℤ)) N, (g (j + 1) - g j) * profile δ j x =
      if 0 ≤ j then g (j + 1) - g j else 0 := by
    intro j hj
    have : (j : ℝ) + 1 ≤ N := by exact_mod_cast (Finset.mem_Ico.1 hj).2
    unfold profile
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
    by_cases h : j < 0
    · rw [if_pos h, if_neg (not_le.2 h), sub_self, mul_zero]
    · rw [if_neg h, if_pos (not_lt.1 h), sub_zero, mul_one]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.Ico_filter_le,
    max_eq_right (by omega), sum_Ico_int_sub g (by omega)]

/-- The sum of the increments against the profiles, to the left of the grid. -/
theorem sum_profile_left {δ : ℝ} (hδ : 0 < δ) {N : ℕ} (g : ℤ → ℝ) {x : ℝ}
    (hx : x ≤ -((N : ℝ) * δ)) :
    ∑ j ∈ Finset.Ico (-(N : ℤ)) N, (g (j + 1) - g j) * profile δ j x = g (-N) - g 0 := by
  have hxd : x / δ ≤ -(N : ℝ) := by
    rw [div_le_iff₀ hδ]
    linarith
  have hterm : ∀ j ∈ Finset.Ico (-(N : ℤ)) N, (g (j + 1) - g j) * profile δ j x =
      -(if j < 0 then g (j + 1) - g j else 0) := by
    intro j hj
    have : -(N : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Ico.1 hj).1
    unfold profile
    rw [max_eq_left ((min_le_right _ _).trans (by linarith))]
    split <;> ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib, ← Finset.sum_filter,
    Finset.Ico_filter_lt, min_eq_right (by omega), sum_Ico_int_sub g (by omega), neg_sub]

/-- The error of the projection. -/
theorem dist_wdiv_proj_le {f : ℝ → ℝ} (hf : Continuous f) (h0 : f 0 = 0) {δ ε : ℝ} (hδ : 0 < δ)
    (hε : 0 ≤ ε) {N : ℕ}
    (hcell : ∀ j ∈ Finset.Ico (-(N : ℤ)) N, ∀ y ∈ Icc ((j : ℝ) * δ) ((j : ℝ) * δ + δ),
      |f y - f ((j : ℝ) * δ)| ≤ ε)
    (hbd : ∃ C : ℝ, ∀ x, |f x / (1 + |x|)| ≤ C)
    (hfar : ∀ x z : ℝ, |z| = (N : ℝ) * δ → |z| ≤ |x| → 0 ≤ x * z →
      |f x - f z| ≤ 2 * ε * (1 + |x|)) :
    dist (wdiv f) (proj δ N (incr δ N f)) ≤ 2 * ε := by
  obtain ⟨C, hC⟩ := hbd
  rw [BoundedContinuousFunction.dist_le (by linarith)]
  intro x
  rw [wdiv_apply hf hC, proj_apply, Real.dist_eq, ← sub_div]
  have w : (0 : ℝ) < 1 + |x| := by positivity
  have w1 : (1 : ℝ) ≤ 1 + |x| := le_add_of_nonneg_right (abs_nonneg x)
  rw [abs_div, abs_of_pos w, div_le_iff₀ w]
  set g : ℤ → ℝ := fun j => f ((j : ℝ) * δ) with hg
  have hsum : ∑ j ∈ Finset.Ico (-(N : ℤ)) N,
      (f (((j : ℝ) + 1) * δ) - f ((j : ℝ) * δ)) * profile δ j x =
      ∑ j ∈ Finset.Ico (-(N : ℤ)) N, (g (j + 1) - g j) * profile δ j x := by
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hg, Int.cast_add, Int.cast_one]
  have g0 : g 0 = 0 := by simp [hg, h0]
  rw [hsum]
  have hNδ : (0 : ℝ) ≤ (N : ℝ) * δ := mul_nonneg N.cast_nonneg hδ.le
  rcases le_or_gt ((N : ℝ) * δ) x with hr | hr
  · rw [sum_profile_right hδ g hr, g0, sub_zero]
    have hz : |(N : ℝ) * δ| = (N : ℝ) * δ := abs_of_nonneg hNδ
    have e : g N = f ((N : ℝ) * δ) := by simp [hg]
    rw [e]
    exact hfar x _ hz (hz.trans_le (hr.trans (le_abs_self x)))
      (mul_nonneg (hNδ.trans hr) hNδ)
  rcases le_or_gt x (-((N : ℝ) * δ)) with hl | hl
  · rw [sum_profile_left hδ g hl, g0, sub_zero]
    have hz : |-((N : ℝ) * δ)| = (N : ℝ) * δ := by rw [abs_neg, abs_of_nonneg hNδ]
    have e : g (-N) = f (-((N : ℝ) * δ)) := by simp [hg]
    rw [e]
    refine hfar x _ hz (hz.trans_le (le_trans (by linarith) (neg_le_abs x))) ?_
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  set J := ⌊x / δ⌋ with hJ
  have hJ1 : -(N : ℤ) ≤ J := by
    rw [hJ, Int.le_floor, le_div_iff₀ hδ]
    push_cast
    linarith
  have hJ2 : J < N := by
    rw [hJ, Int.floor_lt, div_lt_iff₀ hδ]
    exact_mod_cast hr
  set θ := x / δ - J with hθ
  have hθ0 : 0 ≤ θ := sub_nonneg.2 (Int.floor_le _)
  have hθ1 : θ ≤ 1 := by
    have := Int.lt_floor_add_one (x / δ)
    rw [← hJ] at this
    linarith
  have hx : x = ((J : ℝ) + θ) * δ := by
    rw [hθ, add_sub_cancel, div_mul_cancel₀ _ hδ.ne']
  rw [sum_profile_inside hδ g hJ1 hJ2 hθ0 hθ1 hx, g0, sub_zero]
  have hmem : J ∈ Finset.Ico (-(N : ℤ)) N := Finset.mem_Ico.2 ⟨hJ1, hJ2⟩
  have eg : g (J + 1) = f ((J : ℝ) * δ + δ) := by
    simp only [hg, Int.cast_add, Int.cast_one, add_mul, one_mul]
  have hxmem : x ∈ Icc ((J : ℝ) * δ) ((J : ℝ) * δ + δ) := by
    have h1 := mul_nonneg hθ0 hδ.le
    have h2 := mul_le_mul_of_nonneg_right hθ1 hδ.le
    rw [add_mul] at hx
    constructor <;> linarith
  have h1 := hcell J hmem x hxmem
  have h2 := hcell J hmem ((J : ℝ) * δ + δ) ⟨le_add_of_nonneg_right hδ.le, le_rfl⟩
  rw [← eg] at h2
  have h3 : |θ * (g (J + 1) - g J)| ≤ ε := by
    rw [abs_mul, abs_of_nonneg hθ0]
    calc θ * |g (J + 1) - g J| ≤ 1 * ε := mul_le_mul hθ1 h2 (abs_nonneg _) zero_le_one
      _ = ε := one_mul ε
  have h4 : |f x - (g J + θ * (g (J + 1) - g J))| ≤ 2 * ε := by
    have e : f x - (g J + θ * (g (J + 1) - g J)) =
        (f x - g J) - θ * (g (J + 1) - g J) := by ring
    rw [e]
    exact (abs_sub _ _).trans (by linarith [show |f x - g J| ≤ ε from h1])
  exact h4.trans (le_mul_of_one_le_right (by linarith) w1)

/-- The error of the projection, for a function that is small compared with `|x|` far out. -/
theorem dist_wdiv_proj_le_of_tail {f : ℝ → ℝ} (hf : Continuous f) (h0 : f 0 = 0) {δ ε : ℝ}
    (hδ : 0 < δ) (hε : 0 ≤ ε) {N : ℕ}
    (hcell : ∀ j ∈ Finset.Ico (-(N : ℤ)) N, ∀ y ∈ Icc ((j : ℝ) * δ) ((j : ℝ) * δ + δ),
      |f y - f ((j : ℝ) * δ)| ≤ ε)
    (htail : ∀ y, (N : ℝ) * δ ≤ |y| → |f y| ≤ ε * (1 + |y|)) :
    dist (wdiv f) (proj δ N (incr δ N f)) ≤ 2 * ε := by
  refine dist_wdiv_proj_le hf h0 hδ hε hcell (exists_weight_bound hf htail) fun x z hz hzx _ => ?_
  have h1 := htail x (hz ▸ hzx)
  have h2 := htail z hz.ge
  have h3 : ε * (1 + |z|) ≤ ε * (1 + |x|) := mul_le_mul_of_nonneg_left (by linarith) hε
  have := abs_sub (f x) (f z)
  linarith

/-! ## Random functions -/

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
  {P' : Measure Ω'}

/-- A random continuous function with value `0` at `0`. -/
structure IsRandomPath (f : Ω → ℝ → ℝ) : Prop where
  continuous : ∀ ω, Continuous (f ω)
  zero : ∀ ω, f ω 0 = 0
  measurable : ∀ x, Measurable fun ω => f ω x

/-- The oscillation over intervals of length `L ≥ h` is of order `L^(1/2)`, in the sense of a
fourth moment. -/
def Fluct (P : Measure Ω) (f : Ω → ℝ → ℝ) (C h : ℝ) : Prop :=
  ∀ a L b : ℝ, h ≤ L → 0 < L → 0 < b →
    P.real {ω | ∃ y ∈ Icc a (a + L), b < |f ω y - f ω a|} ≤ C * L ^ 2 / b ^ 4

theorem measurable_incr {f : Ω → ℝ → ℝ} (hf : IsRandomPath f) (δ : ℝ) (N : ℕ) :
    Measurable fun ω => incr δ N (f ω) :=
  measurable_pi_iff.2 fun _ => (hf.measurable _).sub (hf.measurable _)

/-- The event that `|f y| > ε |y|` for some `|y| ≥ R` is unlikely for large `R`. -/
theorem measureReal_tail_le [IsFiniteMeasure P] {f : Ω → ℝ → ℝ} (hf : IsRandomPath f)
    {C h ε R : ℝ} (hC : 0 ≤ C) (hF : Fluct P f C h) (hε : 0 < ε) (hR : 0 < R) (hhR : h ≤ R) :
    P.real {ω | ∃ y, R ≤ |y| ∧ ε * |y| < |f ω y|} ≤ 200 * C / (ε ^ 4 * R ^ 2) := by
  set L : ℕ → ℝ := fun k => 2 ^ (k + 1) * R with hL
  set b : ℕ → ℝ := fun k => ε * 2 ^ k * R / 2 with hb
  set A : ℕ → Set Ω := fun k => {ω | ∃ y ∈ Icc (0 : ℝ) (0 + L k), b k < |f ω y - f ω 0|} ∪
    {ω | ∃ y ∈ Icc (-L k) (-L k + L k), b k < |f ω y - f ω (-L k)|} with hA
  have Lpos : ∀ k, 0 < L k := fun k => by positivity
  have bpos : ∀ k, 0 < b k := fun k => by positivity
  have hLh : ∀ k, h ≤ L k := fun k =>
    hhR.trans (le_mul_of_one_le_left hR.le (one_le_pow₀ one_le_two))
  set c : ℝ := 128 * C / (ε ^ 4 * R ^ 2) with hc
  have hc0 : 0 ≤ c := by positivity
  have hAk : ∀ k, P.real (A k) ≤ c * (1 / 4) ^ k := by
    intro k
    have h1 := hF 0 (L k) (b k) (hLh k) (Lpos k) (bpos k)
    have h2 := hF (-L k) (L k) (b k) (hLh k) (Lpos k) (bpos k)
    have e : C * L k ^ 2 / b k ^ 4 + C * L k ^ 2 / b k ^ 4 = c * (1 / 4) ^ k := by
      have e4 : ((1 : ℝ) / 4) ^ k = 1 / (2 ^ k) ^ 2 := by
        rw [div_pow, one_pow, ← pow_mul, mul_comm k, pow_mul]
        norm_num
      simp only [hL, hb, hc, e4, pow_succ (2 : ℝ) k]
      field_simp
      ring
    exact (measureReal_union_le _ _).trans ((add_le_add h1 h2).trans_eq e)
  have hsub : {ω | ∃ y, R ≤ |y| ∧ ε * |y| < |f ω y|} ⊆ ⋃ k, A k := by
    rintro ω ⟨y, hy, hlt⟩
    have hex : 1 ≤ |y| / R := (one_le_div hR).2 hy
    obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near hex one_lt_two
    rw [le_div_iff₀ hR] at hk1
    rw [div_lt_iff₀ hR] at hk2
    refine mem_iUnion.2 ⟨k, ?_⟩
    have hbk : 2 * b k ≤ ε * |y| := by
      have := mul_le_mul_of_nonneg_left hk1 hε.le
      simp only [hb]
      linarith
    have hyL : |y| ≤ L k := hk2.le
    rcases le_or_gt 0 y with h0 | h0
    · rw [abs_of_nonneg h0] at hyL hbk hlt
      refine Or.inl ⟨y, ⟨h0, by rwa [zero_add]⟩, ?_⟩
      rw [hf.zero, sub_zero]
      have := mul_nonneg hε.le h0
      linarith
    · rw [abs_of_neg h0] at hyL hbk hlt
      refine Or.inr ?_
      by_contra hcon
      simp only [mem_setOf_eq, not_exists, not_and, not_lt] at hcon
      have h1 := hcon y ⟨by linarith, by linarith⟩
      have h2 := hcon 0 ⟨by linarith [Lpos k], by linarith⟩
      rw [hf.zero, zero_sub, abs_neg] at h2
      have h3 := abs_add_le (f ω y - f ω (-L k)) (f ω (-L k))
      rw [sub_add_cancel] at h3
      linarith
  have hsum : Summable fun k : ℕ => c * (1 / 4 : ℝ) ^ k :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left c
  have htsum : ∑' k : ℕ, c * (1 / 4 : ℝ) ^ k = c * (4 / 3) := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have hfinal : P.real (⋃ k, A k) ≤ c * (4 / 3) := by
    have hle : P (⋃ k, A k) ≤ ENNReal.ofReal (c * (4 / 3)) := by
      refine (measure_iUnion_le A).trans ?_
      rw [← htsum, ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsum]
      refine ENNReal.tsum_le_tsum fun k => ?_
      rw [← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal (hAk k)
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hle
  refine (measureReal_mono hsub).trans (hfinal.trans ?_)
  rw [hc, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- The event that the projection error is more than `2 ε` is unlikely. -/
theorem measureReal_dist_proj_le [IsFiniteMeasure P] {f : Ω → ℝ → ℝ} (hf : IsRandomPath f)
    {C h ε δ : ℝ} {N : ℕ} (hC : 0 ≤ C) (hF : Fluct P f C h) (hε : 0 < ε) (hδ : 0 < δ)
    (hN : 1 ≤ N) (hhδ : h ≤ δ) :
    P.real {ω | 2 * ε < dist (wdiv (f ω)) (proj δ N (incr δ N (f ω)))} ≤
      2 * C * ((N : ℝ) * δ) * δ / ε ^ 4 + 200 * C / (ε ^ 4 * ((N : ℝ) * δ) ^ 2) := by
  have N1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have Rpos : 0 < (N : ℝ) * δ := mul_pos (lt_of_lt_of_le one_pos N1) hδ
  have hhR : h ≤ (N : ℝ) * δ := hhδ.trans (le_mul_of_one_le_left hδ.le N1)
  set A : Set Ω := ⋃ j ∈ Finset.Ico (-(N : ℤ)) N,
    {ω | ∃ y ∈ Icc ((j : ℝ) * δ) ((j : ℝ) * δ + δ), ε < |f ω y - f ω ((j : ℝ) * δ)|} with hA
  set B : Set Ω := {ω | ∃ y, (N : ℝ) * δ ≤ |y| ∧ ε * |y| < |f ω y|} with hB
  have hsub : {ω | 2 * ε < dist (wdiv (f ω)) (proj δ N (incr δ N (f ω)))} ⊆ A ∪ B := by
    intro ω hω
    by_contra hcon
    rw [mem_union, not_or] at hcon
    refine absurd hω (not_lt.2 (dist_wdiv_proj_le_of_tail (hf.continuous ω) (hf.zero ω) hδ hε.le
      (fun j hj y hy => ?_) (fun y hy => ?_)))
    · by_contra hlt
      exact hcon.1 (mem_iUnion₂.2 ⟨j, hj, y, hy, not_le.1 hlt⟩)
    · by_contra hlt
      refine hcon.2 ⟨y, hy, lt_of_le_of_lt ?_ (not_le.1 hlt)⟩
      exact mul_le_mul_of_nonneg_left (by linarith) hε.le
  have hAb : P.real A ≤ 2 * C * ((N : ℝ) * δ) * δ / ε ^ 4 := by
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    refine (Finset.sum_le_sum fun (j : ℤ) _ => hF ((j : ℝ) * δ) δ ε hhδ hδ hε).trans_eq ?_
    rw [Finset.sum_const, Int.card_Ico, nsmul_eq_mul]
    have e : ((N : ℤ) - -(N : ℤ)).toNat = 2 * N := by omega
    rw [e]
    push_cast
    ring
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    (add_le_add hAb (measureReal_tail_le hf hC hF hε Rpos hhR)))

/-- The weighted function of a random path with sublinear growth is a random element. -/
theorem aestronglyMeasurable_wdiv [IsFiniteMeasure P] {f : Ω → ℝ → ℝ} (hf : IsRandomPath f)
    {C h : ℝ} (hC : 0 ≤ C) (hF : Fluct P f C h) :
    AEStronglyMeasurable (fun ω => wdiv (f ω)) P := by
  -- the function stopped at `±(m+1)`
  set c : ℕ → ℝ → ℝ := fun m x => max (-(m + 1 : ℝ)) (min (m + 1) x) with hc
  have cc : ∀ m, Continuous (c m) := fun m =>
    continuous_const.max (continuous_const.min continuous_id)
  have cle : ∀ (m : ℕ) (x : ℝ), |c m x| ≤ m + 1 := fun m x => abs_le.2 ⟨le_max_left _ _,
    max_le (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]) (min_le_left _ _)⟩
  have cid : ∀ (m : ℕ) (x : ℝ), |x| ≤ (m : ℝ) + 1 → c m x = x := by
    intro m x hx
    have := abs_le.1 hx
    simp only [hc, min_eq_right this.2, max_eq_right this.1]
  have hbound : ∀ ω (m : ℕ), ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |f ω (c m x)| ≤ M := by
    intro ω m
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := -(m + 1 : ℝ)) (b := m + 1)).exists_bound_of_continuousOn
      (hf.continuous ω).continuousOn
    refine ⟨max M 0, le_max_right _ _, fun x => ?_⟩
    exact (hM _ (abs_le.1 (cle m x))).trans (le_max_left _ _)
  have hstop : ∀ ω (m : ℕ) (x : ℝ), wdiv (fun y => f ω (c m y)) x = f ω (c m x) / (1 + |x|) := by
    intro ω m x
    obtain ⟨M, -, hM⟩ := hbound ω m
    exact wdiv_apply ((hf.continuous ω).comp (cc m))
      (fun y => (abs_div_weight_le _ _).trans (hM y)) x
  have mstop : ∀ m : ℕ, StronglyMeasurable fun ω => wdiv (fun y => f ω (c m y)) := by
    intro m
    set δ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hδ
    set N : ℕ → ℕ := fun n => (m + 1) * (n + 1) with hN
    refine stronglyMeasurable_of_tendsto atTop
      (f := fun n ω => proj (δ n) (N n) (incr (δ n) (N n) (f ω))) (fun n =>
      (continuous_proj _ _).comp_stronglyMeasurable
        (measurable_incr hf _ _).stronglyMeasurable) (tendsto_pi_nhds.2 fun ω => ?_)
    have δpos : ∀ n, 0 < δ n := fun n => by positivity
    have NR : ∀ n, (N n : ℝ) * δ n = m + 1 := by
      intro n
      have : (n : ℝ) + 1 ≠ 0 := by positivity
      simp only [hN, hδ]
      push_cast
      field_simp
    rw [Metric.tendsto_atTop]
    intro e he
    have uc := (isCompact_Icc (a := -(m + 1 : ℝ)) (b := m + 1)).uniformContinuousOn_of_continuous
      (hf.continuous ω).continuousOn
    obtain ⟨d, hd, huc⟩ := Metric.uniformContinuousOn_iff_le.1 uc (e / 4) (by linarith)
    obtain ⟨n₀, hn₀⟩ := exists_nat_one_div_lt hd
    refine ⟨n₀, fun n hn => ?_⟩
    have hδd : δ n ≤ d :=
      le_trans (Nat.one_div_le_one_div (α := ℝ) hn) hn₀.le
    -- the error for the stopped function, which has the same increments
    have hinc : incr (δ n) (N n) (f ω) = incr (δ n) (N n) (fun y => f ω (c m y)) := by
      funext j
      have hj := Finset.mem_Ico.1 j.2
      have h1 : -(N n : ℝ) ≤ (j.1 : ℝ) := by exact_mod_cast hj.1
      have h2 : (j.1 : ℝ) + 1 ≤ (N n : ℝ) := by exact_mod_cast hj.2
      have h3 := mul_le_mul_of_nonneg_right h1 (δpos n).le
      have h4 := mul_le_mul_of_nonneg_right h2 (δpos n).le
      rw [neg_mul, NR] at h3
      rw [NR] at h4
      have h5 : (j.1 : ℝ) * δ n ≤ ((j.1 : ℝ) + 1) * δ n :=
        mul_le_mul_of_nonneg_right (by linarith) (δpos n).le
      unfold incr
      change _ = f ω (c m (((j.1 : ℝ) + 1) * δ n)) - f ω (c m ((j.1 : ℝ) * δ n))
      rw [cid m (((j.1 : ℝ) + 1) * δ n) (abs_le.2 ⟨by linarith, h4⟩),
        cid m ((j.1 : ℝ) * δ n) (abs_le.2 ⟨h3, by linarith⟩)]
    have hz : f ω (c m 0) = 0 := by
      rw [cid m 0 (by rw [abs_zero]; positivity), hf.zero]
    have key : dist (wdiv fun y => f ω (c m y))
        (proj (δ n) (N n) (incr (δ n) (N n) fun y => f ω (c m y))) ≤ 2 * (e / 4) := by
      refine dist_wdiv_proj_le (f := fun y => f ω (c m y)) ((hf.continuous ω).comp (cc m)) hz
        (δpos n) (by linarith) (fun j hj y hy => ?_) ?_ (fun x z hz hzx hxz => ?_)
      · have hj' := Finset.mem_Ico.1 hj
        have h1 : -(N n : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj'.1
        have h2 : (j : ℝ) + 1 ≤ (N n : ℝ) := by exact_mod_cast hj'.2
        have h3 := mul_le_mul_of_nonneg_right h1 (δpos n).le
        have h4 := mul_le_mul_of_nonneg_right h2 (δpos n).le
        rw [neg_mul, NR] at h3
        rw [NR, add_mul, one_mul] at h4
        have hjmem : (j : ℝ) * δ n ∈ Icc (-(m + 1 : ℝ)) (m + 1) :=
          ⟨h3, by linarith [δpos n]⟩
        have hymem : y ∈ Icc (-(m + 1 : ℝ)) (m + 1) :=
          ⟨h3.trans hy.1, hy.2.trans h4⟩
        rw [cid m y (abs_le.2 hymem), cid m _ (abs_le.2 hjmem)]
        refine huc y hymem _ hjmem ?_
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hy.1)]
        linarith [hy.2]
      · obtain ⟨M, hM0, hM⟩ := hbound ω m
        exact ⟨M, fun x => (abs_div_weight_le _ _).trans (hM x)⟩
      · rw [NR] at hz
        have ecm : c m x = c m z := by
          have hm0 : (0 : ℝ) ≤ m + 1 := by positivity
          rcases (abs_eq hm0).1 hz with h | h
          · subst h
            have hx0 : 0 ≤ x := nonneg_of_mul_nonneg_left hxz (by positivity)
            rw [abs_of_nonneg hm0, abs_of_nonneg hx0] at hzx
            rw [cid m (m + 1) (abs_of_nonneg hm0).le]
            simp only [hc, min_eq_left hzx]
            exact max_eq_right (by linarith)
          · subst h
            have hx0 : x ≤ 0 := by
              by_contra hx0
              have := mul_neg_of_pos_of_neg (not_le.1 hx0)
                (show -(m + 1 : ℝ) < 0 by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
              linarith
            rw [abs_neg, abs_of_nonneg hm0, abs_of_nonpos hx0] at hzx
            rw [cid m (-(m + 1)) (by rw [abs_neg, abs_of_nonneg hm0])]
            simp only [hc]
            exact max_eq_left ((min_le_right _ _).trans (by linarith))
        rw [ecm, sub_self, abs_zero]
        have : (0 : ℝ) ≤ 2 * (e / 4) := by linarith
        positivity
    rw [hinc, dist_comm]
    exact lt_of_le_of_lt key (by linarith)
  -- the stopped functions converge if the function is small compared with `|x|` far out
  have hae : ∀ᵐ ω ∂P, ∀ k : ℕ, ∃ R : ℝ, 0 < R ∧
      ∀ y, R ≤ |y| → |f ω y| ≤ 1 / (k + 1) * |y| := by
    rw [ae_all_iff]
    intro k
    set η : ℝ := 1 / (k + 1) with hη
    have ηpos : 0 < η := by positivity
    rw [ae_iff]
    refine (measureReal_eq_zero_iff (measure_ne_top P _)).1 (le_antisymm ?_ measureReal_nonneg)
    have hlim : Tendsto (fun R : ℝ => 200 * C / (η ^ 4 * R ^ 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop two_ne_zero).const_mul_atTop (by positivity))
    refine ge_of_tendsto hlim ?_
    filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop h] with R hR hhR
    refine le_trans (measureReal_mono fun ω hω => ?_) (measureReal_tail_le hf hC hF ηpos hR hhR)
    by_contra hcon
    refine hω ⟨R, hR, fun y hy => ?_⟩
    by_contra hlt
    exact hcon ⟨y, hy, not_le.1 hlt⟩
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun m ω => wdiv fun y => f ω (c m y))
    (fun m => (mstop m).aestronglyMeasurable) ?_
  filter_upwards [hae] with ω hω
  rw [Metric.tendsto_atTop]
  intro e' he'
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show (0 : ℝ) < e' / 4 by linarith)
  obtain ⟨R, hR, hsm⟩ := hω k
  set η : ℝ := 1 / (k + 1) with hη
  have ηpos : 0 < η := by positivity
  have htail : ∀ y, R ≤ |y| → |f ω y| ≤ η * (1 + |y|) := fun y hy =>
    (hsm y hy).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) ηpos.le)
  obtain ⟨C₀, hC₀⟩ := exists_weight_bound (hf.continuous ω) htail
  refine ⟨⌈R⌉₊, fun m hm => ?_⟩
  have hRm : R ≤ (m : ℝ) + 1 :=
    (Nat.le_ceil R).trans (le_trans (by exact_mod_cast hm) (le_add_of_nonneg_right zero_le_one))
  refine lt_of_le_of_lt ((BoundedContinuousFunction.dist_le (C := 2 * η) (by positivity)).2
    fun x => ?_) (by linarith)
  rw [hstop, wdiv_apply (hf.continuous ω) hC₀, Real.dist_eq, ← sub_div]
  have w : (0 : ℝ) < 1 + |x| := by positivity
  rw [abs_div, abs_of_pos w, div_le_iff₀ w]
  rcases le_or_gt |x| ((m : ℝ) + 1) with h1 | h1
  · rw [cid m x h1, sub_self, abs_zero]
    positivity
  · have hc1 : |c m x| = m + 1 := by
      have hm0 : (0 : ℝ) ≤ m + 1 := by positivity
      rcases lt_abs.1 h1 with h2 | h2
      · have : c m x = m + 1 := by
          simp only [hc, min_eq_left h2.le]
          exact max_eq_right (by linarith)
        rw [this, abs_of_nonneg hm0]
      · have : c m x = -(m + 1 : ℝ) := by
          simp only [hc]
          exact max_eq_left ((min_le_right _ _).trans (by linarith))
        rw [this, abs_neg, abs_of_nonneg hm0]
    have a1 := htail (c m x) (hc1 ▸ hRm)
    have a2 := htail x (hRm.trans h1.le)
    have a3 : η * (1 + |c m x|) ≤ η * (1 + |x|) :=
      mul_le_mul_of_nonneg_left (by linarith) ηpos.le
    have := abs_sub (f ω (c m x)) (f ω x)
    linarith

/-- **Convergence in law in the weighted norm.** -/
theorem convLaw_wdiv {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] [IsProbabilityMeasure P]
    [IsProbabilityMeasure P'] {f : ι → Ω → ℝ → ℝ} {g : Ω' → ℝ → ℝ} {h : ι → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hf : ∀ i, IsRandomPath (f i)) (hg : IsRandomPath g)
    (hFf : ∀ i, Fluct P (f i) C (h i)) (hFg : Fluct P' g C 0) (hh : Tendsto h l (𝓝 0))
    (hfdd : ∀ δ : ℝ, 0 < δ → ∀ N : ℕ, ConvLaw l (fun i ω => incr δ N (f i ω)) P
      (fun ω => incr δ N (g ω)) P') :
    ConvLaw l (fun i ω => wdiv (f i ω)) P (fun ω => wdiv (g ω)) P' := by
  refine convLaw_of_approx (fun i => aestronglyMeasurable_wdiv (hf i) hC (hFf i))
    (aestronglyMeasurable_wdiv hg hC hFg) fun ε hε => ?_
  set e := ε / 2 with he
  have epos : 0 < e := by positivity
  have hlim1 : Tendsto (fun R : ℝ => 200 * C / (e ^ 4 * R ^ 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).const_mul_atTop (by positivity))
  obtain ⟨R, hR1, hRpos⟩ :=
    ((hlim1.eventually_le_const (u := ε / 2) (by positivity)).and (eventually_gt_atTop 0)).exists
  have hlim2 : Tendsto (fun N : ℕ => 2 * C * R * (R / N) / e ^ 4) atTop (𝓝 0) := by
    have := ((tendsto_const_div_atTop_nhds_zero_nat R).const_mul (2 * C * R)).div_const (e ^ 4)
    simpa using this
  obtain ⟨N, hN1, hN⟩ :=
    ((hlim2.eventually_le_const (u := ε / 2) (by positivity)).and (eventually_ge_atTop 1)).exists
  have Npos : (0 : ℝ) < N := by exact_mod_cast (hN : 0 < N)
  set δ := R / N with hδ
  have δpos : 0 < δ := div_pos hRpos Npos
  have NR : (N : ℝ) * δ = R := by
    rw [hδ]
    field_simp
  have hee : 2 * e = ε := by rw [he]; ring
  refine ⟨fun i ω => proj δ N (incr δ N (f i ω)), fun ω => proj δ N (incr δ N (g ω)),
    fun i => ((continuous_proj _ _).comp_stronglyMeasurable
      (measurable_incr (hf i) _ _).stronglyMeasurable).aestronglyMeasurable,
    ((continuous_proj _ _).comp_stronglyMeasurable
      (measurable_incr hg _ _).stronglyMeasurable).aestronglyMeasurable, ?_, ?_, ?_⟩
  · intro F
    exact hfdd δ δpos N (F.compContinuous ⟨proj δ N, continuous_proj δ N⟩)
  · filter_upwards [hh.eventually_le_const δpos] with i hi
    have := measureReal_dist_proj_le (hf i) (N := N) hC (hFf i) epos δpos hN hi
    rw [hee, NR] at this
    exact this.trans (by linarith)
  · have := measureReal_dist_proj_le hg (N := N) hC hFg epos δpos hN δpos.le
    rw [hee, NR] at this
    exact this.trans (by linarith)

end FiniteRangeExclusion.Donsker
