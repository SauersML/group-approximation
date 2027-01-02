/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Rings.Rising

/-!
# The start as a continuous function

A front has heights at the integers only.  It is extended to the real line with Lipschitz constant
`1` and then rescaled; this is `curve ρ h`.

`Controlled A δ` is the set of continuous functions with a bound for the growth and a modulus of
continuity on every bounded interval.  It is compact for uniform convergence on bounded intervals,
by the theorem of Arzelà and Ascoli.
-/

@[expose] public section


set_option autoImplicit false

open Filter Set Topology
open scoped NNReal

namespace FiniteRangeExclusion.Growth.Law

/-! ### The curve of a front -/

lemma abs_height_sub_le (h : Front) (x y : ℤ) : |h x - h y| ≤ |x - y| := by
  rcases le_total y x with hxy | hxy
  · obtain ⟨r, rfl⟩ : ∃ r : ℕ, x = y + r := ⟨(x - y).toNat, by omega⟩
    have h1 := h.step_bound y r
    rw [add_sub_cancel_left, abs_of_nonneg (Int.natCast_nonneg r)]
    exact abs_le.2 ⟨by omega, by omega⟩
  · obtain ⟨r, rfl⟩ : ∃ r : ℕ, y = x + r := ⟨(y - x).toNat, by omega⟩
    have h1 := h.step_bound x r
    rw [sub_add_cancel_left, abs_neg, abs_of_nonneg (Int.natCast_nonneg r)]
    exact abs_le.2 ⟨by omega, by omega⟩

lemma exists_extension (h : Front) :
    ∃ g : ℝ → ℝ, LipschitzWith 1 g ∧ ∀ x : ℤ, g x = h x := by
  have h1 : LipschitzOnWith 1 (fun t : ℝ ↦ (h ⌊t⌋ : ℝ)) (range ((↑) : ℤ → ℝ)) := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, Int.floor_intCast, Int.floor_intCast]
    exact_mod_cast abs_height_sub_le h x y
  obtain ⟨g, hg, e⟩ := h1.extend_real
  refine ⟨g, hg, fun x ↦ ?_⟩
  have h2 := e (mem_range_self x)
  rw [← h2]
  exact congrArg (fun z : ℤ ↦ (h z : ℝ)) (Int.floor_intCast x)

/-- The front, extended to the real line. -/
noncomputable def extension (h : Front) : ℝ → ℝ :=
  (exists_extension h).choose

lemma extension_lipschitz (h : Front) : LipschitzWith 1 (extension h) :=
  (exists_extension h).choose_spec.1

lemma extension_int (h : Front) (x : ℤ) : extension h x = h x :=
  (exists_extension h).choose_spec.2 x

lemma abs_extension_sub_le (h : Front) (s t : ℝ) : |extension h s - extension h t| ≤ |s - t| := by
  have h1 := (extension_lipschitz h).dist_le_mul s t
  rwa [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at h1

lemma abs_extension_sub_floor (h : Front) (t : ℝ) : |extension h t - h ⌊t⌋| ≤ 1 := by
  rw [← extension_int]
  refine (abs_extension_sub_le h t _).trans (abs_le.2 ⟨?_, ?_⟩)
  · linarith [Int.floor_le t]
  · linarith [Int.lt_floor_add_one t]

/-- The rescaled front, as a continuous function.  The sign and the factor `2` are those of the
scaling in which the limit of the exclusion process is stated. -/
noncomputable def curve (ρ : ℝ) (h : Front) : C(ℝ, ℝ) where
  toFun x := -(extension h (2 * x * ρ ^ 2) / ρ)
  continuous_toFun := by
    have h1 := (extension_lipschitz h).continuous
    fun_prop

lemma curve_apply (ρ : ℝ) (h : Front) (x : ℝ) :
    curve ρ h x = -(extension h (2 * x * ρ ^ 2) / ρ) :=
  rfl

/-! ### Compact sets of continuous functions -/

/-- Growth at most linear with the constant `A`, and on `[-k, k]` the function moves by at most
`1 / (k + 1)` within the distance `δ k`. -/
def Controlled (A : ℝ) (δ : ℕ → ℝ) : Set C(ℝ, ℝ) :=
  {f | (∀ x, |f x| ≤ A * (1 + |x|)) ∧
    ∀ (k : ℕ) (x y : ℝ), |x| ≤ k → |y| ≤ k → |x - y| ≤ δ k → |f x - f y| ≤ 1 / (k + 1)}

/-- The same conditions for functions that are not known to be continuous. -/
def ControlledFun (A : ℝ) (δ : ℕ → ℝ) : Set (ℝ → ℝ) :=
  {f | (∀ x, |f x| ≤ A * (1 + |x|)) ∧
    ∀ (k : ℕ) (x y : ℝ), |x| ≤ k → |y| ≤ k → |x - y| ≤ δ k → |f x - f y| ≤ 1 / (k + 1)}

lemma exists_near_of_controlled {A : ℝ} {δ : ℕ → ℝ} (hδ : ∀ k, 0 < δ k) (x₀ : ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ r > 0, ∀ x, dist x x₀ < r → ∀ f ∈ ControlledFun A δ, dist (f x₀) (f x) < ε := by
  obtain ⟨k₁, h1⟩ := exists_nat_ge (|x₀| + 1)
  obtain ⟨k₂, h2⟩ := exists_nat_one_div_lt hε
  refine ⟨min 1 (δ (max k₁ k₂)), lt_min one_pos (hδ _), fun x hx f hf ↦ ?_⟩
  rw [Real.dist_eq] at hx ⊢
  have h3 : (k₁ : ℝ) ≤ (max k₁ k₂ : ℕ) := by exact_mod_cast le_max_left k₁ k₂
  have h4 : (k₂ : ℝ) ≤ (max k₁ k₂ : ℕ) := by exact_mod_cast le_max_right k₁ k₂
  have h5 : |x| ≤ |x₀| + 1 := by
    have h6 := abs_add_le (x - x₀) x₀
    rw [sub_add_cancel] at h6
    linarith [hx.le.trans (min_le_left _ _)]
  refine (hf.2 (max k₁ k₂) x₀ x (by linarith) (by linarith) ?_).trans_lt
    ((one_div_le_one_div_of_le (by positivity) (by linarith)).trans_lt h2)
  rw [abs_sub_comm]
  exact hx.le.trans (min_le_right _ _)

lemma isCompact_controlledFun (A : ℝ) (δ : ℕ → ℝ) : IsCompact (ControlledFun A δ) := by
  have h1 : IsCompact (pi univ fun x : ℝ ↦ Icc (-(A * (1 + |x|))) (A * (1 + |x|))) :=
    isCompact_univ_pi fun x ↦ isCompact_Icc
  refine h1.of_isClosed_subset ?_ fun f hf x _ ↦ abs_le.1 (hf.1 x)
  have e : ControlledFun A δ = (⋂ x : ℝ, {f : ℝ → ℝ | |f x| ≤ A * (1 + |x|)}) ∩
      ⋂ (k : ℕ) (x : ℝ) (y : ℝ) (_ : |x| ≤ k) (_ : |y| ≤ k) (_ : |x - y| ≤ δ k),
        {f : ℝ → ℝ | |f x - f y| ≤ 1 / (k + 1)} := by
    ext f
    simp only [ControlledFun, mem_setOf_eq, mem_inter_iff, mem_iInter]
  rw [e]
  refine (isClosed_iInter fun x ↦ ?_).inter (isClosed_iInter fun k ↦ isClosed_iInter fun x ↦
    isClosed_iInter fun y ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
      isClosed_iInter fun _ ↦ ?_)
  · exact isClosed_le (continuous_apply x).abs continuous_const
  · exact isClosed_le ((continuous_apply x).sub (continuous_apply y)).abs continuous_const

/-- **The controlled functions form a compact set**, by the theorem of Arzelà and Ascoli. -/
lemma isCompact_controlled (A : ℝ) {δ : ℕ → ℝ} (hδ : ∀ k, 0 < δ k) :
    IsCompact (Controlled A δ) := by
  refine ArzelaAscoli.isCompact_of_equicontinuous _ ?_ fun x₀ ↦ ?_
  · have e : ContinuousMap.toFun '' Controlled A δ = ControlledFun A δ := by
      refine Subset.antisymm ?_ fun f hf ↦ ?_
      · rintro _ ⟨f, hf, rfl⟩
        exact hf
      · have hc : Continuous f := by
          refine continuous_iff_continuousAt.2 fun x₀ ↦ Metric.continuousAt_iff.2 fun ε hε ↦ ?_
          obtain ⟨r, hr, h⟩ := exists_near_of_controlled (A := A) hδ x₀ hε
          refine ⟨r, hr, fun {x} hx ↦ ?_⟩
          rw [dist_comm]
          exact h x hx f hf
        exact ⟨⟨f, hc⟩, hf, rfl⟩
    rw [e]
    exact isCompact_controlledFun A δ
  · refine Metric.equicontinuousAt_iff.2 fun ε hε ↦ ?_
    obtain ⟨r, hr, h⟩ := exists_near_of_controlled (A := A) hδ x₀ hε
    exact ⟨r, hr, fun x hx f ↦ h x hx _ f.2⟩

end FiniteRangeExclusion.Growth.Law
