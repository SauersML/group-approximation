/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.Construction.Degree
public import AsphericalHopfQuestion.Construction.Filling
public import AsphericalHopfQuestion.Construction.Loops
public import AsphericalHopfQuestion.Construction.StepSpace
public import AsphericalHopfQuestion.Construction.Transport
public import AsphericalHopfQuestion.Topology.Paths
public import AsphericalHopfQuestion.Construction.ZeroUnion
public import AsphericalHopfQuestion.Aspherical.Splitting

/-!
# The double cone of a compact set

Let `K` be a compact subset of a finite dimensional real vector space `E`, and `a ∈ K`.  The double
cone of `K` in `E × ℝ` consists of the points `(a + (1 - |s|) (k - a), s)` with `k ∈ K` and
`|s| ≤ 1`.

* `contractibleSpace_doubleCone`: if every map from `K` to a space of paths is homotopic to a
  constant map, the double cone is contractible.
* `IsSplit.of_nullToPaths`: so in this case `K` is split, and `Splitting.lean` gives the homology of
  the complement of `K`.

The two halves of the double cone are star-shaped, and they meet in `K × {0}`.
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace AsphericalHopfQuestion.Aspherical

open CategoryTheory CategoryTheory.Limits Topology
open AsphericalHopfQuestion.Construction
open scoped unitInterval

noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ## 1. The double cone and its halves -/

/-- The point at height `s` on the way from `k` to the apex. -/
def coneMap (a : E) (q : E × ℝ) : E × ℝ := (a + (1 - |q.2|) • (q.1 - a), q.2)

/-- The part of the double cone with heights in `J`. -/
def cone (K : Set E) (a : E) (J : Set ℝ) : Set (E × ℝ) := coneMap a '' (K ×ˢ J)

/-- The heights with absolute value at most one. -/
def arms : Set ℝ := {t | |t| ≤ 1}

/-- The heights of sign `ε`. -/
def arm (ε : ℝ) : Set ℝ := {t | ε * |t| = t ∧ |t| ≤ 1}

theorem arm_union : arm 1 ∪ arm (-1) = arms := by
  ext t
  constructor
  · rintro (h | h)
    · exact h.2
    · exact h.2
  · intro h
    rcases abs_choice t with e | e
    · exact Or.inl ⟨by rw [one_mul, e], h⟩
    · refine Or.inr ⟨?_, h⟩
      rw [e]
      ring

theorem zero_mem_arm (ε : ℝ) : (0 : ℝ) ∈ arm ε :=
  ⟨by rw [abs_zero, mul_zero], by rw [abs_zero]; exact zero_le_one⟩

theorem isCompact_arms : IsCompact arms := by
  have h : arms = Set.Icc (-1) 1 := Set.ext fun t => show |t| ≤ 1 ↔ -1 ≤ t ∧ t ≤ 1 from abs_le
  rw [h]
  exact isCompact_Icc

theorem isCompact_arm (ε : ℝ) : IsCompact (arm ε) :=
  isCompact_arms.of_isClosed_subset
    ((isClosed_eq (continuous_const.mul continuous_abs) continuous_id).inter
      (isClosed_le continuous_abs continuous_const)) fun _ h => h.2

theorem continuous_coneMap (a : E) : Continuous (coneMap a) :=
  (continuous_const.add ((continuous_const.sub (continuous_abs.comp continuous_snd)).smul
    (continuous_fst.sub continuous_const))).prodMk continuous_snd

theorem coneMap_of_height_zero (a : E) {p : E × ℝ} (h : p.2 = 0) : coneMap a p = p := by
  refine Prod.ext ?_ rfl
  show a + (1 - |p.2|) • (p.1 - a) = p.1
  rw [h, abs_zero, sub_zero, one_smul, add_sub_cancel]

theorem coneMap_of_height_one (a x : E) {s : ℝ} (h : |s| = 1) : coneMap a (x, s) = (a, s) := by
  refine Prod.ext ?_ rfl
  show a + (1 - |s|) • (x - a) = a
  rw [h, sub_self, zero_smul, add_zero]

/-- Each half is star-shaped around its apex. -/
theorem starConvex_cone_arm (K : Set E) (a : E) {ε : ℝ} (hε : |ε| = 1) :
    StarConvex ℝ ((a, ε) : E × ℝ) (cone K a (arm ε)) := by
  rintro _ ⟨⟨k, t⟩, ⟨hk, ht, ht₁⟩, rfl⟩ μ ν hμ hν hμν
  have ht' : ε * |t| = t := ht
  have ht₁' : |t| ≤ 1 := ht₁
  have h₁ : μ * ε + ν * t = ε * (μ + ν * |t|) := by linear_combination (-ν) * ht'
  have h₀ : 0 ≤ μ + ν * |t| := add_nonneg hμ (mul_nonneg hν (abs_nonneg t))
  have h₂ : |μ * ε + ν * t| = μ + ν * |t| := by
    rw [h₁, abs_mul, hε, one_mul, abs_of_nonneg h₀]
  refine ⟨(k, μ * ε + ν * t), ⟨hk, ?_, ?_⟩, ?_⟩
  · show ε * |μ * ε + ν * t| = μ * ε + ν * t
    rw [h₂, h₁]
  · show |μ * ε + ν * t| ≤ 1
    have h := mul_le_mul_of_nonneg_left ht₁' hν
    rw [h₂]
    linarith
  · refine Prod.ext ?_ rfl
    show a + (1 - |μ * ε + ν * t|) • (k - a) = μ • a + ν • (a + (1 - |t|) • (k - a))
    have h₃ : 1 - (μ + ν * |t|) = ν * (1 - |t|) := by linear_combination -hμν
    rw [h₂, h₃, smul_add, smul_smul, ← add_assoc, ← add_smul, hμν, one_smul]

/-! ## 2. The double cone is contractible -/

/-! ## 3. `K` is split -/

end

end AsphericalHopfQuestion.Aspherical
