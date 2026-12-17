/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.BundleInvariance
public import K1Injectivity.CharClass.BundlePairs

/-! # Complex vector bundles in the projection model, XI: the flag bundle -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

namespace K1Injectivity
namespace CharClass

open scoped Matrix
open K1Injectivity.STW59

namespace Bundle

/-! ### The flag bundle -/

section Flag

variable {X : Type} [TopologicalSpace X] {ι : Type} [Fintype ι]

/-- **The `n`-th stage of the flag bundle**: a point of the base together with
an orthogonal `n`-tuple of lines in its fibre. -/
def flagSet (p : Bundle X ι) (n : ℕ) : Set (X × (ℕ → Matrix ι ι ℂ)) :=
  {w | (∀ k, k < n → w.2 k ∈ projFibreSet (p w.1))
     ∧ (∀ k l, k < n → l < n → k ≠ l → w.2 k * w.2 l = 0)
     ∧ (∀ k, n ≤ k → w.2 k = 0)}

/-- The `n`-th stage of the flag bundle as a space. -/
abbrev Flag (p : Bundle X ι) (n : ℕ) : Type := ↥(flagSet p n)

/-- The projection of the flag bundle to the base. -/
def flagProj (p : Bundle X ι) (n : ℕ) : C(Flag p n, X) :=
  ⟨fun w => (w : X × (ℕ → Matrix ι ι ℂ)).1, continuous_fst.comp continuous_subtypeVal⟩

@[simp]
theorem flagProj_apply (p : Bundle X ι) (n : ℕ) (w : Flag p n) :
    flagProj p n w = (w : X × (ℕ → Matrix ι ι ℂ)).1 := rfl

/-- **The `k`-th tautological line of the flag bundle.**  It is a rank-one
projection-valued map by construction: the point *is* its tuple of lines. -/
def flagLine (p : Bundle X ι) (n k : ℕ) : Bundle (Flag p n) ι where
  toFun w := (w : X × (ℕ → Matrix ι ι ℂ)).2 k
  continuous_toFun :=
    ((continuous_apply k).comp continuous_snd).comp continuous_subtypeVal
  isStarProjection_toFun w := by
    by_cases h : k < n
    · exact isStarProjection_matrix_iff.mpr ⟨(w.2.1 k h).1, (w.2.1 k h).2.1⟩
    · rw [w.2.2.2 k (not_lt.mp h)]
      exact IsStarProjection.zero _

@[simp]
theorem flagLine_apply (p : Bundle X ι) (n k : ℕ) (w : Flag p n) :
    flagLine p n k w = (w : X × (ℕ → Matrix ι ι ℂ)).2 k := rfl

theorem trace_flagLine (p : Bundle X ι) {n k : ℕ} (hk : k < n) (w : Flag p n) :
    (flagLine p n k w).trace = 1 := (w.2.1 k hk).2.2.1

theorem flagLine_mul_flagLine (p : Bundle X ι) {n k l : ℕ} (hk : k < n) (hl : l < n)
    (hkl : k ≠ l) (w : Flag p n) : flagLine p n k w * flagLine p n l w = 0 :=
  w.2.2.1 k l hk hl hkl

/-- Each line sits inside the pullback of `p`. -/
theorem comap_mul_flagLine (p : Bundle X ι) {n k : ℕ} (hk : k < n) (w : Flag p n) :
    comap (flagProj p n) p w * flagLine p n k w = flagLine p n k w := (w.2.1 k hk).2.2.2

theorem flagLine_mul_comap (p : Bundle X ι) {n k : ℕ} (hk : k < n) (w : Flag p n) :
    flagLine p n k w * comap (flagProj p n) p w = flagLine p n k w := by
  show (w : X × (ℕ → Matrix ι ι ℂ)).2 k * p (w : X × (ℕ → Matrix ι ι ℂ)).1
      = (w : X × (ℕ → Matrix ι ι ℂ)).2 k
  have h := congrArg Matrix.conjTranspose (w.2.1 k hk).2.2.2
  rwa [Matrix.conjTranspose_mul, (w.2.1 k hk).1, p.conjTranspose_eq] at h

/-- The forgetful map of the tower, `Fl_{n+1}(p) → Fl_n(p)`: drop the last
line. -/
def flagForget (p : Bundle X ι) (n : ℕ) : C(Flag p (n + 1), Flag p n) where
  toFun w := ⟨((w : X × (ℕ → Matrix ι ι ℂ)).1,
      fun k => if k < n then (w : X × (ℕ → Matrix ι ι ℂ)).2 k else 0), by
    refine ⟨?_, ?_, ?_⟩
    · intro k hk
      simp only [ite_eq_left hk]
      exact w.2.1 k (Nat.lt_succ_of_lt hk)
    · intro k l hk hl hkl
      simp only [ite_eq_left hk, ite_eq_left hl]
      exact w.2.2.1 k l (Nat.lt_succ_of_lt hk) (Nat.lt_succ_of_lt hl) hkl
    · intro k hk
      simp only [ite_eq_right (Nat.not_lt.mpr hk)]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine (continuous_fst.comp continuous_subtypeVal).prodMk (continuous_pi fun k => ?_)
    by_cases h : k < n
    · simp only [ite_eq_left h]
      exact ((continuous_apply k).comp continuous_snd).comp continuous_subtypeVal
    · simp only [ite_eq_right h]
      exact continuous_const

/-! ### The decomposition at the top stage -/

theorem flagSum_mul_flagLine (p : Bundle X ι) (n : ℕ) (w : Flag p n) {k : ℕ}
    (hk : k ∈ Finset.range n) :
    (∑ l ∈ Finset.range n, flagLine p n l w) * flagLine p n k w = flagLine p n k w := by
  rw [Finset.sum_mul, Finset.sum_eq_single k]
  · exact (flagLine p n k).mul_self w
  · intro l hl hlk
    exact flagLine_mul_flagLine p (Finset.mem_range.mp hl) (Finset.mem_range.mp hk) hlk w
  · intro h
    exact absurd hk h

theorem flagSum_isStarProjection (p : Bundle X ι) (n : ℕ) (w : Flag p n) :
    IsStarProjection (∑ l ∈ Finset.range n, flagLine p n l w) := by
  refine isStarProjection_matrix_iff.mpr ⟨?_, ?_⟩
  · rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    exact (w.2.1 l (Finset.mem_range.mp hl)).1
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    exact flagSum_mul_flagLine p n w hl

theorem trace_flagSum (p : Bundle X ι) (n : ℕ) (w : Flag p n) :
    (∑ l ∈ Finset.range n, flagLine p n l w).trace = (n : ℂ) := by
  rw [Matrix.trace_sum]
  rw [Finset.sum_congr rfl fun l hl => trace_flagLine p (Finset.mem_range.mp hl) w]
  simp

theorem p_mul_flagSum (p : Bundle X ι) (n : ℕ) (w : Flag p n) :
    comap (flagProj p n) p w * (∑ l ∈ Finset.range n, flagLine p n l w)
      = ∑ l ∈ Finset.range n, flagLine p n l w := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  exact comap_mul_flagLine p (Finset.mem_range.mp hl) w

theorem flagSum_mul_p (p : Bundle X ι) (n : ℕ) (w : Flag p n) :
    (∑ l ∈ Finset.range n, flagLine p n l w) * comap (flagProj p n) p w
      = ∑ l ∈ Finset.range n, flagLine p n l w := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun l hl => ?_
  exact flagLine_mul_comap p (Finset.mem_range.mp hl) w

/-- **The splitting principle, geometric half.**  On the top stage of the flag
bundle the pullback of `p` is the sum of the `r` tautological lines, which are
pairwise orthogonal rank-one projections.  This is the equality of
projection-valued maps that Whitney's formula and the parity computation
consume. -/
theorem flag_decomposition (p : Bundle X ι) (r : ℕ) (hr : ∀ x, (p x).trace = (r : ℂ))
    (w : Flag p r) :
    comap (flagProj p r) p w = ∑ l ∈ Finset.range r, flagLine p r l w := by
  have hsub : IsStarProjection
      (comap (flagProj p r) p w - ∑ l ∈ Finset.range r, flagLine p r l w) :=
    isStarProjection_sub ((comap (flagProj p r) p).isStarProjection w)
      (flagSum_isStarProjection p r w) (p_mul_flagSum p r w) (flagSum_mul_p p r w)
  have htr : (comap (flagProj p r) p w - ∑ l ∈ Finset.range r, flagLine p r l w).trace = 0 := by
    rw [Matrix.trace_sub, trace_flagSum]
    show (p (flagProj p r w)).trace - (r : ℂ) = 0
    rw [hr]
    ring
  exact sub_eq_zero.mp (proj_eq_zero_of_trace_eq_zero hsub htr)

end Flag

end Bundle

end CharClass
end K1Injectivity
