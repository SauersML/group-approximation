/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import RankOneMERigidity.Whitney.Lattice

/-!
# The integrals of a closed form are a cocycle
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

@[expose] public section

open ContinuousAlternatingMap Finset
open scoped ContDiff

namespace RankOneMERigidity.Lib.Whitney.Cover

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Γ : Type*} [Group Γ] [MulAction Γ E] (c : Cover Γ E)

/-- The derivative of the iterated cones of a closed form. -/
theorem D_cones {a : Graded E} (ha : Smooth a) (hcl : Whitney.D a = 0) (m : ℕ)
    (x : Fin (m + 1) → Γ) :
    Whitney.D (c.cones a (m + 1) x) =
      (∑ j : Fin (m + 1), (-1 : ℝ) ^ (j : ℕ) • c.cones a m (x ∘ j.succAbove)) -
        Whitney.C (c.diffeo (x 0)) (c.cones a m (Fin.tail x)) := by
  have h := D_P c.diffeo (List.ofFn x) ha
  rw [hcl, P_zero, smul_zero', add_zero, List.length_ofFn] at h
  have e : vertexTerm c.diffeo (List.ofFn x) a =
      Whitney.C (c.diffeo (x 0)) (c.cones a m (Fin.tail x)) := by
    rw [List.ofFn_succ]
    rfl
  rw [e, ← Fin.sum_univ_eq_sum_range
    (fun j => (-1 : ℝ) ^ j • P c.diffeo ((List.ofFn x).eraseIdx j) a)] at h
  simp only [eraseIdx_ofFn] at h
  exact h

/-- **The integrals of a closed form of degree `k + 1` are a cocycle.** -/
theorem integrals_cocycle {a : Graded E} (ha : Smooth a) (hcl : Whitney.D a = 0) (k : ℕ)
    (htop : a (k + 2) = 0) (w : Fin (k + 3) → Γ) :
    ∑ j : Fin (k + 3), (-1 : ℂ) ^ (j : ℕ) * c.integrals a (k + 1) (w ∘ j.succAbove) = 0 := by
  set u : Fin (k + 2) → Γ := Fin.tail w with hu
  -- the cone over `k + 2` vertices has no part of degree zero in positive degree
  have hz : Whitney.D (c.cones a (k + 2) u) 0 = 0 := rfl
  rw [c.D_cones ha hcl (k + 1) u] at hz
  have h0 := congrArg (fun F : Field E 0 => F (w 0 • (0 : E)) 0) hz
  have h1 : ∑ j : Fin (k + 2), (-1 : ℂ) ^ (j : ℕ) *
      c.cones a (k + 1) (u ∘ j.succAbove) 0 (w 0 • (0 : E)) 0 =
        c.cones a (k + 1) (Fin.tail u) 0 (u 0 • (0 : E)) 0 := by
    have h2 : (∑ j : Fin (k + 2), (-1 : ℂ) ^ (j : ℕ) *
        c.cones a (k + 1) (u ∘ j.succAbove) 0 (w 0 • (0 : E)) 0) -
          c.cones a (k + 1) (Fin.tail u) 0 (u 0 • (0 : E)) 0 = 0 := by
      simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply,
        ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.sum_apply,
        ContinuousAlternatingMap.smul_apply, Complex.real_smul, Complex.ofReal_pow,
        Complex.ofReal_neg, Complex.ofReal_one] at h0
      exact h0
    exact sub_eq_zero.1 h2
  have face0 : c.integrals a (k + 1) (w ∘ (0 : Fin (k + 3)).succAbove) =
      c.cones a (k + 1) (Fin.tail u) 0 (u 0 • (0 : E)) 0 := by
    have e : w ∘ (0 : Fin (k + 3)).succAbove = u := by
      funext i
      simp [hu, Fin.tail]
    rw [e]
    rfl
  have face : ∀ j : Fin (k + 2), c.integrals a (k + 1) (w ∘ j.succ.succAbove) =
      c.cones a (k + 1) (u ∘ j.succAbove) 0 (w 0 • (0 : E)) 0 := by
    intro j
    have e1 : (w ∘ j.succ.succAbove) 0 = w 0 := by simp
    have e2 : Fin.tail (w ∘ j.succ.succAbove) = u ∘ j.succAbove := by
      funext i
      simp [hu, Fin.tail]
    unfold integrals
    rw [e1, e2]
  rw [Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_mul, face0, ← h1]
  simp only [face, Fin.val_succ, pow_succ, mul_neg_one, neg_mul, sum_neg_distrib, add_neg_cancel]

end RankOneMERigidity.Lib.Whitney.Cover
