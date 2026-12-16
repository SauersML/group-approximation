/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CayleyGraphEigenvalueOneHalf.Defs
public import Mathlib

/-!
# Tests of the definitions

Each definition is tried on small graphs where the answer is known, at least once where it holds
and once where it fails: the graph with one vertex and no edge, and the graph with two vertices
and one edge. Nothing here is part of the main statement.
-/

@[expose] public section

set_option autoImplicit false

namespace CayleyGraphEigenvalueOneHalf

open MeasureTheory

/-- Every function on a finite set is in `ℓ²`. -/
def ofFun {V : Type} [Finite V] (f : V → ℂ) : lp (fun _ : V => ℂ) 2 :=
  ⟨f, memℓp_gen (by
    haveI := Fintype.ofFinite V
    exact (hasSum_fintype _).summable)⟩

lemma ofFun_ne_zero {V : Type} [Finite V] {f : V → ℂ} {v : V} (h : f v ≠ 0) : ofFun f ≠ 0 :=
  fun h2 => h (congrArg (fun g : lp (fun _ : V => ℂ) 2 => g v) h2)

/-- Without edges the adjacency operator is zero. -/
lemma adjacency_bot {V : Type} (f : V → ℂ) (v : V) : adjacency (⊥ : SimpleGraph V) f v = 0 := by
  have h : (⊥ : SimpleGraph V).neighborSet v = ∅ := by
    ext w
    simp
  rw [adjacency, h, finsum_mem_empty]

/-- For one edge the adjacency operator exchanges the two values. -/
lemma adjacency_edge (f : Bool → ℂ) (v : Bool) : adjacency (⊤ : SimpleGraph Bool) f v = f (!v) := by
  have h : (⊤ : SimpleGraph Bool).neighborSet v = {!v} := by
    ext w
    cases v <;> cases w <;> simp
  rw [adjacency, h, finsum_mem_singleton]

/-- One vertex has the eigenvalue `0`. -/
example : IsEigenvalue (⊥ : SimpleGraph Unit) 0 := by
  refine ⟨ofFun fun _ => 1, ofFun_ne_zero (v := ()) one_ne_zero, fun v => ?_⟩
  rw [adjacency_bot, Complex.ofReal_zero, zero_mul]

/-- One vertex does not have the eigenvalue `1`. -/
example : ¬ IsEigenvalue (⊥ : SimpleGraph Unit) 1 := by
  rintro ⟨f, hf, h⟩
  refine hf (lp.ext (funext fun v => ?_))
  have h1 := h v
  rw [adjacency_bot, Complex.ofReal_one, one_mul] at h1
  exact h1.symm

/-- One edge has the eigenvalue `1`. -/
example : IsEigenvalue (⊤ : SimpleGraph Bool) 1 := by
  refine ⟨ofFun fun _ => 1, ofFun_ne_zero (v := true) one_ne_zero, fun v => ?_⟩
  rw [adjacency_edge, Complex.ofReal_one, one_mul]
  rfl

/-- One edge has the eigenvalue `-1`. -/
example : IsEigenvalue (⊤ : SimpleGraph Bool) (-1) := by
  refine ⟨ofFun fun v => if v then 1 else -1, ofFun_ne_zero (v := true) (by simp), fun v => ?_⟩
  rw [adjacency_edge]
  change (if (!v) = true then (1 : ℂ) else -1) = ((-1 : ℝ) : ℂ) * (if v = true then 1 else -1)
  cases v <;> simp

/-- One edge does not have the eigenvalue `1/2`. -/
example : ¬ IsEigenvalue (⊤ : SimpleGraph Bool) (1 / 2) := by
  rintro ⟨f, hf, h⟩
  refine hf (lp.ext (funext fun v => ?_))
  have h1 := h v
  have h2 := h (!v)
  rw [adjacency_edge] at h1 h2
  rw [Bool.not_not] at h2
  push_cast at h1 h2
  change f v = 0
  linear_combination (4 / 3 : ℂ) * h2 + (2 / 3 : ℂ) * h1

/-- The spectral measure of one vertex is the point mass at `0`. -/
example : IsSpectralMeasure (⊥ : SimpleGraph Unit) () (Measure.dirac 0) := by
  refine ⟨inferInstance, fun z hz => ⟨ofFun fun _ => (((0 : ℝ) : ℂ) - z)⁻¹, fun v => ?_, ?_⟩⟩
  · have hz0 : ((0 : ℝ) : ℂ) - z ≠ 0 := by
      rw [Complex.ofReal_zero, zero_sub]
      exact neg_ne_zero.2 fun h => hz (by rw [h, Complex.zero_im])
    rw [adjacency_bot, if_pos rfl]
    change 0 - z * (((0 : ℝ) : ℂ) - z)⁻¹ = 1
    rw [← mul_inv_cancel₀ hz0, Complex.ofReal_zero]
    ring
  · rw [integral_dirac]
    rfl

/-- The point mass at `1` is not the spectral measure of one vertex. -/
example : ¬ IsSpectralMeasure (⊥ : SimpleGraph Unit) () (Measure.dirac 1) := by
  rintro ⟨-, h⟩
  obtain ⟨g, h1, h2⟩ := h Complex.I (by rw [Complex.I_im]; exact one_ne_zero)
  have h3 := h1 ()
  rw [adjacency_bot, if_pos rfl, h2, integral_dirac, Complex.ofReal_one] at h3
  have h4 : (1 : ℂ) - Complex.I ≠ 0 := fun h => by
    have h5 := congrArg Complex.re h
    simp at h5
  have h6 : (0 - Complex.I * (1 - Complex.I)⁻¹) * (1 - Complex.I) = 1 * (1 - Complex.I) := by
    rw [h3]
  rw [sub_mul, zero_mul, mul_assoc, inv_mul_cancel₀ h4, mul_one, one_mul, zero_sub] at h6
  have h7 : (0 : ℂ) = 1 := by linear_combination h6
  exact zero_ne_one h7

end CayleyGraphEigenvalueOneHalf
