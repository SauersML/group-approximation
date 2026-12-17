/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import K1Injectivity.Solution

/-!
# Tests of the definitions

Each definition of the shared block is tried where the answer is known. `IsK1Injective` holds for the
complex numbers, whose unitary group is connected, and fails for the counterexample. Nothing here is
part of the compared statement.
-/

set_option autoImplicit false

namespace ProblemLIX

/-- The top-left entry of `diag (a, 1)` is `a`. -/
example (a : ℂ) : cornerDiag ℂ 2 a 0 0 = a := by
  simp [cornerDiag]

/-- The other diagonal entry of `diag (a, 1)` is `1`. -/
example (a : ℂ) : cornerDiag ℂ 2 a 1 1 = 1 := by
  simp [cornerDiag]

/-- `diag (a, 1)` is `0` off the diagonal. -/
example (a : ℂ) : cornerDiag ℂ 2 a 0 1 = 0 := by
  simp [cornerDiag]

/-- `diag (a, 1)` is not the constant matrix `1`: the definition does not ignore `a`. -/
example : cornerDiag ℂ 2 0 0 0 ≠ 1 := by
  simp [cornerDiag]

/-- The complex numbers are `K₁`-injective: every unitary `z` is `exp (i arg z)`, and
`t ↦ exp (i t arg z)` connects it to `1`. -/
example : IsK1Injective ℂ := by
  intro u _
  have hu : ‖(u : ℂ)‖ = 1 := CStarRing.norm_coe_unitary u
  let f : ℝ → unitary ℂ := fun t =>
    ⟨Complex.exp ((t * Complex.arg (u : ℂ) : ℝ) * Complex.I), by
      rw [Unitary.mem_iff]
      constructor <;>
        simp [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]⟩
  have hf : Continuous f := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  have h0 : f 0 = 1 := by
    apply Subtype.ext
    simp [f]
  have h1 : f 1 = u := by
    apply Subtype.ext
    have h := Complex.norm_mul_exp_arg_mul_I (u : ℂ)
    rw [hu] at h
    simpa [f] using h
  have hj : Joined (f 0) (f 1) :=
    (isPathConnected_univ.image hf).joinedIn _ ⟨0, trivial, rfl⟩ _ ⟨1, trivial, rfl⟩ |>.joined
  rw [h0, h1] at hj
  exact hj

/-- There is an algebra where the definition fails. -/
example : ∃ (A : Type) (_ : CStarAlgebra A), ¬ IsK1Injective A := by
  obtain ⟨A, inst, _, _, h⟩ := exists_separable_simple_not_k1Injective
  exact ⟨A, inst, h⟩

end ProblemLIX
