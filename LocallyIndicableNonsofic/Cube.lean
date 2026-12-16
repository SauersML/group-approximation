/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import LocallyIndicableNonsofic.Ops

/-!
# Group elements in the real group algebra

`gl g` is the group element `g` in the real group algebra, and `IsIso Φ` says that all group elements act by isometries.
Multiplication from the left or from the right goes through averages (`mul_uavg`, `uavg_mul`).
-/

@[expose] public section

namespace LocallyIndicableNonsofic

open scoped InnerProductSpace

set_option linter.unusedSectionVars false

noncomputable section

variable {G : Type} [Group G]

/-- A group element in the real group algebra. -/
def gl (g : G) : MonoidAlgebra ℝ G := MonoidAlgebra.single g 1

theorem gl_mul (g h : G) : gl g * gl h = gl (g * h) := by
  rw [gl, gl, gl, MonoidAlgebra.single_mul_single, one_mul]
theorem gl_one : gl (1 : G) = 1 := rfl

/-- An action of the real group algebra in which group elements act by isometries. -/
def IsIso {H : Type} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Φ : MonoidAlgebra ℝ G →ₐ[ℝ] Module.End ℝ H) : Prop := ∀ g v, ‖Φ (gl g) v‖ = ‖v‖

section iso
variable {H : Type} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] {Φ : MonoidAlgebra ℝ G →ₐ[ℝ] Module.End ℝ H}

theorem gl_apply_mul (g h : G) (v : H) : Φ (gl g) (Φ (gl h) v) = Φ (gl (g * h)) v := by
  rw [← Module.End.mul_apply, ← map_mul, gl_mul]
theorem gl_apply_one (v : H) : Φ (gl (1 : G)) v = v := by rw [gl_one, map_one, Module.End.one_apply]

end iso

/-! ## Averages -/

theorem mul_uavg {κ : Type*} [Fintype κ] (a : MonoidAlgebra ℝ G) (f : κ → MonoidAlgebra ℝ G) :
    a * uavg f = uavg fun k => a * f k := by rw [uavg, uavg, mul_smul_comm, Finset.mul_sum]
theorem uavg_mul {κ : Type*} [Fintype κ] (a : MonoidAlgebra ℝ G) (f : κ → MonoidAlgebra ℝ G) :
    uavg f * a = uavg fun k => f k * a := by rw [uavg, uavg, smul_mul_assoc, Finset.sum_mul]

end

end LocallyIndicableNonsofic
