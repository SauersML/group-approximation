/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.BundleZeroSection

/-! # Complex vector bundles in the projection model, IX: classifying maps -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

namespace K1Injectivity
namespace CharClass

open scoped Matrix
open K1Injectivity.STW59
open unitInterval

namespace Bundle

/-! ### The classifying map of a line bundle -/

section Classify

variable {X : Type} [TopologicalSpace X]

/-- **The classifying map of a line bundle**, `f_p : X → ℂP^d`.  A rank-one
projection-valued map *is* a map into the model of complex projective space. -/
def classifyOne {d : ℕ} (p : Bundle X (Fin (d + 1))) (hp : ∀ x, (p x).trace = 1) :
    C(X, CP d) where
  toFun x := ⟨p x, p.conjTranspose_eq x, p.mul_self x, hp x⟩
  continuous_toFun := p.continuous.subtype_mk _

@[simp]
theorem classifyOne_apply {d : ℕ} (p : Bundle X (Fin (d + 1))) (hp : ∀ x, (p x).trace = 1)
    (x : X) : (classifyOne p hp x : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) = p x := rfl

/-- The classifying map of the tautological line of `ℂP^d` is the identity. -/
theorem classifyOne_cpTaut (d : ℕ) :
    classifyOne (cpTaut d) (trace_cpTaut d) = ContinuousMap.id (CP d) :=
  ContinuousMap.ext fun _ => rfl

/-- The classifying map of a pullback is the composite. -/
theorem classifyOne_comap {Y : Type} [TopologicalSpace Y] {d : ℕ}
    (p : Bundle X (Fin (d + 1))) (hp : ∀ x, (p x).trace = 1) (f : C(Y, X)) :
    classifyOne (comap f p) (fun y => hp (f y)) = (classifyOne p hp).comp f :=
  ContinuousMap.ext fun _ => rfl

end Classify

/-! ### The rotation -/

section Rotation

variable {X : Type} [TopologicalSpace X] {ι κ : Type} [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]
variable {L : Bundle X ι} {L' : Bundle X κ}

theorem star_ofReal' (r : ℝ) : star ((r : ℝ) : ℂ) = ((r : ℝ) : ℂ) := Complex.conj_ofReal r

end Rotation

end Bundle

end CharClass
end K1Injectivity
