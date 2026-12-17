/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-! # The completion of a pre-C⋆-algebra is a C⋆-algebra -/

@[expose] public section

namespace K1Injectivity
namespace CStarCompletion

open UniformSpace UniformSpace.Completion

section StarRing

variable {A : Type*} [NormedRing A] [StarRing A] [NormedStarGroup A]

theorem uniformContinuous_star : UniformContinuous (star : A → A) :=
  star_isometry.uniformContinuous

@[simp] theorem star_coe (a : A) : star (↑a : Completion A) = ↑(star a) :=
  Completion.map_coe uniformContinuous_star a

end StarRing

end CStarCompletion
end K1Injectivity
