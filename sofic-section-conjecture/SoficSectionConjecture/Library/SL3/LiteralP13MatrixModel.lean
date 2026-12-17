/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# The exact matrix model of the P13 presentation
-/

@[expose] public section

namespace GroupApproximation
namespace LiteralP13MatrixModel

/-- The concrete rank-three special linear group over the integers. -/
abbrev SL3 : Type := Matrix.SpecialLinearGroup (Fin 3) ℤ

/-- The six elementary matrices, in the exact certificate order
`e12, e13, e21, e23, e31, e32`. -/
def elem : Fin 6 → SL3
  | 0 => ⟨!![1, 1, 0; 0, 1, 0; 0, 0, 1], by decide⟩
  | 1 => ⟨!![1, 0, 1; 0, 1, 0; 0, 0, 1], by decide⟩
  | 2 => ⟨!![1, 0, 0; 1, 1, 0; 0, 0, 1], by decide⟩
  | 3 => ⟨!![1, 0, 0; 0, 1, 1; 0, 0, 1], by decide⟩
  | 4 => ⟨!![1, 0, 0; 0, 1, 0; 1, 0, 1], by decide⟩
  | 5 => ⟨!![1, 0, 0; 0, 1, 0; 0, 1, 1], by decide⟩

end LiteralP13MatrixModel
end GroupApproximation
