/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.CartanMidFourChain

/-! # The padded tensor generator, and the four slot terms -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

namespace K1Injectivity.CharClass

noncomputable section

/-! ## 1. The padded generator -/

/-- The decomposable `u ⊗ v` placed in total degree `k`, or `0` if the degrees do
not add up.  All three degrees are free parameters, which is the whole point. -/
noncomputable def padTen (A B : FreeCx) (k a b : ℕ)
    (u : A.ι a →₀ ZMod 2) (v : B.ι b →₀ ZMod 2) : TensorIdx A B k →₀ ZMod 2 :=
  if h : a + b = k then tenElt A B (⟨(a, b), h⟩ : Steenrod.PairDeg k) u v else 0

theorem padTen_of_eq (A B : FreeCx) (k a b : ℕ) (h : a + b = k)
    (u : A.ι a →₀ ZMod 2) (v : B.ι b →₀ ZMod 2) :
    padTen A B k a b u v = tenElt A B (⟨(a, b), h⟩ : Steenrod.PairDeg k) u v :=
  dite_eq_left h

/-! ## 2. The four slot terms -/

variable (A B C D : FreeCx)

/-- The boundary in the first slot, regrouped.  The three degrees of the result
are parameters; only the input degree of the differentiated slot is matched on. -/
noncomputable def slotOne (k e1 e2 : ℕ) :
    ∀ (a1 a2 a3 a4 : ℕ), (A.ι a1 →₀ ZMod 2) → (B.ι a2 →₀ ZMod 2) →
      (C.ι a3 →₀ ZMod 2) → (D.ι a4 →₀ ZMod 2) →
      (TensorIdx (tensorFreeCx A C) (tensorFreeCx B D) k →₀ ZMod 2)
  | 0, _, _, _, _, _, _, _ => 0
  | m + 1, a2, a3, a4, w1, w2, w3, w4 =>
      padTen (tensorFreeCx A C) (tensorFreeCx B D) k e1 e2
        (padTen A C e1 m a3 (A.d m w1) w3)
        (padTen B D e2 a2 a4 w2 w4)

/-- The boundary in the second slot, regrouped. -/
noncomputable def slotTwo (k e1 e2 : ℕ) :
    ∀ (a1 a2 a3 a4 : ℕ), (A.ι a1 →₀ ZMod 2) → (B.ι a2 →₀ ZMod 2) →
      (C.ι a3 →₀ ZMod 2) → (D.ι a4 →₀ ZMod 2) →
      (TensorIdx (tensorFreeCx A C) (tensorFreeCx B D) k →₀ ZMod 2)
  | _, 0, _, _, _, _, _, _ => 0
  | a1, m + 1, a3, a4, w1, w2, w3, w4 =>
      padTen (tensorFreeCx A C) (tensorFreeCx B D) k e1 e2
        (padTen A C e1 a1 a3 w1 w3)
        (padTen B D e2 m a4 (B.d m w2) w4)

/-- The boundary in the third slot, regrouped. -/
noncomputable def slotThree (k e1 e2 : ℕ) :
    ∀ (a1 a2 a3 a4 : ℕ), (A.ι a1 →₀ ZMod 2) → (B.ι a2 →₀ ZMod 2) →
      (C.ι a3 →₀ ZMod 2) → (D.ι a4 →₀ ZMod 2) →
      (TensorIdx (tensorFreeCx A C) (tensorFreeCx B D) k →₀ ZMod 2)
  | _, _, 0, _, _, _, _, _ => 0
  | a1, a2, m + 1, a4, w1, w2, w3, w4 =>
      padTen (tensorFreeCx A C) (tensorFreeCx B D) k e1 e2
        (padTen A C e1 a1 m w1 (C.d m w3))
        (padTen B D e2 a2 a4 w2 w4)

/-- The boundary in the fourth slot, regrouped. -/
noncomputable def slotFour (k e1 e2 : ℕ) :
    ∀ (a1 a2 a3 a4 : ℕ), (A.ι a1 →₀ ZMod 2) → (B.ι a2 →₀ ZMod 2) →
      (C.ι a3 →₀ ZMod 2) → (D.ι a4 →₀ ZMod 2) →
      (TensorIdx (tensorFreeCx A C) (tensorFreeCx B D) k →₀ ZMod 2)
  | _, _, _, 0, _, _, _, _ => 0
  | a1, a2, a3, m + 1, w1, w2, w3, w4 =>
      padTen (tensorFreeCx A C) (tensorFreeCx B D) k e1 e2
        (padTen A C e1 a1 a3 w1 w3)
        (padTen B D e2 a2 m w2 (D.d m w4))

end

end K1Injectivity.CharClass
