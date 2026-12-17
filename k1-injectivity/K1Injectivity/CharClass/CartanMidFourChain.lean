/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.CartanMidFour

/-! # The middle-four interchange is a chain map -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

namespace K1Injectivity.CharClass

noncomputable section

variable (A B C D : FreeCx)

/-- The differential of a tensor product, stated so that nothing downstream has
to force the structure projection. -/
theorem tensorFreeCx_d (k : ℕ) : (tensorFreeCx A B).d k = tensorD A B k := rfl

/-- Expanding the left half of the differential of a nested tensor on a
decomposable inner factor. -/
theorem tdL_nested (k P' Q a1 a2 : ℕ) (h : P' + 1 + Q = k + 1) (h1 : a1 + a2 = P' + 1)
    (w1 : A.ι a1 →₀ ZMod 2) (w2 : B.ι a2 →₀ ZMod 2)
    (V : (tensorFreeCx C D).ι Q →₀ ZMod 2) :
    tdL (tensorFreeCx A B) (tensorFreeCx C D) k (P' + 1) Q h
        (tenElt A B (⟨(a1, a2), h1⟩ : Steenrod.PairDeg (P' + 1)) w1 w2) V
      = tenElt (tensorFreeCx A B) (tensorFreeCx C D)
            (⟨(P', Q), by omega⟩ : Steenrod.PairDeg k)
            (tdL A B P' a1 a2 h1 w1 w2) V
        + tenElt (tensorFreeCx A B) (tensorFreeCx C D)
            (⟨(P', Q), by omega⟩ : Steenrod.PairDeg k)
            (tdR A B P' a1 a2 h1 w1 w2) V := by
  rw [tdL_succ, tensorFreeCx_d, tensorD_tenElt, tenElt_add_left]

/-- Expanding the right half of the differential of a nested tensor on a
decomposable inner factor. -/
theorem tdR_nested (k P Q' a3 a4 : ℕ) (h : P + (Q' + 1) = k + 1) (h2 : a3 + a4 = Q' + 1)
    (U : (tensorFreeCx A B).ι P →₀ ZMod 2)
    (w3 : C.ι a3 →₀ ZMod 2) (w4 : D.ι a4 →₀ ZMod 2) :
    tdR (tensorFreeCx A B) (tensorFreeCx C D) k P (Q' + 1) h U
        (tenElt C D (⟨(a3, a4), h2⟩ : Steenrod.PairDeg (Q' + 1)) w3 w4)
      = tenElt (tensorFreeCx A B) (tensorFreeCx C D)
            (⟨(P, Q'), by omega⟩ : Steenrod.PairDeg k) U
            (tdL C D Q' a3 a4 h2 w3 w4)
        + tenElt (tensorFreeCx A B) (tensorFreeCx C D)
            (⟨(P, Q'), by omega⟩ : Steenrod.PairDeg k) U
            (tdR C D Q' a3 a4 h2 w3 w4) := by
  rw [tdR_succ, tensorFreeCx_d, tensorD_tenElt, tenElt_add_right]

/-- The interchange on a fourfold decomposable, with the outer degree of the
result derived rather than supplied.  `midSwap_tenElt4` takes that degree
equation as an argument, and it occurs only on the right-hand side, so as a
rewrite rule it can never be instantiated; this restatement is the usable one. -/
theorem midSwap_tenElt4' (k P Q a1 a2 a3 a4 : ℕ)
    (h : P + Q = k) (h1 : a1 + a2 = P) (h2 : a3 + a4 = Q)
    (w1 : A.ι a1 →₀ ZMod 2) (w2 : B.ι a2 →₀ ZMod 2)
    (w3 : C.ι a3 →₀ ZMod 2) (w4 : D.ι a4 →₀ ZMod 2) :
    midSwap A B C D k
        (tenElt (tensorFreeCx A B) (tensorFreeCx C D) (⟨(P, Q), h⟩ : Steenrod.PairDeg k)
          (tenElt A B (⟨(a1, a2), h1⟩ : Steenrod.PairDeg P) w1 w2)
          (tenElt C D (⟨(a3, a4), h2⟩ : Steenrod.PairDeg Q) w3 w4))
      = tenElt (tensorFreeCx A C) (tensorFreeCx B D)
          (⟨(a1 + a3, a2 + a4), by omega⟩ : Steenrod.PairDeg k)
          (tenElt A C (⟨(a1, a3), rfl⟩ : Steenrod.PairDeg (a1 + a3)) w1 w3)
          (tenElt B D (⟨(a2, a4), rfl⟩ : Steenrod.PairDeg (a2 + a4)) w2 w4) :=
  midSwap_tenElt4 A B C D k P Q a1 a2 a3 a4 h h1 h2 (by omega) w1 w2 w3 w4

end

end K1Injectivity.CharClass
