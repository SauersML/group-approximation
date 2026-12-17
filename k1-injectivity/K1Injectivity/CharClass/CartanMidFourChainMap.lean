/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.CartanMidFourSrc

/-! # The middle-four interchange is a chain map -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

namespace K1Injectivity.CharClass

noncomputable section

variable (A B C D : FreeCx)

/-- **The chain-map identity on a fourfold decomposable.**  Both sides are the
sum of the same four slot terms. -/
theorem tensorD_midSwap_tenElt (k P Q a1 a2 a3 a4 : ℕ)
    (h : P + Q = k + 1) (h1 : a1 + a2 = P) (h2 : a3 + a4 = Q)
    (w1 : A.ι a1 →₀ ZMod 2) (w2 : B.ι a2 →₀ ZMod 2)
    (w3 : C.ι a3 →₀ ZMod 2) (w4 : D.ι a4 →₀ ZMod 2) :
    tensorD (tensorFreeCx A C) (tensorFreeCx B D) k
        (midSwap A B C D (k + 1)
          (tenElt (tensorFreeCx A B) (tensorFreeCx C D)
            (⟨(P, Q), h⟩ : Steenrod.PairDeg (k + 1))
            (tenElt A B (⟨(a1, a2), h1⟩ : Steenrod.PairDeg P) w1 w2)
            (tenElt C D (⟨(a3, a4), h2⟩ : Steenrod.PairDeg Q) w3 w4)))
      = midSwap A B C D k
          (tensorD (tensorFreeCx A B) (tensorFreeCx C D) k
            (tenElt (tensorFreeCx A B) (tensorFreeCx C D)
              (⟨(P, Q), h⟩ : Steenrod.PairDeg (k + 1))
              (tenElt A B (⟨(a1, a2), h1⟩ : Steenrod.PairDeg P) w1 w2)
              (tenElt C D (⟨(a3, a4), h2⟩ : Steenrod.PairDeg Q) w3 w4))) := by
  rw [midSwap_tenElt4'' A B C D (k + 1) P Q (a1 + a3) (a2 + a4) a1 a2 a3 a4 h h1 h2
      rfl rfl (by omega),
    tensorD_tenElt_grouped A B C D k (a1 + a3) (a2 + a4) (a1 + a3 - 1) (a2 + a4 - 1)
      a1 a2 a3 a4 (by omega) rfl rfl rfl rfl w1 w2 w3 w4,
    midSwap_tensorD_grouped A B C D k P Q (a1 + a3) (a2 + a4) (a1 + a3 - 1) (a2 + a4 - 1)
      a1 a2 a3 a4 h h1 h2 rfl rfl rfl rfl w1 w2 w3 w4]

/-- Every basis element of the fourfold complex is a fourfold decomposable of
singles. -/
theorem single_tenElt4 (k P Q a1 a2 a3 a4 : ℕ)
    (h : P + Q = k) (h1 : a1 + a2 = P) (h2 : a3 + a4 = Q)
    (x1 : A.ι a1) (x2 : B.ι a2) (x3 : C.ι a3) (x4 : D.ι a4) :
    tenElt (tensorFreeCx A B) (tensorFreeCx C D) (⟨(P, Q), h⟩ : Steenrod.PairDeg k)
        (tenElt A B (⟨(a1, a2), h1⟩ : Steenrod.PairDeg P)
          (Finsupp.single x1 1) (Finsupp.single x2 1))
        (tenElt C D (⟨(a3, a4), h2⟩ : Steenrod.PairDeg Q)
          (Finsupp.single x3 1) (Finsupp.single x4 1))
      = Finsupp.single
          (⟨⟨(P, Q), h⟩, (⟨⟨(a1, a2), h1⟩, (x1, x2)⟩, ⟨⟨(a3, a4), h2⟩, (x3, x4)⟩)⟩ :
            TensorIdx (tensorFreeCx A B) (tensorFreeCx C D) k) (1 : ZMod 2) := by
  rw [tenElt_single_single, tenElt_single_single, tenElt_single_single]

/-- **The middle-four interchange is a chain map.** -/
theorem tensorD_midSwap (k : ℕ)
    (z : TensorIdx (tensorFreeCx A B) (tensorFreeCx C D) (k + 1) →₀ ZMod 2) :
    tensorD (tensorFreeCx A C) (tensorFreeCx B D) k (midSwap A B C D (k + 1) z)
      = midSwap A B C D k (tensorD (tensorFreeCx A B) (tensorFreeCx C D) k z) := by
  induction z using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero, map_zero, map_zero]
  | add u v hu hv => rw [map_add, map_add, map_add, map_add, hu, hv]
  | single q c =>
      obtain ⟨⟨⟨P, Q⟩, hPQ⟩, ⟨⟨⟨a1, a2⟩, h1⟩, x1, x2⟩, ⟨⟨⟨a3, a4⟩, h2⟩, x3, x4⟩⟩ := q
      rw [← Finsupp.smul_single_one, map_smul, map_smul, map_smul, map_smul,
        ← single_tenElt4 A B C D (k + 1) P Q a1 a2 a3 a4 hPQ h1 h2 x1 x2 x3 x4,
        tensorD_midSwap_tenElt A B C D k P Q a1 a2 a3 a4 hPQ h1 h2
          (Finsupp.single x1 1) (Finsupp.single x2 1) (Finsupp.single x3 1)
          (Finsupp.single x4 1)]

end

end K1Injectivity.CharClass
