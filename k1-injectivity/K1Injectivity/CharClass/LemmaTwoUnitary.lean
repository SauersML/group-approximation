/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.Analysis.LIXObstructionComplementUnitary
public import K1Injectivity.CharClass.LemmaTwoZero

/-! # From an equivalence of complements to a corner unitary -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace K1Injectivity.CharClass

open scoped Matrix

variable {K : Type*} [Fintype K] [DecidableEq K]

/-- **The corner extension preserves the seam identity.**  Since `(1 - V) *ᵥ e = 0`
whenever `e` is a unit section of `V` (`V *ᵥ e = e`), `cornerExtend V g` acts on `e`
exactly as `g` does. -/
theorem cornerExtend_mulVec_eq {V g : Matrix K K ℂ} {e s : K → ℂ}
    (hVe : V *ᵥ e = e) (hge : g *ᵥ e = s) : cornerExtend V g *ᵥ e = s := by
  rw [cornerExtend, Matrix.add_mulVec, hge, Matrix.sub_mulVec, Matrix.one_mulVec, hVe,
    sub_self, add_zero]

/-- **Step A feeds Step B.** -/
theorem exists_isCornerUnitary_of_stepA {M : Type*} [TopologicalSpace M] (k0 : K)
    {V : M → Matrix K K ℂ} {e s : M → K → ℂ}
    (hVcont : Continuous V) (hVproj : ∀ m, IsStarProjection (V m))
    (hVe : ∀ m, V m *ᵥ e m = e m) (hVs : ∀ m, V m *ᵥ s m = s m)
    (hecont : Continuous e) (hscont : Continuous s)
    (he1 : ∀ m, ∑ i, star (e m i) * e m i = 1) (hs1 : ∀ m, ∑ i, star (s m i) * s m i = 1)
    (w₁ : M → Matrix K K ℂ) (hw₁cont : Continuous w₁)
    (hw₁src : ∀ m, (w₁ m)ᴴ * w₁ m = V m - K1Injectivity.STW59.colAt k0 (e m) *
      (K1Injectivity.STW59.colAt k0 (e m))ᴴ)
    (hw₁rng : ∀ m, w₁ m * (w₁ m)ᴴ = V m - K1Injectivity.STW59.colAt k0 (s m) *
      (K1Injectivity.STW59.colAt k0 (s m))ᴴ)
    (hw₁pi : ∀ m, w₁ m * (w₁ m)ᴴ * w₁ m = w₁ m) :
    ∃ G : M → Matrix K K ℂ, Continuous G ∧
      (∀ m, IsCornerUnitary (V m) (G m)) ∧ (∀ m, G m *ᵥ e m = s m) := by
  obtain ⟨g, hgcont, hgV, hVg, hgg, hgg', hge⟩ :=
    K1Injectivity.STW59.exists_continuous_corner_unitary_apply_eq k0 hVproj hVe hVs
      hecont hscont he1 hs1 w₁ hw₁cont hw₁src hw₁rng hw₁pi
  refine ⟨fun m => cornerExtend (V m) (g m), hgcont.add (continuous_const.sub hVcont),
    fun m => isCornerUnitary_cornerExtend (hVproj m) (hgV m) (hVg m) (hgg m) (hgg' m),
    fun m => cornerExtend_mulVec_eq (hVe m) (hge m)⟩

end K1Injectivity.CharClass
