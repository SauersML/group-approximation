/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.AcyclicModels

/-! # The Cartan formula -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

universe u v w

namespace K1Injectivity.CharClass

open CategoryTheory CategoryTheory.Limits

/-! ## 1. Cochain consequences of a natural homotopy -/

section Cochain

variable {C : Type u} [Category.{v} C]
variable {Λ : Type} [CommRing Λ]
variable {F G : C ⥤ ChainComplex (ModuleCat.{0} Λ) ℕ}

/-- **Cochain form of a natural homotopy, positive degrees.**  If `u` annihilates
boundaries, the two cochains obtained by evaluating `u` against `f` and against
`g` differ by the coboundary of `s ≫ u`. -/
lemma NaturalHomotopy.cochain_succ {f g : F ⟶ G} (h : NaturalHomotopy F G f g)
    (X : C) (k : ℕ) {R : ModuleCat.{0} Λ} (u : (G.obj X).X (k + 1) ⟶ R)
    (hu : (G.obj X).d (k + 2) (k + 1) ≫ u = 0) :
    (f.app X).f (k + 1) ≫ u
      = (g.app X).f (k + 1) ≫ u + (F.obj X).d (k + 1) k ≫ (h.s k X ≫ u) := by
  have hc := congrArg (fun w : (F.obj X).X (k + 1) ⟶ (G.obj X).X (k + 1) => w ≫ u)
    (h.comm_succ k X)
  simp only [Preadditive.sub_comp, Preadditive.add_comp, Category.assoc, hu, comp_zero,
    add_zero] at hc
  rw [sub_eq_iff_eq_add] at hc
  rw [hc]
  abel

end Cochain

/-! ## 2. The comparison package -/

section Comparison

variable {C : Type u} [Category.{v} C] {ι : Type w}
variable {Λ : Type} [CommRing Λ]

/-- In the Cartan application `C` is `TopCat × TopCat`, the models are the *diagonal*
models `(Δ^n, Δ^n)` (a singular `n`-simplex of `X × Y` is a pair of singular
`n`-simplices with a common domain, which is why the models are diagonal), `Λ`
is the group ring `(ZMod 2)[ℤ/2]` — so that `Λ`-linearity *is* equivariance —
`F` is `(X, Y) ↦ W ⊗ S(X × Y)` and `G` is `(X, Y) ↦ (S(X) ⊗ S(Y))^{⊗ 2}`.
`Φ₁` is Steenrod's diagonal transported through Alexander–Whitney and `Φ₂` is
the map built from the diagonals of the two factors. -/
structure DiagonalComparison (M : ι → C) (Λ : Type) [CommRing Λ]
    (F G : C ⥤ ChainComplex (ModuleCat.{0} Λ) ℕ) where
  /-- The source is free on the models. -/
  free : FreeOnModels M Λ F
  /-- The target is acyclic on the models. -/
  acyclic : AcyclicOnModels M Λ G
  /-- The first natural chain map. -/
  Φ₁ : F ⟶ G
  /-- The second natural chain map. -/
  Φ₂ : F ⟶ G
  /-- The two agree in degree `0`. -/
  agree_zero : ∀ X : C, (Φ₁.app X).f 0 = (Φ₂.app X).f 0

namespace DiagonalComparison

variable {M : ι → C} {F G : C ⥤ ChainComplex (ModuleCat.{0} Λ) ℕ}

/-- The natural chain homotopy supplied by the acyclic-models theorem. -/
noncomputable def homotopy (D : DiagonalComparison M Λ F G) :
    NaturalHomotopy F G D.Φ₁ D.Φ₂ :=
  acyclicModelsHomotopy D.free D.acyclic D.Φ₁ D.Φ₂ D.agree_zero

/-- **The Cartan comparison at the cochain level.**  Evaluating a functional that
annihilates boundaries against the two diagonals gives cochains differing by an
explicit coboundary, hence equal cohomology classes. -/
theorem cochain_succ (D : DiagonalComparison M Λ F G) (X : C) (k : ℕ)
    {R : ModuleCat.{0} Λ} (u : (G.obj X).X (k + 1) ⟶ R)
    (hu : (G.obj X).d (k + 2) (k + 1) ≫ u = 0) :
    ∃ v : (F.obj X).X k ⟶ R,
      (D.Φ₁.app X).f (k + 1) ≫ u
        = (D.Φ₂.app X).f (k + 1) ≫ u + (F.obj X).d (k + 1) k ≫ v :=
  ⟨D.homotopy.s k X ≫ u, D.homotopy.cochain_succ X k u hu⟩

end DiagonalComparison

end Comparison

end K1Injectivity.CharClass
