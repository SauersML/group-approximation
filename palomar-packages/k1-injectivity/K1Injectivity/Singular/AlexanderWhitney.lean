/-
Adapted from https://github.com/akopjan/HamSandwich (Apache License 2.0). Its files have no
copyright line. Copyright (c) 2026 Sauers for the changes.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.Singular.SingularCohomology

/-! # Alexander–Whitney diagonal — combinatorial and simplex-level layer -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial SimplexCategory

namespace K1Injectivity.Singular.AlexanderWhitney

/-! ## 1. Front and back combinatorial face maps -/

/-- The **front `p`-face inclusion** `⦋p⦌ ⟶ ⦋p+q⦌` in `SimplexCategory`,
sending vertex `i` to `i` — the inclusion of the initial segment `{0,…,p}`
of `{0,…,p+q}`. -/
def frontFace (p q : ℕ) : (⦋p⦌ : SimplexCategory) ⟶ ⦋p + q⦌ :=
  SimplexCategory.mkHom ⟨fun i => Fin.castLE (by lia) i, fun a b h => by
    simpa [Fin.castLE] using h⟩

/-- The **back `q`-face inclusion** `⦋q⦌ ⟶ ⦋p+q⦌` in `SimplexCategory`,
sending vertex `i` to `i + p` — the inclusion of the final segment `{p,…,p+q}`
of `{0,…,p+q}`. -/
def backFace (p q : ℕ) : (⦋q⦌ : SimplexCategory) ⟶ ⦋p + q⦌ :=
  SimplexCategory.mkHom ⟨fun i => ⟨i.val + p, by have := i.isLt; lia⟩, fun a b h => by
    simp only [Fin.mk_le_mk]; exact Nat.add_le_add_right h p⟩

@[simp] lemma frontFace_apply (p q : ℕ) (i : Fin (p + 1)) :
    ((frontFace p q).toOrderHom i : ℕ) = i.val := rfl

@[simp] lemma backFace_apply (p q : ℕ) (i : Fin (q + 1)) :
    ((backFace p q).toOrderHom i : ℕ) = i.val + p := rfl

/-! ## 2. Singular-simplex front/back restrictions -/

/-- The **front `p`-face of a singular `(p+q)`-simplex** `σ`, obtained by
restricting `σ` along `frontFace p q`. -/
noncomputable def frontSimplex (X : TopCat.{0}) (p q : ℕ)
    (σ : (TopCat.toSSet.obj X).obj (Opposite.op (⦋p + q⦌ : SimplexCategory))) :
    (TopCat.toSSet.obj X).obj (Opposite.op (⦋p⦌ : SimplexCategory)) :=
  (TopCat.toSSet.obj X).map (frontFace p q).op σ

/-- The **back `q`-face of a singular `(p+q)`-simplex** `σ`, obtained by
restricting `σ` along `backFace p q`. -/
noncomputable def backSimplex (X : TopCat.{0}) (p q : ℕ)
    (σ : (TopCat.toSSet.obj X).obj (Opposite.op (⦋p + q⦌ : SimplexCategory))) :
    (TopCat.toSSet.obj X).obj (Opposite.op (⦋q⦌ : SimplexCategory)) :=
  (TopCat.toSSet.obj X).map (backFace p q).op σ

/-- **Naturality of the front face in the space.** A continuous map `f : X ⟶ Y`
commutes with taking front faces of singular simplices. This is naturality of the
singular simplicial set functor `TopCat.toSSet`. -/
lemma frontSimplex_naturality {X Y : TopCat.{0}} (f : X ⟶ Y) (p q : ℕ)
    (σ : (TopCat.toSSet.obj X).obj (Opposite.op (⦋p + q⦌ : SimplexCategory))) :
    (TopCat.toSSet.map f).app (Opposite.op (⦋p⦌ : SimplexCategory)) (frontSimplex X p q σ)
      = frontSimplex Y p q
          ((TopCat.toSSet.map f).app (Opposite.op (⦋p + q⦌ : SimplexCategory)) σ) :=
by
  simpa only [frontSimplex, ConcreteCategory.comp_apply] using
    ConcreteCategory.congr_hom ((TopCat.toSSet.map f).naturality (frontFace p q).op) σ

/-- **Naturality of the back face in the space.** A continuous map `f : X ⟶ Y`
commutes with taking back faces of singular simplices. -/
lemma backSimplex_naturality {X Y : TopCat.{0}} (f : X ⟶ Y) (p q : ℕ)
    (σ : (TopCat.toSSet.obj X).obj (Opposite.op (⦋p + q⦌ : SimplexCategory))) :
    (TopCat.toSSet.map f).app (Opposite.op (⦋q⦌ : SimplexCategory)) (backSimplex X p q σ)
      = backSimplex Y p q
          ((TopCat.toSSet.map f).app (Opposite.op (⦋p + q⦌ : SimplexCategory)) σ) :=
by
  simpa only [backSimplex, ConcreteCategory.comp_apply] using
    ConcreteCategory.congr_hom ((TopCat.toSSet.map f).naturality (backFace p q).op) σ

end K1Injectivity.Singular.AlexanderWhitney
