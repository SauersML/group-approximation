/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.ChernEulerBundle
public import K1Injectivity.CharClass.MayerVietorisPullAmbient
public import K1Injectivity.CharClass.MayerVietorisSequence

/-! # Stability of the degree-2 generator under `ℂP^d ⊆ ℂP^{d+1}` -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

namespace K1Injectivity
namespace CharClass
namespace CPn

open CategoryTheory TopologicalSpace
open K1Injectivity.STW59
open K1Injectivity.Singular

noncomputable section

/-! ## 1. The inclusion, factored through the punctured space -/

/-- `ℂP^d` inside the punctured `ℂP^{d+1}`. -/
def cpInclP (d : ℕ) : CPtop d ⟶ punctSpace d := cmap (inclPMap d)

/-- The inclusion of the punctured space into `ℂP^{d+1}`.  Written out rather
than as `sInclusion` of a coerced open set, so that its source is *syntactically*
`punctSpace d` and no coercion has to be inverted during elaboration. -/
def punctIncl (d : ℕ) : punctSpace d ⟶ CPtop (d + 1) :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩

/-- **The hyperplane inclusion** `ℂP^d ⊆ ℂP^{d+1}`, as a morphism of spaces,
factored through the punctured space so that the Mayer–Vietoris restriction is
literally one of its two halves. -/
def cpIncl (d : ℕ) : CPtop d ⟶ CPtop (d + 1) := cpInclP d ≫ punctIncl d

@[simp] theorem cpIncl_apply (d : ℕ) (z : CP d) :
    (ConcreteCategory.hom (cpIncl d)) z = incl z := rfl

/-! ## 2. Both halves are bijective on `H^2` -/

/-- Pullback along `ℂP^d ⊆ ℂP^{d+1} ∖ {pt}` is bijective in every degree: it is
the inverse of the homotopy equivalence given by the retraction. -/
theorem bijective_pull_cpInclP (d n : ℕ) : Function.Bijective (pull (cpInclP d) n) :=
  (pullEquivOfHomotopyEquiv (punctOpenHomotopyEquiv d) n).symm.bijective

/-- The Mayer–Vietoris restriction to the punctured space is a pullback. -/
theorem resV_eq_pull (d n : ℕ) (a : Hmod2 (CPtop (d + 1)) n) :
    (mvSequence (chartOpen d) (punctOpen d) (chartOpen_sup_punctOpen d)).resV n a
      = pull (punctIncl d) n a := by
  show (mvResV (chartOpen d) (punctOpen d) (chartOpen_sup_punctOpen d) n).hom a = _
  rw [mvResV_eq_pull]
  rfl

/-- Restriction to the punctured space is bijective in degree 2, for `d ≥ 1`.
The chart has no `H^2`, and the intersection is a sphere of dimension `2d+1`,
which is neither `1` nor `2`. -/
theorem bijective_resV_two (d : ℕ) (hd : 1 ≤ d) :
    Function.Bijective
      ((mvSequence (chartOpen d) (punctOpen d) (chartOpen_sup_punctOpen d)).resV 2) := by
  refine MVSequence.bijective_resV _ 1 ?_ ?_ ?_
  · exact fun a => (hasPointCohomology_chartSpace d).2 2 (by omega) a
  · exact fun w => (hasSphereCohomology_interSpace d).2.2 1 (by omega) (by omega) w
  · exact fun w => (hasSphereCohomology_interSpace d).2.2 2 (by omega) (by omega) w

theorem bijective_pull_punctIncl_two (d : ℕ) (hd : 1 ≤ d) :
    Function.Bijective (pull (punctIncl d) 2) := by
  have hb := bijective_resV_two d hd
  have heq : ⇑((mvSequence (chartOpen d) (punctOpen d) (chartOpen_sup_punctOpen d)).resV 2)
      = pull (punctIncl d) 2 :=
    funext (resV_eq_pull d 2)
  rwa [heq] at hb

/-- **The hyperplane inclusion is bijective on `H^2`**, for `d ≥ 1`. -/
theorem bijective_pull_cpIncl (d : ℕ) (hd : 1 ≤ d) :
    Function.Bijective (pull (cpIncl d) 2) := by
  have hfun : pull (cpIncl d) 2
      = (pull (cpInclP d) 2) ∘ (pull (punctIncl d) 2) :=
    funext fun a => pull_comp _ _ 2 a
  rw [hfun]
  exact Function.Bijective.comp (bijective_pull_cpInclP d 2)
    (bijective_pull_punctIncl_two d hd)

/-! ## 3. Stability -/

/-- **Stability of the degree-2 generator.**  The hyperplane inclusion pulls the
generator of `H^2(ℂP^{d+1}; F₂)` back to the generator of `H^2(ℂP^d; F₂)`.  No
orientation enters: a line over `F₂` has one nonzero element, so the only thing
to prove is that the pullback is not zero. -/
theorem pull_cpIncl_cpGen (d : ℕ) (hd : 1 ≤ d) :
    pull (cpIncl d) 2 (cpGen (d + 1) (by omega)) = cpGen d hd := by
  refine eq_cpGen_of_ne_zero hd ?_
  intro hzero
  refine cpGen_ne_zero (d + 1) (by omega) ?_
  refine (bijective_pull_cpIncl d hd).1 ?_
  rw [hzero, pull_zero]

end

end CPn
end CharClass
end K1Injectivity
