/-
Adapted from https://github.com/akopjan/HamSandwich (Apache License 2.0). Its files have no
copyright line. Copyright (c) 2026 Sauers for the changes.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.Singular.AlexanderWhitney
public import K1Injectivity.Singular.Chains

/-! # Cochain-level singular cup product (Alexander–Whitney formula) -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory AlgebraicTopology Limits K1Injectivity.Singular.AlexanderWhitney

namespace K1Injectivity.Singular

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

/-! ## 0. Singular simplices and cochains as concrete objects -/

/-- A singular `p`-cochain of `Z` with coefficients in the ring `R`: an `R`-linear
map from the singular chain group `C_p(Z) = ∐_{σ} R` to `R`. This is
definitionally the degree-`p` object of the singular cochain complex with
coefficients in `ModuleCat.of R R`. -/
abbrev singularCochainGroup (R : Type) [CommRing R] (Z : TopCat.{0}) (p : ℕ) :=
  (((singularChainComplexFunctor (ModuleCat.{0} R)).obj (ModuleCat.of R R)).obj Z).X p
    ⟶ ModuleCat.of R R

/-! ## 1. Evaluation of a cochain on a simplex -/

/-- Evaluate a singular `p`-cochain `φ` on a singular `p`-simplex `τ`, i.e. on the
basis chain `τ` (the image of `1 ∈ R` under the coproduct inclusion at `τ`). -/
noncomputable def cochainEval {R : Type} [CommRing R] {Z : TopCat.{0}} (p : ℕ)
    (φ : singularCochainGroup R Z p) (τ : singularSimplices Z p) : R :=
  φ.hom ((Sigma.ι (fun (_ : singularSimplices Z p) => ModuleCat.of R R) τ).hom (1 : R))

/-- **Cochain extensionality.** Two `p`-cochains are equal iff they agree on every
singular `p`-simplex. (The chain group is a coproduct of copies of `R`, so a map
out of it is determined by its values on the generators.) -/
theorem cochain_ext {R : Type} [CommRing R] {Z : TopCat.{0}} {p : ℕ}
    {φ ψ : singularCochainGroup R Z p}
    (h : ∀ τ, cochainEval p φ τ = cochainEval p ψ τ) : φ = ψ := by
  apply Sigma.hom_ext
  intro τ
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  change cochainEval p φ τ = cochainEval p ψ τ
  exact h τ

@[simp] theorem cochainEval_add {R : Type} [CommRing R] {Z : TopCat.{0}} (p : ℕ)
    (φ ψ : singularCochainGroup R Z p) (τ : singularSimplices Z p) :
    cochainEval p (φ + ψ) τ = cochainEval p φ τ + cochainEval p ψ τ := by
  unfold cochainEval; simp

@[simp] theorem cochainEval_smul {R : Type} [CommRing R] {Z : TopCat.{0}} (p : ℕ)
    (s : R) (φ : singularCochainGroup R Z p) (τ : singularSimplices Z p) :
    cochainEval p (s • φ) τ = s * cochainEval p φ τ := by
  unfold cochainEval; simp

@[simp] theorem cochainEval_zero {R : Type} [CommRing R] {Z : TopCat.{0}} (p : ℕ)
    (τ : singularSimplices Z p) :
    cochainEval p (0 : singularCochainGroup R Z p) τ = 0 := by
  unfold cochainEval; simp

/-! ## 2. The cochain cup product -/

/-- The **cochain-level cup product** `⌣ : C^p(Z; R) → C^q(Z; R) → C^{p+q}(Z; R)`,
defined by the Alexander–Whitney formula `(φ ⌣ ψ)(σ) = φ(front_p σ)·ψ(back_q σ)`.
Built degree-wise out of the singular-chain coproduct via `Limits.Sigma.desc`. -/
noncomputable def cochainCup {R : Type} [CommRing R] {Z : TopCat.{0}} (p q : ℕ)
    (φ : singularCochainGroup R Z p) (ψ : singularCochainGroup R Z q) :
    singularCochainGroup R Z (p + q) :=
  Sigma.desc (fun (σ : singularSimplices Z (p + q)) =>
    ModuleCat.ofHom ((cochainEval p φ (frontSimplex Z p q σ)
      * cochainEval q ψ (backSimplex Z p q σ)) • (LinearMap.id : R →ₗ[R] R)))

/-- **Defining formula of the cup product.** The value of `φ ⌣ ψ` on a singular
`(p+q)`-simplex `σ` is `φ(front_p σ) · ψ(back_q σ)`. -/
@[simp] theorem cochainCup_eval {R : Type} [CommRing R] {Z : TopCat.{0}} (p q : ℕ)
    (φ : singularCochainGroup R Z p) (ψ : singularCochainGroup R Z q)
    (σ : singularSimplices Z (p + q)) :
    cochainEval (p + q) (cochainCup p q φ ψ) σ
      = cochainEval p φ (frontSimplex Z p q σ) * cochainEval q ψ (backSimplex Z p q σ) := by
  show (cochainCup p q φ ψ).hom _ = _
  unfold cochainCup
  have h := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    (Sigma.ι_comp_desc (fun (σ : singularSimplices Z (p + q)) =>
      ModuleCat.ofHom ((cochainEval p φ (frontSimplex Z p q σ)
        * cochainEval q ψ (backSimplex Z p q σ)) • (LinearMap.id : R →ₗ[R] R))) σ)) (1 : R)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
  convert h using 1
  all_goals simp [cochainEval]
  all_goals rfl

/-! ### Bilinearity -/

/-- The cup product is additive in its left argument. -/
theorem cochainCup_add_left {R : Type} [CommRing R] {Z : TopCat.{0}} (p q : ℕ)
    (φ φ' : singularCochainGroup R Z p) (ψ : singularCochainGroup R Z q) :
    cochainCup p q (φ + φ') ψ = cochainCup p q φ ψ + cochainCup p q φ' ψ := by
  apply cochain_ext; intro σ
  simp only [cochainCup_eval, cochainEval_add]
  ring

/-- The cup product is additive in its right argument. -/
theorem cochainCup_add_right {R : Type} [CommRing R] {Z : TopCat.{0}} (p q : ℕ)
    (φ : singularCochainGroup R Z p) (ψ ψ' : singularCochainGroup R Z q) :
    cochainCup p q φ (ψ + ψ') = cochainCup p q φ ψ + cochainCup p q φ ψ' := by
  apply cochain_ext; intro σ
  simp only [cochainCup_eval, cochainEval_add]
  ring

/-- The cup product is `R`-linear in its left argument. -/
theorem cochainCup_smul_left {R : Type} [CommRing R] {Z : TopCat.{0}} (p q : ℕ)
    (s : R) (φ : singularCochainGroup R Z p) (ψ : singularCochainGroup R Z q) :
    cochainCup p q (s • φ) ψ = s • cochainCup p q φ ψ := by
  apply cochain_ext; intro σ
  simp only [cochainCup_eval, cochainEval_smul]
  ring

/-- The cup product is `R`-linear in its right argument. -/
theorem cochainCup_smul_right {R : Type} [CommRing R] {Z : TopCat.{0}} (p q : ℕ)
    (s : R) (φ : singularCochainGroup R Z p) (ψ : singularCochainGroup R Z q) :
    cochainCup p q φ (s • ψ) = s • cochainCup p q φ ψ := by
  apply cochain_ext; intro σ
  simp only [cochainCup_eval, cochainEval_smul]
  ring

@[simp] theorem cochainCup_zero_left {R : Type} [CommRing R] {Z : TopCat.{0}} (p q : ℕ)
    (ψ : singularCochainGroup R Z q) :
    cochainCup p q (0 : singularCochainGroup R Z p) ψ = 0 := by
  apply cochain_ext; intro σ
  simp [cochainCup_eval, cochainEval_zero]

@[simp] theorem cochainCup_zero_right {R : Type} [CommRing R] {Z : TopCat.{0}} (p q : ℕ)
    (φ : singularCochainGroup R Z p) :
    cochainCup p q φ (0 : singularCochainGroup R Z q) = 0 := by
  apply cochain_ext; intro σ
  simp [cochainCup_eval, cochainEval_zero]

/-! ## 3. Pullback of cochains and naturality of the cup product -/

/-- The pullback `f^*` of a singular `p`-cochain along a continuous map
`f : X ⟶ Y`, i.e. precomposition with the induced singular chain map. -/
noncomputable def cochainPullback {R : Type} [CommRing R] {X Y : TopCat.{0}}
    (f : X ⟶ Y) (p : ℕ) (φ : singularCochainGroup R Y p) : singularCochainGroup R X p :=
  (((singularCochainComplexFunctor R (ModuleCat.of R R)).map f.op).f p).hom φ

/-- The singular chain map sends the generator at a simplex `τ` to the generator at
its pushforward `f ∘ τ`. -/
theorem chainmap_generator {R : Type} [CommRing R] {X Y : TopCat.{0}} (f : X ⟶ Y)
    (n : ℕ) (τ : singularSimplices X n) :
    (Sigma.ι (fun (_ : singularSimplices X n) => ModuleCat.of R R) τ)
      ≫ ((((singularChainComplexFunctor (ModuleCat.{0} R)).obj (ModuleCat.of R R)).map f).f n)
      = Sigma.ι (fun (_ : singularSimplices Y n) => ModuleCat.of R R)
          ((TopCat.toSSet.map f).app (Opposite.op (SimplexCategory.mk n)) τ) := by
  change (TopCat.toSSet.obj X).ιChainComplex τ ≫
      (SSet.chainComplexMap (TopCat.toSSet.map f) (ModuleCat.of R R)).f n =
    (TopCat.toSSet.obj Y).ιChainComplex ((TopCat.toSSet.map f).app _ τ)
  exact SSet.ι_chainComplexMap_f (TopCat.toSSet.obj X) (TopCat.toSSet.obj Y)
    (TopCat.toSSet.map f) (ModuleCat.of R R) τ

/-- **Pullback evaluation.** `(f^* φ)(τ) = φ(f ∘ τ)`. -/
theorem cochainPullback_eval {R : Type} [CommRing R] {X Y : TopCat.{0}} (f : X ⟶ Y)
    (p : ℕ) (φ : singularCochainGroup R Y p) (τ : singularSimplices X p) :
    cochainEval p (cochainPullback f p φ) τ
      = cochainEval p φ ((TopCat.toSSet.map f).app (Opposite.op (SimplexCategory.mk p)) τ) := by
  unfold cochainEval cochainPullback
  have hpb : (((singularCochainComplexFunctor R (ModuleCat.of R R)).map f.op).f p).hom φ
      = (((singularChainComplexFunctor (ModuleCat.{0} R)).obj (ModuleCat.of R R)).map f).f p ≫ φ :=
    rfl
  rw [hpb]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  congr 1
  have := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (chainmap_generator f p τ (R := R))) (1 : R)
  convert this using 1
  all_goals simp [ModuleCat.hom_comp, LinearMap.comp_apply]
  all_goals rfl

/-- **Naturality of the cup product (cochain level).**
`f^*(φ ⌣ ψ) = (f^* φ) ⌣ (f^* ψ)`. This is the cochain-level substrate for the
eventual cohomology-level `f^*(a ⌣ b) = f^* a ⌣ f^* b`. -/
theorem cochainCup_naturality {R : Type} [CommRing R] {X Y : TopCat.{0}} (f : X ⟶ Y)
    (p q : ℕ) (φ : singularCochainGroup R Y p) (ψ : singularCochainGroup R Y q) :
    cochainPullback f (p + q) (cochainCup p q φ ψ)
      = cochainCup p q (cochainPullback f p φ) (cochainPullback f q ψ) := by
  apply cochain_ext; intro σ
  rw [cochainCup_eval, cochainPullback_eval, cochainCup_eval,
    cochainPullback_eval, cochainPullback_eval,
    frontSimplex_naturality f p q σ, backSimplex_naturality f p q σ]

/-! ## 4. The unit cochain and right unitality -/

/-- The **unit cochain** `1 ∈ C^0(Z; R)`: the augmentation cochain taking the
value `1` on every singular `0`-simplex. -/
noncomputable def cochainOne {R : Type} [CommRing R] {Z : TopCat.{0}} :
    singularCochainGroup R Z 0 :=
  Sigma.desc (fun _ => 𝟙 (ModuleCat.of R R))

@[simp] theorem cochainOne_eval {R : Type} [CommRing R] {Z : TopCat.{0}}
    (τ : singularSimplices Z 0) : cochainEval 0 (cochainOne (R := R) (Z := Z)) τ = 1 := by
  unfold cochainEval cochainOne
  have h := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    (Sigma.ι_comp_desc (fun (_ : singularSimplices Z 0) => 𝟙 (ModuleCat.of R R)) τ)) (1 : R)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
  exact h.trans (by simp)

/-- The front `p`-face inclusion with empty back part is the identity, so the front
`p`-face of a `p`-simplex is the simplex itself. -/
@[simp] theorem frontSimplex_q_zero {Z : TopCat.{0}} (p : ℕ)
    (σ : singularSimplices Z (p + 0)) :
    frontSimplex Z p 0 σ = σ := by
  have hf : frontFace p 0 = 𝟙 (SimplexCategory.mk p) := by
    ext x : 3
    apply Fin.ext
    rfl
  unfold frontSimplex
  rw [hf]
  simp

/-- **Right unitality.** `φ ⌣ 1 = φ`. -/
@[simp] theorem cochainCup_one {R : Type} [CommRing R] {Z : TopCat.{0}} (p : ℕ)
    (φ : singularCochainGroup R Z p) :
    cochainCup p 0 φ (cochainOne (R := R) (Z := Z)) = φ := by
  apply cochain_ext; intro σ
  rw [cochainCup_eval, cochainOne_eval, mul_one, frontSimplex_q_zero]
  rfl

end K1Injectivity.Singular

/-!  -/
