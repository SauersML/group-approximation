import Mathlib.CategoryTheory.Localization.LocalizerMorphism

/-!
# Morphisms in a localization that are roofs, and localized equivalences

Let `W` be a class of morphisms that contains the identities, is closed under composition, and is
stable under base change in the weak sense (every pair `f : X ⟶ Z`, `p : Y ⟶ Z` with `p` in `W` can
be completed to a commutative square with the opposite side of `p` in `W`). Then every morphism in
the localization is a roof `p⁻¹ q` with `p` in `W` (`exists_roof`). This is one half of the calculus
of fractions of Gabriel and Zisman; the second half, which says when two roofs are equal, is not
needed and is not assumed, so Mathlib's `HasRightCalculusOfFractions` does not apply.

If a functor `Φ` that respects such classes induces an equivalence of the localizations, then each
morphism `g : Φ X ⟶ Φ Y` agrees in the localization with a roof that comes from the source
(`exists_roof_of_isLocalizedEquivalence`).
-/

set_option autoImplicit false

open CategoryTheory

namespace Simpson

universe v₁ v₂ u₁ u₂

section

variable {C : Type u₁} [Category.{v₁} C] (W : MorphismProperty C)

/-- The weak form of stability under base change. -/
def OreCondition : Prop :=
  ∀ ⦃X Y Z : C⦄ (f : X ⟶ Z) (p : Y ⟶ Z), W p →
    ∃ (T : C) (p' : T ⟶ X) (f' : T ⟶ Y), W p' ∧ p' ≫ f = f' ≫ p

variable {W}

/-- **Every morphism in the localization is a roof.** -/
theorem exists_roof [W.IsStableUnderComposition] [W.ContainsIdentities] (ore : OreCondition W)
    {X Y : C} (φ : W.Q.obj X ⟶ W.Q.obj Y) :
    ∃ (E : C) (p : E ⟶ X) (q : E ⟶ Y), W p ∧ W.Q.map p ≫ φ = W.Q.map q := by
  let P : MorphismProperty W.Localization := fun A B φ =>
    ∀ (X Y : C) (hA : W.Q.obj X = A) (hB : W.Q.obj Y = B),
      ∃ (E : C) (p : E ⟶ X) (q : E ⟶ Y),
        W p ∧ W.Q.map p ≫ eqToHom hA ≫ φ = W.Q.map q ≫ eqToHom hB
  have hP : P.IsStableUnderComposition := by
    constructor
    intro A B D φ ψ hφ hψ X Z hA hD
    obtain ⟨Y, hB⟩ : ∃ Y, W.Q.obj Y = B :=
      ⟨_, (Localization.Construction.objEquiv W).apply_symm_apply B⟩
    obtain ⟨E, p, q, hp, e⟩ := hφ X Y hA hB
    obtain ⟨E', p', q', hp', e'⟩ := hψ Y Z hB hD
    obtain ⟨T, r, s, hr, h⟩ := ore q p' hp'
    subst hA
    subst hB
    subst hD
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at e e' ⊢
    refine ⟨T, r ≫ p, s ≫ q', W.comp_mem _ _ hr hp, ?_⟩
    calc W.Q.map (r ≫ p) ≫ φ ≫ ψ = W.Q.map r ≫ (W.Q.map p ≫ φ) ≫ ψ := by
          simp only [Functor.map_comp, Category.assoc]
      _ = W.Q.map (r ≫ q) ≫ ψ := by rw [e, Functor.map_comp, Category.assoc]
      _ = W.Q.map s ≫ W.Q.map p' ≫ ψ := by rw [h, Functor.map_comp, Category.assoc]
      _ = W.Q.map (s ≫ q') := by rw [e', Functor.map_comp]
  have top : P = ⊤ := by
    refine Localization.Construction.morphismProperty_eq_top P (fun X' Y' f X Y hA hB => ?_)
      (fun X' Y' w hw X Y hA hB => ?_)
    · obtain rfl : X = X' := (Localization.Construction.objEquiv W).injective hA
      obtain rfl : Y = Y' := (Localization.Construction.objEquiv W).injective hB
      refine ⟨X, 𝟙 X, f, W.id_mem X, ?_⟩
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id, Functor.map_id]
    · obtain rfl : X = Y' := (Localization.Construction.objEquiv W).injective hA
      obtain rfl : Y = X' := (Localization.Construction.objEquiv W).injective hB
      refine ⟨Y, w, 𝟙 Y, hw, ?_⟩
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id, Functor.map_id]
      exact (Localization.Construction.wIso w hw).hom_inv_id
  have h : P φ := by
    rw [top]
    exact MorphismProperty.top_apply φ
  obtain ⟨E, p, q, hp, e⟩ := h X Y rfl rfl
  refine ⟨E, p, q, hp, ?_⟩
  simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using e

end

section

variable {C₁ : Type u₁} [Category.{v₁} C₁] {C₂ : Type u₂} [Category.{v₂} C₂]
  {W₁ : MorphismProperty C₁} {W₂ : MorphismProperty C₂}

/-- **An equivalence is full, and every morphism is a roof.** If `Φ` induces an equivalence of the
localizations, then every morphism `g : Φ X ⟶ Φ Y` agrees in the localization with a roof
`Φ p`, `Φ q`, where `p : E ⟶ X` is in `W₁`. -/
theorem exists_roof_of_isLocalizedEquivalence [W₁.IsStableUnderComposition]
    [W₁.ContainsIdentities] (ore : OreCondition W₁) (Φ : LocalizerMorphism W₁ W₂)
    (h : Φ.IsLocalizedEquivalence) {X Y : C₁} (g : Φ.functor.obj X ⟶ Φ.functor.obj Y) :
    ∃ (E : C₁) (p : E ⟶ X) (q : E ⟶ Y), W₁ p ∧
      W₂.Q.map (Φ.functor.map p ≫ g) = W₂.Q.map (Φ.functor.map q) := by
  let G := Φ.localizedFunctor W₁.Q W₂.Q
  have : G.IsEquivalence := h.isEquivalence
  obtain ⟨a, ha⟩ : ∃ a : ∀ X, W₂.Q.obj (Φ.functor.obj X) ≅ G.obj (W₁.Q.obj X),
      ∀ {X Y : C₁} (f : X ⟶ Y),
        W₂.Q.map (Φ.functor.map f) ≫ (a Y).hom = (a X).hom ≫ G.map (W₁.Q.map f) :=
    ⟨fun X => (CatCommSq.iso Φ.functor W₁.Q W₂.Q G).app X,
      fun f => (CatCommSq.iso Φ.functor W₁.Q W₂.Q G).hom.naturality f⟩
  obtain ⟨φ, hφ⟩ := G.map_surjective ((a X).inv ≫ W₂.Q.map g ≫ (a Y).hom)
  obtain ⟨E, p, q, hp, e⟩ := exists_roof ore φ
  refine ⟨E, p, q, hp, ?_⟩
  have k : G.map (W₁.Q.map p) ≫ (a X).inv ≫ W₂.Q.map g ≫ (a Y).hom = G.map (W₁.Q.map q) := by
    rw [← hφ, ← G.map_comp, e]
  rw [← cancel_mono (a Y).hom]
  calc W₂.Q.map (Φ.functor.map p ≫ g) ≫ (a Y).hom
      = (W₂.Q.map (Φ.functor.map p) ≫ (a X).hom) ≫ (a X).inv ≫ W₂.Q.map g ≫ (a Y).hom := by
        rw [Category.assoc, Iso.hom_inv_id_assoc, Functor.map_comp, Category.assoc]
    _ = (a E).hom ≫ G.map (W₁.Q.map q) := by rw [ha p, Category.assoc, k]
    _ = W₂.Q.map (Φ.functor.map q) ≫ (a Y).hom := (ha q).symm

end

end Simpson
