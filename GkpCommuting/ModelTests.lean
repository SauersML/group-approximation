/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import GkpCommuting.Solution

/-!
# Tests of the definitions

* A finite group is sofic, and its action on itself by left multiplication is sofic.
* The trivial action of a group on a point is sofic.
* The empty set is never an orbit approximation, and one point is not an orbit approximation of the
  action of `Sym(2)` on two points.
* One point does not separate an element of a group from `1`.
* The combined action of two actions is `(g, h) ↦ α₁(g) α₂(h)`.
* If the combined action is sofic, then so are the two actions. So the direction of Question 4.2
  that fails is the other one.
-/

set_option autoImplicit false

namespace GkpCommuting

/-- A finite group acting on itself by left multiplication is a sofic action: the charts are
`x ↦ s⁻¹ x`. -/
theorem isSoficAction_toPermHom_self (G : Type) [Group G] [Fintype G] [DecidableEq G] :
    IsSoficAction (MulAction.toPermHom G G) := by
  intro F E ε hε
  refine ⟨⟨G, inferInstance, inferInstance⟩, MulAction.toPermHom G G, map_one _, ?_,
    G, inferInstance, Finset.univ, (fun (s : G) (x : E) => s⁻¹ * (x : G)), ?_, ?_, ?_⟩
  · intro g _ k _
    rw [map_mul]
    simpa [hammingDist] using hε
  · have hn : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨1⟩)
    have hpos := mul_pos hε hn
    show (1 - ε) * (Fintype.card G : ℝ) < ((Finset.univ : Finset G).card : ℝ)
    rw [Finset.card_univ]
    linarith
  · intro s _ x y hxy
    exact Subtype.ext (mul_left_cancel hxy)
  · intro s _ g _ x hx _ hgx
    simp [mul_assoc]

/-- A finite group is sofic. -/
theorem isSoficGroup_of_finite (G : Type) [Group G] [Finite G] : IsSoficGroup G :=
  HasFiniteImages.isSoficGroup fun _ hg => ⟨G, inferInstance, inferInstance, MonoidHom.id G, hg⟩

/-- The trivial action on one point is sofic. -/
theorem isSoficAction_trivial (G : Type) [Group G] :
    IsSoficAction (1 : G →* Equiv.Perm Unit) := by
  intro F E ε hε
  refine ⟨⟨Unit, inferInstance, inferInstance⟩, fun _ => 1, rfl, ?_, Unit, inferInstance,
    Finset.univ, fun _ _ => (), ?_, ?_, ?_⟩
  · intro g _ k _
    simpa [hammingDist] using hε
  · show (1 - ε) * (Fintype.card Unit : ℝ) < ((Finset.univ : Finset Unit).card : ℝ)
    rw [Finset.card_univ, Fintype.card_unit, Nat.cast_one]
    linarith
  · intro s _ x y _
    exact Subtype.ext (Subsingleton.elim _ _)
  · intro s _ g _ x hx _ hgx
    rfl

/-- The empty set is not an orbit approximation of any action. -/
theorem not_isOrbitApproximation_empty {G X : Type} [Group G] (α : G →* Equiv.Perm X)
    (φ : G → Equiv.Perm Empty) (F : Finset G) (E : Finset X) (ε : ℝ) :
    ¬ IsOrbitApproximation α (A := ⟨Empty, inferInstance, inferInstance⟩) φ F E ε := by
  rintro ⟨B, _, S, π, hcard, -⟩
  have h1 : S.card = 0 := Finset.card_eq_zero.mpr (Finset.eq_empty_of_isEmpty (α := Empty) S)
  have h2 : (1 - ε) * (Fintype.card Empty : ℝ) < (S.card : ℝ) := hcard
  rw [h1, Fintype.card_empty, Nat.cast_zero, mul_zero] at h2
  exact lt_irrefl _ h2

/-- One point is not an orbit approximation of the action of `Sym(2)` on two points: its chart would
have to identify the two points. -/
theorem not_isOrbitApproximation_onePoint (ε : ℝ) (hε : ε < 1) :
    ¬ IsOrbitApproximation (MonoidHom.id (Equiv.Perm (Fin 2)))
      (A := ⟨Unit, inferInstance, inferInstance⟩) (fun _ => 1) {Equiv.swap 0 1}
      Finset.univ ε := by
  rintro ⟨B, _, S, π, hcard, hinj, hequiv⟩
  have hS : S.Nonempty := by
    rcases S.eq_empty_or_nonempty with h0 | h0
    · rw [h0, Finset.card_empty, Nat.cast_zero] at hcard
      exact absurd hcard (not_lt.mpr (mul_nonneg (by linarith) (Nat.cast_nonneg _)))
    · exact h0
  obtain ⟨s, hs⟩ := hS
  have key := hequiv s hs (Equiv.swap 0 1) (Finset.mem_singleton_self _) 0
    (Finset.mem_univ _) hs (Finset.mem_univ _)
  have hv : (0 : Fin 2) = (MonoidHom.id (Equiv.Perm (Fin 2))) (Equiv.swap 0 1)⁻¹ 0 :=
    congrArg Subtype.val (hinj s hs key)
  have h10 : (MonoidHom.id (Equiv.Perm (Fin 2))) (Equiv.swap 0 1)⁻¹ (0 : Fin 2) = 1 := by
    simp [Equiv.swap_inv]
  rw [h10] at hv
  exact absurd hv (by decide)

/-- One point does not separate an element of a group from `1`. -/
theorem onePoint_not_separated {G : Type} [Group G] (φ : G → Equiv.Perm Unit) (g : G) :
    ¬ 0 < hammingDist ⟨Unit, inferInstance, inferInstance⟩ 1 (φ g) := by
  have hempty : (Finset.univ.filter fun a : Unit => (1 : Equiv.Perm Unit) a ≠ φ g a) = ∅ :=
    Finset.filter_false_of_mem fun a _ => not_not.mpr (Subsingleton.elim _ _)
  show ¬ 0 < ((Finset.univ.filter fun a : Unit =>
    (1 : Equiv.Perm Unit) a ≠ φ g a).card : ℝ) / Fintype.card Unit
  rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
  exact lt_irrefl 0

/-- The formula for the combined action. -/
theorem combinedActionPair_apply {G₁ G₂ X : Type} [Group G₁] [Group G₂] (α₁ : G₁ →* Equiv.Perm X)
    (α₂ : G₂ →* Equiv.Perm X) (hcomm : ∀ (g : G₁) (h : G₂), Commute (α₁ g) (α₂ h)) (g : G₁)
    (h : G₂) (x : X) : combinedActionPair α₁ α₂ hcomm (g, h) x = α₁ g (α₂ h x) := rfl

/-- The restriction of a sofic action along a homomorphism is sofic. -/
theorem isSoficAction_comp {G H X : Type} [Group G] [Group H] {α : G →* Equiv.Perm X}
    (h : IsSoficAction α) (f : H →* G) : IsSoficAction (α.comp f) := by
  classical
  intro F E ε hε
  obtain ⟨A, φ, hunit, hmul, B, hB, S, π, hcard, hinj, hequiv⟩ := h (F.image f) E ε hε
  refine ⟨A, fun g => φ (f g), ?_, ?_, B, hB, S, π, hcard, hinj, ?_⟩
  · show φ (f 1) = 1
    rw [map_one]
    exact hunit
  · intro g hg k hk
    show hammingDist A (φ (f (g * k))) (φ (f g) * φ (f k)) < ε
    rw [map_mul]
    exact hmul (f g) (Finset.mem_image_of_mem _ hg) (f k) (Finset.mem_image_of_mem _ hk)
  · intro s hs g hg x hx hgs hgx
    have e : (α.comp f) g⁻¹ x = α (f g)⁻¹ x := by
      rw [MonoidHom.comp_apply, map_inv f]
    have hgx' : α (f g)⁻¹ x ∈ E := by
      rw [← e]
      exact hgx
    have key := hequiv s hs (f g) (Finset.mem_image_of_mem _ hg) x hx hgs hgx'
    exact key.trans (congrArg (π s) (Subtype.ext e.symm))

/-- If the combined action is sofic, then the first action is sofic. -/
theorem left_isSofic_of_combined {G₁ G₂ X : Type} [Group G₁] [Group G₂] (α₁ : G₁ →* Equiv.Perm X)
    (α₂ : G₂ →* Equiv.Perm X) (hcomm : ∀ (g : G₁) (h : G₂), Commute (α₁ g) (α₂ h))
    (h : IsSoficAction (combinedActionPair α₁ α₂ hcomm)) : IsSoficAction α₁ := by
  have h1 := isSoficAction_comp h (MonoidHom.inl G₁ G₂)
  have h2 : (combinedActionPair α₁ α₂ hcomm).comp (MonoidHom.inl G₁ G₂) = α₁ := by
    refine MonoidHom.ext fun g => Equiv.ext fun x => ?_
    show α₁ g (α₂ 1 x) = α₁ g x
    rw [map_one]
    rfl
  rw [h2] at h1
  exact h1

/-- If the combined action is sofic, then the second action is sofic. -/
theorem right_isSofic_of_combined {G₁ G₂ X : Type} [Group G₁] [Group G₂] (α₁ : G₁ →* Equiv.Perm X)
    (α₂ : G₂ →* Equiv.Perm X) (hcomm : ∀ (g : G₁) (h : G₂), Commute (α₁ g) (α₂ h))
    (h : IsSoficAction (combinedActionPair α₁ α₂ hcomm)) : IsSoficAction α₂ := by
  have h1 := isSoficAction_comp h (MonoidHom.inr G₁ G₂)
  have h2 : (combinedActionPair α₁ α₂ hcomm).comp (MonoidHom.inr G₁ G₂) = α₂ := by
    refine MonoidHom.ext fun g => Equiv.ext fun x => ?_
    show α₁ 1 (α₂ g x) = α₂ g x
    rw [map_one]
    rfl
  rw [h2] at h1
  exact h1

end GkpCommuting
