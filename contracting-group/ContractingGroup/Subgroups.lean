/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ContractingGroup.Defs
import Mathlib.Data.Set.Disjoint
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Image
import Mathlib.Tactic.Common

/-!
# Amenable groups, the Haagerup property and spectral gaps: subgroups

Let `f` be an injective homomorphism from a group `H` to a group `G`.

* If `G` is amenable, then so is `H` (`IsAmenable.of_injective`), and if `G` has the Haagerup property, then so has `H`
  (`HasHaagerupProperty.of_injective`). Both are well known.
* If `H` has a spectral gap in its mixing representations for a set `T`, then `G` has one for every set that contains `f T`
  (`HasMixingGap.of_injective`).

So a group that contains a subgroup which is far from amenable is far from amenable itself.
-/

@[expose] public section

set_option autoImplicit false

namespace ContractingGroup

variable {G H : Type*} [Group G] [Group H]

/-- Subgroups of amenable groups are amenable. Choose one element in every coset `f H * g`. Then every `g` is `f (p g)` times
the chosen element of its coset, and the measure of a set `A` in `H` is the measure of the set of all `g` with `p g` in `A`. -/
theorem IsAmenable.of_injective (hG : IsAmenable G) (f : H →* G) (hf : Function.Injective f) : IsAmenable H := by
  obtain ⟨m⟩ := hG
  obtain ⟨p, hp⟩ : ∃ p : G → H, ∀ (h : H) (g : G), p (f h * g) = h * p g := by
    have h1 : ∀ (k : H) (g : G), (fun x => ∃ h : H, f h * x = f k * g) = fun x => ∃ h : H, f h * x = g := by
      intro k g
      refine funext fun x => propext ⟨?_, ?_⟩
      · rintro ⟨h, e⟩
        exact ⟨k⁻¹ * h, by rw [map_mul, map_inv, mul_assoc, e, inv_mul_cancel_left]⟩
      · rintro ⟨h, e⟩
        exact ⟨k * h, by rw [map_mul, mul_assoc, e]⟩
    -- `r g` is the chosen element of the coset of `g`
    obtain ⟨r, hr, hr'⟩ : ∃ r : G → G, (∀ g, ∃ h : H, f h * r g = g) ∧ ∀ (k : H) (g : G), r (f k * g) = r g :=
      ⟨fun g => Classical.epsilon fun x => ∃ h : H, f h * x = g,
        fun g => Classical.epsilon_spec (p := fun x => ∃ h : H, f h * x = g) ⟨g, 1, by rw [map_one, one_mul]⟩,
        fun k g => congrArg (fun q : G → Prop => Classical.epsilon q) (h1 k g)⟩
    choose p hp using hr
    refine ⟨p, fun k g => hf (mul_right_cancel (b := r g) ?_)⟩
    have h3 := hp (f k * g)
    rw [hr'] at h3
    rw [h3, map_mul, mul_assoc, hp]
  refine ⟨⟨fun A => m.measure (p ⁻¹' A), fun A => m.nonneg _, ?_, fun A B hAB => ?_, fun h A => ?_⟩⟩
  · show m.measure (p ⁻¹' Set.univ) = 1
    rw [Set.preimage_univ, m.measure_univ]
  · show m.measure (p ⁻¹' (A ∪ B)) = m.measure (p ⁻¹' A) + m.measure (p ⁻¹' B)
    rw [Set.preimage_union]
    exact m.additive _ _ (Disjoint.preimage p hAB)
  · have h1 : p ⁻¹' ((fun x => h * x) '' A) = (fun x => f h * x) '' (p ⁻¹' A) := by
      refine Set.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩
      · obtain ⟨a, ha, e⟩ := (Set.mem_image _ _ _).1 (Set.mem_preimage.1 hx)
        have e' : h * a = p x := e
        have h2 : p ((f h)⁻¹ * x) = a := by rw [← map_inv, hp, ← e', inv_mul_cancel_left]
        refine (Set.mem_image _ _ _).2 ⟨(f h)⁻¹ * x, Set.mem_preimage.2 ?_, mul_inv_cancel_left _ _⟩
        rw [h2]
        exact ha
      · obtain ⟨y, hy, e⟩ := (Set.mem_image _ _ _).1 hx
        have e' : f h * y = x := e
        refine Set.mem_preimage.2 ((Set.mem_image _ _ _).2 ⟨p y, Set.mem_preimage.1 hy, ?_⟩)
        rw [← e', hp]
    show m.measure (p ⁻¹' ((fun x => h * x) '' A)) = m.measure (p ⁻¹' A)
    rw [h1, m.invariant]

/-- Subgroups of groups with the Haagerup property have it. -/
theorem HasHaagerupProperty.of_injective (hG : HasHaagerupProperty G) (f : H →* G) (hf : Function.Injective f) :
    HasHaagerupProperty H := by
  obtain ⟨E, _, _, _, π, b, hb, hproper⟩ := hG
  refine ⟨E, ‹_›, ‹_›, ‹_›, π.comp f, fun g => b (f g), fun g k => ?_, fun R => ?_⟩
  · show b (f (g * k)) = b (f g) + π (f g) (b (f k))
    rw [map_mul]
    exact hb (f g) (f k)
  · exact ((hproper R).preimage hf.injOn).subset fun g hg => hg

/-- A spectral gap of a subgroup is one of the group. -/
theorem HasMixingGap.of_injective {T : Set H} (hT : HasMixingGap T) (f : H →* G) (hf : Function.Injective f) {S : Set G}
    (hTS : ∀ t ∈ T, f t ∈ S) : HasMixingGap S := by
  obtain ⟨d, hd, h⟩ := hT
  refine ⟨d, hd, fun E _ _ _ π hπ x => ?_⟩
  have h1 : IsMixing (π.comp f) := fun y z ε hε => ((hπ y z ε hε).preimage hf.injOn).subset fun g hg => hg
  obtain ⟨t, ht, h2⟩ := h E (π.comp f) h1 x
  exact ⟨f t, hTS t ht, h2⟩

end ContractingGroup
