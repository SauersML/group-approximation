/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Extending a map from one closed piece to the whole space

A group `W` acts on `P` and on `Y` by homeomorphisms (`φ` and `ψ`). A continuous map `b` is given on
a closed set `D ⊆ P` whose images cover `P`. If `b` respects those elements of `W` that carry a
point of `D` to a point of `D`, and if every point of `D` has a neighbourhood that is covered by `D`
and one of its images, then `b` extends to a continuous map `extend : P → Y` with
`extend (φ g z) = ψ g (extend z)`.

* `continuous_extend`, `extend_map`: the extension is continuous and equivariant.
* `extend_eq_iff`: if the fibres of `b` come from `W`, then the fibres of the extension are the
  orbits of the group of those elements that act trivially on `Y`.
* `isQuotientMap_extend`: it is a quotient map, if `b` is closed and `Y` is covered by the image of
  `b` and one translate.
-/

@[expose] public section

set_option autoImplicit false

open Topology

namespace LochNessFiniteQuotients.HalfPlane

variable {P Y W : Type*} [TopologicalSpace P] [TopologicalSpace Y] [Group W]

section Action

variable (φ : W →* (P ≃ₜ P))

theorem map_mul_apply (g k : W) (z : P) : φ (g * k) z = φ g (φ k z) := by
  rw [map_mul, Homeomorph.mul_apply]

theorem map_inv_apply_self (g : W) (z : P) : φ g⁻¹ (φ g z) = z := by
  rw [← map_mul_apply, inv_mul_cancel, map_one, Homeomorph.one_apply]

theorem map_apply_inv_self (g : W) (z : P) : φ g (φ g⁻¹ z) = z := by
  rw [← map_mul_apply, mul_inv_cancel, map_one, Homeomorph.one_apply]

end Action

/-- The piece `D` is closed, the map `b` on it is continuous and respects the two actions, and the
images of `D` cover `P`. Near each of its points `D` and one of its images fill a neighbourhood. -/
structure Piece (φ : W →* (P ≃ₜ P)) (ψ : W →* (Y ≃ₜ Y)) (D : Set P) (b : D → Y) : Prop where
  isClosed : IsClosed D
  continuous : Continuous b
  exists_mem : ∀ z, ∃ g, φ g z ∈ D
  compat : ∀ (g : W) (d d' : D), φ g d.1 = d'.1 → b d' = ψ g (b d)
  nhds : ∀ d ∈ D, ∃ g, D ∪ φ g ⁻¹' D ∈ 𝓝 d

namespace Piece

variable {φ : W →* (P ≃ₜ P)} {ψ : W →* (Y ≃ₜ Y)} {D : Set P} {b : D → Y}

/-- The equivariant extension of `b`. -/
noncomputable def extend (h : Piece φ ψ D b) (z : P) : Y :=
  ψ (h.exists_mem z).choose⁻¹ (b ⟨_, (h.exists_mem z).choose_spec⟩)

/-- The value may be computed with any element that carries the point into `D`. -/
theorem extend_eq (h : Piece φ ψ D b) (g : W) (z : P) (hg : φ g z ∈ D) :
    h.extend z = ψ g⁻¹ (b ⟨φ g z, hg⟩) := by
  obtain ⟨k, hk, e⟩ : ∃ k, ∃ hk : φ k z ∈ D, h.extend z = ψ k⁻¹ (b ⟨φ k z, hk⟩) :=
    ⟨_, (h.exists_mem z).choose_spec, rfl⟩
  have h1 : φ (g * k⁻¹) (φ k z) = φ g z := by rw [map_mul_apply, map_inv_apply_self]
  rw [e, h.compat (g * k⁻¹) ⟨φ k z, hk⟩ ⟨φ g z, hg⟩ h1, ← map_mul_apply, inv_mul_cancel_left]

theorem extend_map (h : Piece φ ψ D b) (g : W) (z : P) :
    h.extend (φ g z) = ψ g (h.extend z) := by
  obtain ⟨k, hk⟩ := h.exists_mem (φ g z)
  have hk' : φ (k * g) z ∈ D := by
    rw [map_mul_apply]
    exact hk
  have e : (⟨φ k (φ g z), hk⟩ : D) = ⟨φ (k * g) z, hk'⟩ := Subtype.ext (map_mul_apply φ k g z).symm
  rw [h.extend_eq k _ hk, h.extend_eq (k * g) z hk', e, ← map_mul_apply, mul_inv_rev,
    mul_inv_cancel_left]

theorem extend_of_mem (h : Piece φ ψ D b) (d : D) : h.extend d.1 = b d := by
  have h1 : φ 1 d.1 ∈ D := by
    rw [map_one, Homeomorph.one_apply]
    exact d.2
  rw [h.extend_eq 1 d.1 h1, h.compat 1 d ⟨_, h1⟩ rfl, map_inv_apply_self]

/-! ### Continuity -/

theorem continuousOn_extend (h : Piece φ ψ D b) : ContinuousOn h.extend D := by
  rw [continuousOn_iff_continuous_domRestrict]
  have h1 : D.domRestrict h.extend = b := funext h.extend_of_mem
  rw [h1]
  exact h.continuous

theorem continuousOn_extend_preimage (h : Piece φ ψ D b) (g : W) :
    ContinuousOn h.extend (φ g ⁻¹' D) := by
  have h1 : ContinuousOn (fun z => h.extend (φ g z)) (φ g ⁻¹' D) :=
    h.continuousOn_extend.comp (φ g).continuous.continuousOn fun _ hz => hz
  refine ((ψ g⁻¹).continuous.comp_continuousOn h1).congr fun z _ => ?_
  change h.extend z = ψ g⁻¹ (h.extend (φ g z))
  rw [h.extend_map, map_inv_apply_self]

theorem continuousAt_extend (h : Piece φ ψ D b) {d : P} (hd : d ∈ D) :
    ContinuousAt h.extend d := by
  obtain ⟨g, hg⟩ := h.nhds d hd
  exact (h.continuousOn_extend.union_of_isClosed (h.continuousOn_extend_preimage g) h.isClosed
    (h.isClosed.preimage (φ g).continuous)).continuousAt hg

theorem continuous_extend (h : Piece φ ψ D b) : Continuous h.extend := by
  rw [continuous_iff_continuousAt]
  intro z
  obtain ⟨g, hg⟩ := h.exists_mem z
  have h1 : h.extend = ψ g⁻¹ ∘ (h.extend ∘ φ g) := by
    funext w
    change h.extend w = ψ g⁻¹ (h.extend (φ g w))
    rw [h.extend_map, map_inv_apply_self]
  have h2 : ContinuousAt (h.extend ∘ φ g) z :=
    ContinuousAt.comp (h.continuousAt_extend hg) (φ g).continuous.continuousAt
  rw [h1]
  exact ContinuousAt.comp (ψ g⁻¹).continuous.continuousAt h2

/-! ### Fibres and the quotient topology -/

/-- If the fibres of `b` come from `W`, then two points have the same image exactly when an element
that acts trivially on `Y` carries one to the other. -/
theorem extend_eq_iff (h : Piece φ ψ D b)
    (hf : ∀ (g : W) (d d' : D), b d' = ψ g (b d) → ∃ k, φ k d.1 = d'.1 ∧ ψ k = ψ g) {z z' : P} :
    h.extend z = h.extend z' ↔ ∃ k, φ k z = z' ∧ ψ k = 1 := by
  constructor
  · intro H
    obtain ⟨g, hg⟩ := h.exists_mem z
    obtain ⟨g', hg'⟩ := h.exists_mem z'
    rw [h.extend_eq g z hg, h.extend_eq g' z' hg'] at H
    obtain ⟨k, hk, hk'⟩ := hf (g' * g⁻¹) ⟨_, hg⟩ ⟨_, hg'⟩
      (by rw [map_mul_apply, H, map_apply_inv_self])
    refine ⟨g'⁻¹ * (k * g), ?_, ?_⟩
    · rw [map_mul_apply, map_mul_apply]
      change φ k (φ g z) = φ g' z' at hk
      rw [hk, map_inv_apply_self]
    · rw [map_mul, map_mul, hk', ← map_mul, ← map_mul, inv_mul_cancel_right, inv_mul_cancel,
      map_one]
  · rintro ⟨k, rfl, hk⟩
    rw [h.extend_map, hk, Homeomorph.one_apply]

theorem surjective_extend (h : Piece φ ψ D b) (g : W) (hs : ∀ y, ∃ d, b d = y ∨ b d = ψ g y) :
    Function.Surjective h.extend := by
  intro y
  obtain ⟨d, hd | hd⟩ := hs y
  · exact ⟨d.1, (h.extend_of_mem d).trans hd⟩
  · exact ⟨φ g⁻¹ d.1, by rw [h.extend_map, h.extend_of_mem, hd, map_inv_apply_self]⟩

theorem isQuotientMap_extend (h : Piece φ ψ D b) (g : W) (hs : ∀ y, ∃ d, b d = y ∨ b d = ψ g y)
    (hb : IsClosedMap b) : IsQuotientMap h.extend := by
  rw [isQuotientMap_iff_isClosed]
  refine ⟨h.surjective_extend g hs, fun s =>
    ⟨fun h1 => h1.preimage h.continuous_extend, fun h1 => ?_⟩⟩
  have key : ∀ t : Set Y, IsClosed (h.extend ⁻¹' t) → IsClosed (b '' (b ⁻¹' t)) := by
    intro t ht
    have h2 : b ⁻¹' t = Subtype.val ⁻¹' (h.extend ⁻¹' t) := by
      ext d
      rw [Set.mem_preimage, Set.mem_preimage, Set.mem_preimage, h.extend_of_mem]
    rw [h2]
    exact hb _ (ht.preimage continuous_subtypeVal)
  have h2 : IsClosed (h.extend ⁻¹' (ψ g⁻¹ ⁻¹' s)) := by
    have h3 : h.extend ⁻¹' (ψ g⁻¹ ⁻¹' s) = φ g⁻¹ ⁻¹' (h.extend ⁻¹' s) := by
      ext z
      rw [Set.mem_preimage, Set.mem_preimage, Set.mem_preimage, Set.mem_preimage, h.extend_map]
    rw [h3]
    exact h1.preimage (φ g⁻¹).continuous
  have h4 : s = b '' (b ⁻¹' s) ∪ ψ g ⁻¹' (b '' (b ⁻¹' (ψ g⁻¹ ⁻¹' s))) := by
    ext y
    constructor
    · intro hy
      obtain ⟨d, hd | hd⟩ := hs y
      · refine Or.inl ⟨d, ?_, hd⟩
        rw [Set.mem_preimage, hd]
        exact hy
      · refine Or.inr ⟨d, ?_, hd⟩
        rw [Set.mem_preimage, Set.mem_preimage, hd, map_inv_apply_self]
        exact hy
    · rintro (⟨d, hd, rfl⟩ | ⟨d, hd, hd'⟩)
      · exact hd
      · have h5 : ψ g⁻¹ (b d) ∈ s := hd
        rw [hd', map_inv_apply_self] at h5
        exact h5
  rw [h4]
  exact (key s h1).union ((key _ h2).preimage (ψ g).continuous)

end Piece

end LochNessFiniteQuotients.HalfPlane
