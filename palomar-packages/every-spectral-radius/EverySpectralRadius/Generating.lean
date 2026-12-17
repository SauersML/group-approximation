/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import EverySpectralRadius.FreeProduct
public import EverySpectralRadius.Quad
public import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Tactic.Choose

/-!
# Walks whose steps generate the group

`L.Full` says that the steps of the walk `L` contain `1` and generate the group as a monoid. This passes
to images (`Law.Full.map`) and to products (`Law.Full.prod`). A walk on a free product is symmetric if
the walks on the factors are (`FreeProduct.mix_symm`).
-/

@[expose] public section

set_option autoImplicit false

open Finset Filter Topology

namespace EverySpectralRadius

namespace Law

variable {G : Type*} [Group G] (L : Law G)

/-- The steps contain `1` and generate the group as a monoid. -/
structure Full : Prop where
  one : ∃ s, L.g s = 1
  gen : Submonoid.closure (Set.range L.g) = ⊤

variable {L}

/-- A homomorphism maps generated elements to generated elements. -/
theorem map_mem_closure {A H : Type*} [Group A] [Group H] (φ : A →* H) {S : Set A} {T : Set H}
    (hS : Submonoid.closure S = ⊤) (h : ∀ x ∈ S, φ x ∈ Submonoid.closure T) (x : A) :
    φ x ∈ Submonoid.closure T := by
  have h1 : Submonoid.closure S ≤ (Submonoid.closure T).comap φ := Submonoid.closure_le.2 h
  have h2 : x ∈ Submonoid.closure S := by rw [hS]; exact Submonoid.mem_top x
  exact h1 h2

variable {H : Type*} [Group H]

theorem Full.map (h : L.Full) {φ : G →* H} (hφ : Function.Surjective φ) : (L.map φ).Full := by
  refine ⟨?_, ?_⟩
  · obtain ⟨s, hs⟩ := h.one
    exact ⟨s, by show φ (L.g s) = 1; rw [hs, map_one]⟩
  · rw [eq_top_iff]
    intro y _
    obtain ⟨x, rfl⟩ := hφ y
    refine map_mem_closure φ h.gen ?_ x
    rintro _ ⟨s, rfl⟩
    exact Submonoid.subset_closure ⟨s, rfl⟩

theorem Full.prod {K : Law H} (h : L.Full) (h' : K.Full) : (L.prod K).Full := by
  obtain ⟨s, hs⟩ := h.one
  obtain ⟨s', hs'⟩ := h'.one
  refine ⟨⟨(s, s'), ?_⟩, ?_⟩
  · show (L.g s, K.g s') = 1
    rw [hs, hs']; rfl
  · rw [eq_top_iff]
    rintro ⟨x, y⟩ _
    have h1 := map_mem_closure (MonoidHom.inl G H) (T := Set.range (L.prod K).g) h.gen (by
      rintro _ ⟨r, rfl⟩
      refine Submonoid.subset_closure ⟨(r, s'), ?_⟩
      show (L.g r, K.g s') = (L.g r, 1)
      rw [hs']) x
    have h2 := map_mem_closure (MonoidHom.inr G H) (T := Set.range (L.prod K).g) h'.gen (by
      rintro _ ⟨r, rfl⟩
      refine Submonoid.subset_closure ⟨(s, r), ?_⟩
      show (L.g s, K.g r) = (1, K.g r)
      rw [hs]) y
    have h3 := mul_mem h1 h2
    have h4 : MonoidHom.inl G H x * MonoidHom.inr G H y = (x, y) := by simp
    rwa [h4] at h3

end Law

namespace FreeProduct

variable {M : Bool → Type*} [∀ i, Group (M i)] {L : ∀ i, Law (M i)} {α : Bool → ℝ}
  (hα : ∀ i, 0 < α i) (hs : α false + α true = 1)

theorem mix_symm (h : ∀ i, (L i).Symm) : (mix L α hα hs).Symm := by
  choose e he using h
  refine ⟨Equiv.sigmaCongrRight e, fun p => ⟨?_, ?_⟩⟩
  · show α p.1 * (L p.1).w (e p.1 p.2) = α p.1 * (L p.1).w p.2
    rw [(he _ _).1]
  · show Monoid.CoprodI.of ((L p.1).g (e p.1 p.2)) = (Monoid.CoprodI.of ((L p.1).g p.2))⁻¹
    rw [(he _ _).2, map_inv]

end FreeProduct

end EverySpectralRadius
