/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Kazhdan's property (T)

The property is due to D. Kazhdan. For a discrete group it says that some finite set and some
positive number form a Kazhdan pair: every orthogonal representation with an almost invariant unit
vector has a nonzero invariant vector.
-/

@[expose] public section

namespace GroupApproximation

universe u v w

/-- A finite set `Q` and positive real `ε` are a Kazhdan pair when every
orthogonal representation admitting a `(Q,ε)`-almost invariant unit vector
has a nonzero invariant vector. -/
def IsKazhdanPair (G : Type u) [Group G] (Q : Finset G) (ε : ℝ) : Prop :=
  0 < ε ∧
    ∀ (E : Type v) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [CompleteSpace E],
      ∀ ρ : G →* (E ≃ₗᵢ[ℝ] E), ∀ x : E, ‖x‖ = 1 →
        (∀ q ∈ Q, ‖ρ q x - x‖ < ε) →
          ∃ y : E, y ≠ 0 ∧ ∀ g : G, ρ g y = y

/-- Kazhdan's property `(T)` for a discrete group, in Kazhdan-pair form at
representation-space universe `v`. A declaration of
`HasKazhdanPropertyT.{u, v} G` quantifies over complete real Hilbert spaces in
`Type v`; no universe-independence theorem is implicit in this name. -/
def HasKazhdanPropertyT (G : Type u) [Group G] : Prop :=
  ∃ Q : Finset G, ∃ ε : ℝ, IsKazhdanPair.{u, v} G Q ε

namespace IsKazhdanPair

variable {G : Type u} [Group G] {Q R : Finset G} {ε : ℝ}

/-- Enlarging the finite control set preserves a Kazhdan pair. -/
theorem mono (hQ : IsKazhdanPair.{u, v} G Q ε) (hQR : Q ⊆ R) :
    IsKazhdanPair.{u, v} G R ε := by
  refine ⟨hQ.1, ?_⟩
  intro E _ _ _ ρ x hx hnear
  exact hQ.2 E ρ x hx (fun q hq ↦ hnear q (hQR hq))

/-- Decreasing the tolerance preserves a Kazhdan pair. -/
theorem shrink (hQ : IsKazhdanPair.{u, v} G Q ε) {a : ℝ}
    (ha : 0 < a) (haε : a ≤ ε) : IsKazhdanPair.{u, v} G Q a := by
  refine ⟨ha, ?_⟩
  intro E _ _ _ ρ x hx hnear
  exact hQ.2 E ρ x hx fun q hq ↦ (hnear q hq).trans_le haε

/-- A representation has no nonzero invariant vectors. -/
def HasNoInvariantVectors {E : Type v} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (G : Type u) [Group G]
    (ρ : G →* (E ≃ₗᵢ[ℝ] E)) : Prop :=
  ∀ y : E, (∀ g : G, ρ g y = y) → y = 0

end IsKazhdanPair

namespace HasKazhdanPropertyT

variable {G : Type u} {H : Type v} [Group G] [Group H]

/-- A property-`(T)` group has a Kazhdan pair whose control set contains the
identity and whose tolerance lies in `(0,1]`. -/
theorem exists_identity_pair (hG : HasKazhdanPropertyT.{u, w} G) :
    ∃ S : Finset G, ∃ ε : ℝ,
      1 ∈ S ∧ 0 < ε ∧ ε ≤ 1 ∧ IsKazhdanPair.{u, w} G S ε := by
  classical
  obtain ⟨Q, a, ha⟩ := hG
  let ε := min a 1
  let S := insert 1 Q
  have hεpos : 0 < ε := lt_min ha.1 zero_lt_one
  have hεa : ε ≤ a := min_le_left _ _
  have hεone : ε ≤ 1 := min_le_right _ _
  refine ⟨S, ε, by simp [S], hεpos, hεone, ?_⟩
  apply IsKazhdanPair.mono (IsKazhdanPair.shrink ha hεpos hεa)
  exact Finset.subset_insert 1 Q

/-- Property `(T)` passes to quotients. -/
theorem of_surjective (f : G →* H) (hf : Function.Surjective f)
    (hG : HasKazhdanPropertyT.{u, w} G) : HasKazhdanPropertyT.{v, w} H := by
  classical
  obtain ⟨Q, ε, hε, hQ⟩ := hG
  let QH : Finset H := Q.image f
  refine ⟨QH, ε, hε, ?_⟩
  intro E _ _ _ ρ x hx hnear
  let ρG : G →* (E ≃ₗᵢ[ℝ] E) := ρ.comp f
  have hnearG : ∀ q ∈ Q, ‖ρG q x - x‖ < ε := by
    intro q hq
    apply hnear (f q)
    simpa [QH] using Finset.mem_image.mpr ⟨q, hq, rfl⟩
  obtain ⟨y, hy, hinv⟩ := hQ E ρG x hx hnearG
  refine ⟨y, hy, fun h ↦ ?_⟩
  obtain ⟨g, rfl⟩ := hf h
  exact hinv g

end HasKazhdanPropertyT
end GroupApproximation
