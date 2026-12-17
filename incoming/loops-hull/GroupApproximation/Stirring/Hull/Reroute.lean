import GroupApproximation.Stirring.Hull.Blocks
import Mathlib.Order.Preorder.Finite
import Mathlib.Data.Set.Finite.Powerset

/-!
# The map that moves the sites in hulls to sites that are not blocked

* `exists_top`: among the hulls that contain a given site there is a largest one.
* `reroutingLemma`: the map that takes each site in a hull to a chosen site just outside the largest
  hull around it, and fixes the other sites, has the properties in `Rerouting`.  The path between the
  images of two neighbours `u` and `v` is the edge itself if neither is in a hull; it runs along the
  boundary of the hull if one of them is; and if they are in different largest hulls, it runs along
  the first boundary to `v`, crosses the edge backwards to `u`, and runs along the second boundary.

This is the construction after Lemma 6.1 in OpenAI, *Spontaneous magnetization in the quantum
Heisenberg ferromagnet* (2026).
-/

set_option autoImplicit false

namespace Stirring.Hull

variable {d : ℕ} {r : ℤ} {Z : Set (Site d)}

/-- `z` is in the hull of a block. -/
def Covered (r : ℤ) (Z : Set (Site d)) (z : Site d) : Prop := ∃ C, IsBlock r Z C ∧ z ∈ filled r C

/-- `H` is the largest hull around `z`. -/
def IsTop (r : ℤ) (Z : Set (Site d)) (z : Site d) (H : Set (Site d)) : Prop :=
  (∃ C, IsBlock r Z C ∧ H = filled r C) ∧ z ∈ H ∧
    ∀ C, IsBlock r Z C → z ∈ filled r C → filled r C ⊆ H

theorem blocks_finite (hZ : Z.Finite) : {C | IsBlock r Z C}.Finite :=
  hZ.finite_subsets.subset fun _ hC ↦ IsBlock.subset hC

theorem exists_top (F : HullFacts r Z) (hZ : Z.Finite) {z : Site d} (hz : Covered r Z z) :
    ∃ H, IsTop r Z z H := by
  have hfin : {H | ∃ C, IsBlock r Z C ∧ z ∈ filled r C ∧ H = filled r C}.Finite := by
    refine ((blocks_finite (r := r) hZ).image (filled r)).subset ?_
    rintro H ⟨C, hC, -, rfl⟩
    exact ⟨C, hC, rfl⟩
  obtain ⟨C₀, hC₀, hz₀⟩ := hz
  obtain ⟨H, ⟨C, hC, hzC, rfl⟩, hmax⟩ := hfin.exists_maximal ⟨_, C₀, hC₀, hz₀, rfl⟩
  refine ⟨filled r C, ⟨C, hC, rfl⟩, hzC, fun C' hC' hz' ↦ ?_⟩
  rcases F.laminar C C' hC hC' with h | h | h
  · exact absurd hz' (Set.disjoint_left.1 h hzC)
  · exact hmax ⟨C', hC', hz', rfl⟩ h
  · exact h

theorem IsTop.covered {z : Site d} {H : Set (Site d)} (h : IsTop r Z z H) : Covered r Z z := by
  obtain ⟨⟨C, hC, rfl⟩, hz, -⟩ := h
  exact ⟨C, hC, hz⟩

/-- Two largest hulls with a common site are equal. -/
theorem IsTop.eq {z w x : Site d} {H H' : Set (Site d)} (F : HullFacts r Z) (h : IsTop r Z z H)
    (h' : IsTop r Z w H') (hx : x ∈ H) (hx' : x ∈ H') : H = H' := by
  obtain ⟨⟨C, hC, rfl⟩, hz, h1⟩ := h
  obtain ⟨⟨C', hC', rfl⟩, hw, h2⟩ := h'
  rcases F.laminar C C' hC hC' with e | e | e
  · exact absurd hx' (Set.disjoint_left.1 e hx)
  · exact e.antisymm (h1 C' hC' (e hz))
  · exact (h2 C hC (e hw)).antisymm e

theorem corridor_symm (r : ℤ) (Z : Set (Site d)) (u v : Site d) :
    corridor r Z u v ⊆ corridor r Z v u := by
  rintro w (h | h | ⟨C, hC, h, hw⟩)
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr ⟨C, hC, h.symm, hw⟩)

/-- An edge that leads out of the largest hull around `u`: a chosen site of its outer boundary is
joined to `v`. -/
theorem IsTop.route {u v s : Site d} {H : Set (Site d)} (F : HullFacts r Z) (h : IsTop r Z u H)
    (hs : s ∈ rim H) (hv : v ∉ H) (huv : Adj u v) :
    u ∉ Z ∧ v ∉ Z ∧ Linked Adj (Zᶜ ∩ corridor r Z u v) s v := by
  obtain ⟨⟨C, hC, rfl⟩, hu, -⟩ := h
  obtain ⟨h1, h2⟩ := F.unblocked C hC u hu v hv huv
  refine ⟨h1, h2, (F.rim_linked C hC s hs v ⟨hv, u, hu, huv⟩).mono ?_⟩
  exact fun w hw ↦ ⟨hw.1, Or.inr (Or.inr ⟨C, hC, Or.inl hu, hw.2⟩)⟩

/-- **The rerouting map exists** as soon as the hulls have the properties in `HullFacts`. -/
theorem exists_rerouting (F : HullFacts r Z) (hZ : Z.Finite) : ∃ ρ, Rerouting r Z ρ := by
  classical
  have h1 : ∀ z, ∃ H, Covered r Z z → IsTop r Z z H := fun z ↦ by
    by_cases hz : Covered r Z z
    · obtain ⟨H, hH⟩ := exists_top F hZ hz
      exact ⟨H, fun _ ↦ hH⟩
    · exact ⟨∅, fun h ↦ absurd h hz⟩
  choose M hM using h1
  have h2 : ∀ H : Set (Site d), ∃ s, (rim H).Nonempty → s ∈ rim H := fun H ↦ by
    by_cases hH : (rim H).Nonempty
    · obtain ⟨s, hs⟩ := hH
      exact ⟨s, fun _ ↦ hs⟩
    · exact ⟨0, fun h ↦ absurd h hH⟩
  choose rep hrep using h2
  obtain ⟨ρ, hρ, hρ'⟩ : ∃ ρ : Site d → Site d, (∀ z, Covered r Z z → ρ z = rep (M z)) ∧
      ∀ z, ¬ Covered r Z z → ρ z = z :=
    ⟨fun z ↦ if Covered r Z z then rep (M z) else z, fun _ h ↦ if_pos h, fun _ h ↦ if_neg h⟩
  -- The image of a covered site is just outside the largest hull around it.
  have hrim : ∀ z, Covered r Z z → ρ z ∈ rim (M z) := fun z hz ↦ by
    rw [hρ z hz]
    obtain ⟨⟨C, hC, e⟩, -⟩ := hM z hz
    refine hrep (M z) ?_
    rw [e]
    exact F.rim_nonempty C hC
  have hfree : ∀ z, ¬ Covered r Z z → z ∉ Z := fun z hz hzZ ↦ by
    obtain ⟨C, hC, h⟩ := F.exists_block z hzZ
    exact hz ⟨C, hC, F.subset_filled C hC h⟩
  -- Both ends in the same largest hull.
  have hsame : ∀ u v, Covered r Z u → v ∈ M u → Covered r Z v ∧ ρ v = ρ u := fun u v hu hv ↦ by
    have hcv : Covered r Z v := by
      obtain ⟨⟨C, hC, e⟩, -⟩ := hM u hu
      exact ⟨C, hC, e ▸ hv⟩
    have e : M v = M u := (hM v hcv).eq F (hM u hu) (hM v hcv).2.1 hv
    exact ⟨hcv, by rw [hρ v hcv, hρ u hu, e]⟩
  refine ⟨ρ, fun z ↦ ?_, fun z hz ↦ ?_, fun z hz ↦ ?_, fun w ↦ ?_, fun u v huv ↦ ?_⟩
  · by_cases hz : Covered r Z z
    · have h := hrim z hz
      obtain ⟨⟨C, hC, e⟩, -⟩ := hM z hz
      rw [e] at h
      obtain ⟨hz', u, hu, huz⟩ := h
      exact (F.unblocked C hC u hu _ hz' huz).2
    · rw [hρ' z hz]
      exact hfree z hz
  · exact hρ' z fun ⟨C, hC, h⟩ ↦ hz C hC h
  · have h := hrim z hz
    obtain ⟨⟨C, hC, e⟩, h', -⟩ := hM z hz
    rw [e] at h h'
    exact ⟨C, hC, h', h⟩
  · refine ((Set.finite_singleton w).union ((blocks_finite (r := r) hZ).biUnion
      fun C hC ↦ F.finite C hC)).subset fun z hz ↦ ?_
    by_cases hzc : Covered r Z z
    · obtain ⟨C, hC, h⟩ := hzc
      exact Or.inr (Set.mem_biUnion hC h)
    · exact Or.inl ((hρ' z hzc).symm.trans hz)
  · by_cases hu : Covered r Z u
    · by_cases hv : v ∈ M u
      · rw [(hsame u v hu hv).2]
        exact Linked.refl _
      obtain ⟨huZ, hvZ, h⟩ := (hM u hu).route F (hrim u hu) hv huv
      by_cases hvc : Covered r Z v
      · have huv' : u ∉ M v := fun h' ↦
          hv ((hM v hvc).eq F (hM u hu) h' (hM u hu).2.1 ▸ (hM v hvc).2.1)
        obtain ⟨-, -, h'⟩ := (hM v hvc).route F (hrim v hvc) huv' (adj_symm huv)
        have hback : Linked Adj (Zᶜ ∩ corridor r Z u v) v u :=
          Linked.single ⟨hvZ, Or.inr (Or.inl rfl)⟩ ⟨huZ, Or.inl rfl⟩ (adj_symm huv)
        exact (h.trans hback).trans ((h'.mono (Set.inter_subset_inter_right _
          (corridor_symm r Z v u))).symm fun _ _ ↦ adj_symm)
      · rwa [hρ' v hvc]
    · rw [hρ' u hu]
      by_cases hvc : Covered r Z v
      · have huv' : u ∉ M v := fun h' ↦ hu (hsame v u hvc h').1
        obtain ⟨-, -, h'⟩ := (hM v hvc).route F (hrim v hvc) huv' (adj_symm huv)
        exact (h'.mono (Set.inter_subset_inter_right _
          (corridor_symm r Z v u))).symm fun _ _ ↦ adj_symm
      · rw [hρ' v hvc]
        exact Linked.single ⟨hfree u hu, Or.inl rfl⟩ ⟨hfree v hvc, Or.inr (Or.inl rfl)⟩ huv

/-- **The rerouting map**: the statement `ReroutingLemma`. -/
theorem reroutingLemma : ReroutingLemma := fun d r Z hd hr hZ ↦
  exists_rerouting (hullLemma d r Z hd hr hZ) hZ

end Stirring.Hull
