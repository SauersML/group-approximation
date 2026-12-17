/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.Aspherical.Conical
public import AsphericalHopfQuestion.Aspherical.CornerAt

/-!
# The mirrors of a space after the exchange of a piece

Let `W` be a space with mirrors, the zeros of functions `m j ≥ 0`, and let `O` be a conical open
subset of `W` whose core meets no mirror.  Exchange the core by the flip, as in `Conical.lean`.

* `IsConical.exists_room`: `O` can be made so small that all `m j` are at least `ε > 0` on it.
* `IsConical.mirrorAfter`: the functions on the new space.  On the old part this is `min (m j) ε`, on
  the new part it is `ε`.  So the mirrors are the old ones (`IsConical.exists_old_of_mirror`).
* `IsConical.cornerAt_exchange`: if `W` has corner coordinates at every point, with the mirrors as
  walls, and if `M` is a manifold, then the new space has such coordinates too.
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

namespace AsphericalHopfQuestion.Aspherical

open Set Topology
open scoped NNReal

noncomputable section

/-- Two open embeddings of the same space give a chart. -/
theorem exists_chart_of_embeddings {P Y W : Type*} [TopologicalSpace P] [TopologicalSpace Y]
    [TopologicalSpace W] [Nonempty P] {f : P → Y} {g : P → W} (hf : IsOpenEmbedding f)
    (hg : IsOpenEmbedding g) :
    ∃ e : OpenPartialHomeomorph Y W, e.source = range f ∧ ∀ p, e (f p) = g p := by
  refine ⟨(hf.toOpenPartialHomeomorph f).symm.trans (hg.toOpenPartialHomeomorph g), ?_, fun p ↦ ?_⟩
  · rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      IsOpenEmbedding.toOpenPartialHomeomorph_target,
      IsOpenEmbedding.toOpenPartialHomeomorph_source, preimage_univ, inter_univ]
  · change g ((hf.toOpenPartialHomeomorph f).symm (f p)) = g p
    rw [IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]

namespace IsConical

variable {O W M J : Type} [TopologicalSpace O] [MulAction ℝ≥0 O] {ρ : O → ℝ≥0}
  [TopologicalSpace W] [TopologicalSpace M] {i : O → W} {i' : O → M} {m : J → W → ℝ} {ε : ℝ}

/-! ## 1. Room for the exchange -/

/-- `O` can be moved into every neighbourhood of the core, and the core stays where it is. -/
theorem exists_into (h : IsConical ρ) (hi : IsOpenEmbedding i) {N : Set W} (hN : IsOpen N)
    (hc : ∀ x, ρ x = 0 → i x ∈ N) :
    ∃ i₁ : O → W, IsOpenEmbedding i₁ ∧ (∀ x, ρ x = 0 → i₁ x = i x) ∧ ∀ x, i₁ x ∈ N := by
  obtain ⟨δ, hδ, h1⟩ := h.exists_shrink (hN.preimage hi.continuous) hc
  exact ⟨fun x ↦ i (shrink ρ δ x), hi.comp (h.isOpenEmbedding_shrink hδ),
    fun x hx ↦ congrArg i (shrink_core h.fixed δ hx), fun x ↦ h1 _ (h.rho_shrink_lt hδ x)⟩

/-- **Room for the exchange**: if the core meets no mirror, then all the functions are at least `ε` on
a smaller copy of `O`. -/
theorem exists_room [Finite J] (h : IsConical ρ) (hi : IsOpenEmbedding i)
    (hm : ∀ j, Continuous (m j)) (hc : ∀ j x, ρ x = 0 → 0 < m j (i x)) :
    ∃ (ε : ℝ) (i₁ : O → W), 0 < ε ∧ IsOpenEmbedding i₁ ∧ (∀ x, ρ x = 0 → i₁ x = i x) ∧
      ∀ j x, ε ≤ m j (i₁ x) := by
  have h1 : ∀ j, ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ {x | ρ x = 0}, δ ≤ m j (i x) := fun j ↦
    h.isCompact_core.exists_forall_le' ((hm j).comp hi.continuous).continuousOn (hc j)
  choose δ hδ h2 using h1
  have h3 : ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ j, e < δ j := Filter.eventually_all.2 fun j ↦
    Filter.mem_of_superset (Ioo_mem_nhdsGT (hδ j)) fun _ he ↦ he.2
  obtain ⟨ε, h4, h5⟩ := (h3.and self_mem_nhdsWithin).exists
  have hN : IsOpen {w | ∀ j, ε < m j w} := by
    rw [ofPred_forall]
    exact isOpen_iInter_of_finite fun j ↦ isOpen_lt continuous_const (hm j)
  obtain ⟨i₁, h6, h7, h8⟩ := h.exists_into hi hN fun x hx j ↦ (h4 j).trans_le (h2 j x hx)
  exact ⟨ε, i₁, h5, h6, h7, fun j x ↦ (h8 x j).le⟩

/-! ## 2. The functions on the new space -/

/-- **The mirror functions after the exchange.** -/
def mirrorAfter (h : IsConical ρ) (hi : Function.Injective i) (hi' : Function.Injective i')
    (hm : ∀ j, Continuous (m j)) (hε : ∀ j x, ε ≤ m j (i x)) (j : J) : C(h.Exchange hi hi', ℝ) :=
  Glued.desc _ _ ⟨fun a : Off i ρ ↦ min (m j a.1) ε,
    ((hm j).comp continuous_subtypeVal).min continuous_const⟩ (ContinuousMap.const _ ε)
    fun p ↦ min_eq_right (hε j p.1)

section Values

variable (h : IsConical ρ) (hi : Function.Injective i) (hi' : Function.Injective i')
  (hm : ∀ j, Continuous (m j)) (hε : ∀ j x, ε ≤ m j (i x)) (j : J)

theorem mirrorAfter_old (a : Off i ρ) :
    h.mirrorAfter hi hi' hm hε j (h.old hi hi' a) = min (m j a.1) ε := rfl

theorem mirrorAfter_nonneg (h0 : 0 < ε) (hm0 : ∀ j w, 0 ≤ m j w) (y : h.Exchange hi hi') :
    0 ≤ h.mirrorAfter hi hi' hm hε j y := by
  rcases Glued.exists_rep _ _ y with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · exact le_min (hm0 j a.1) h0.le
  · exact h0.le

/-- On the old part the mirrors are the old ones. -/
theorem mirrorAfter_old_eq_zero_iff (h0 : 0 < ε) (a : Off i ρ) :
    h.mirrorAfter hi hi' hm hε j (h.old hi hi' a) = 0 ↔ m j a.1 = 0 := by
  rw [mirrorAfter_old]
  constructor
  · intro e
    rcases min_choice (m j a.1) ε with h1 | h1
    · exact h1.symm.trans e
    · exact absurd (h1.symm.trans e) h0.ne'
  · intro e
    rw [e]
    exact min_eq_left h0.le

/-- **The mirrors of the new space lie in the old part.** -/
theorem exists_old_of_mirror (h0 : 0 < ε) {y : h.Exchange hi hi'}
    (hy : h.mirrorAfter hi hi' hm hε j y = 0) : ∃ a, h.old hi hi' a = y ∧ m j a.1 = 0 := by
  rcases Glued.exists_rep _ _ y with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · exact ⟨a, rfl, (h.mirrorAfter_old_eq_zero_iff hi hi' hm hε j h0 a).1 hy⟩
  · exact absurd hy h0.ne'

/-- What holds for two mirrors that meet in `W` holds for two mirrors that meet in the new space. -/
theorem meet_exchange (h0 : 0 < ε) {R : J → J → Prop}
    (hR : ∀ j j' w, m j w = 0 → m j' w = 0 → R j j') (j j' : J) (y : h.Exchange hi hi')
    (h1 : h.mirrorAfter hi hi' hm hε j y = 0) (h2 : h.mirrorAfter hi hi' hm hε j' y = 0) :
    R j j' := by
  obtain ⟨a, rfl, h3⟩ := h.exists_old_of_mirror hi hi' hm hε j h0 h1
  exact hR j j' a.1 h3 ((h.mirrorAfter_old_eq_zero_iff hi hi' hm hε j' h0 a).1 h2)

end Values

/-! ## 3. Corner coordinates -/

/-- **The new space has corner coordinates at every point**, and the walls are its mirrors. -/
theorem cornerAt_exchange [T2Space W] [T2Space M] (h : IsConical ρ) (hi : IsOpenEmbedding i)
    (hi' : IsOpenEmbedding i') (hm : ∀ j, Continuous (m j)) (hε : ∀ j x, ε ≤ m j (i x))
    (h0 : 0 < ε) {n : ℕ} (hW : ∀ w, CornerAt n (fun j ↦ {w | m j w = 0}) w)
    (hM : ∀ x : M, ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)), x ∈ e.source)
    (y : h.Exchange hi.injective hi'.injective) :
    CornerAt n (fun j ↦ {y | h.mirrorAfter hi.injective hi'.injective hm hε j y = 0}) y := by
  rcases Glued.exists_rep _ _ y with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · haveI : Nonempty (Off i ρ) := ⟨a⟩
    obtain ⟨e, h1, h2⟩ := exists_chart_of_embeddings (h.isOpenEmbedding_old hi hi')
      (h.isOpenEmbedding_val hi.continuous)
    refine CornerAt.of_chart e (F' := fun j ↦ {w | m j w = 0}) (fun y hy j ↦ ?_) ?_ ?_
    · rw [h1] at hy
      obtain ⟨a', rfl⟩ := hy
      rw [h2 a']
      exact h.mirrorAfter_old_eq_zero_iff hi.injective hi'.injective hm hε j h0 a'
    · rw [h1]
      exact mem_range_self a
    · have h3 : e (Glued.left _ _ a) = a.1 := h2 a
      rw [h3]
      exact hW a.1
  · haveI : Nonempty (Off i' ρ) := ⟨b⟩
    obtain ⟨e, h1, h2⟩ := exists_chart_of_embeddings (h.isOpenEmbedding_new hi hi')
      (h.isOpenEmbedding_val hi'.continuous)
    obtain ⟨e', h3⟩ := hM b.1
    refine CornerAt.of_inside (e.trans e') (fun y hy j hj ↦ ?_) ?_
    · rw [OpenPartialHomeomorph.trans_source, h1] at hy
      obtain ⟨⟨b', rfl⟩, -⟩ := hy
      exact h0.ne' hj
    · rw [OpenPartialHomeomorph.trans_source, h1]
      refine ⟨mem_range_self b, ?_⟩
      have h4 : e (Glued.right _ _ b) = b.1 := h2 b
      change e (Glued.right _ _ b) ∈ e'.source
      rw [h4]
      exact h3

end IsConical

end

end AsphericalHopfQuestion.Aspherical
