/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import LightRoadNetworks.Measure

/-!
# Two pieces of a connected union of segments that are far from each other

* `exists_path`: a connected finite union of segments is path connected.
* `hausdorffMeasure_segments_le`: its length is at most the sum of the lengths of the segments.
* `exists_sees`: let such a set `Γ` have a point in the ball of radius `A * D` around `q` and a
  point outside the ball of radius `2 * A * D`. Then a piece of `Γ` crosses the shell between the
  radii `3 / 2 * A * D` and `2 * A * D`; let `b` and `y` be its ends. For each point `z` of `Γ` in
  the small ball there is a piece of `Γ` from `z` to a point `z'` at distance `D`. A hyperplane that
  separates `b` from `y` and `z` from `z'` meets both pieces, so it meets `Γ` in two points of the
  large ball with distance at least `D`.
-/

@[expose] public section

open Metric Set MeasureTheory

namespace LightRoadNetworks

section Paths

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem isCompact_seg (a b : E) : IsCompact (segment ℝ a b) := by
  rw [segment_eq_image']
  exact isCompact_Icc.image (by fun_prop)

/-- The length of a finite union of segments is at most the sum of the lengths of the segments. -/
theorem hausdorffMeasure_segments_le [MeasurableSpace E] [BorelSpace E] {n : ℕ} (a b : Fin n → E) :
    μH[1] (⋃ i, segment ℝ (a i) (b i)) ≤ ENNReal.ofReal (∑ i, dist (a i) (b i)) := by
  have h1 : ENNReal.ofReal (∑ i, dist (a i) (b i)) = ∑ i, ENNReal.ofReal (dist (a i) (b i)) :=
    ENNReal.ofReal_sum_of_nonneg fun i _ => dist_nonneg
  rw [h1]
  refine (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [hausdorffMeasure_segment, edist_dist]

/-- A connected finite union of segments is path connected. -/
theorem exists_path {n : ℕ} (a b : Fin n → E)
    (h : IsPreconnected (⋃ i, segment ℝ (a i) (b i))) {x y : E}
    (hx : x ∈ ⋃ i, segment ℝ (a i) (b i)) (hy : y ∈ ⋃ i, segment ℝ (a i) (b i)) :
    ∃ γ : ℝ → E, Continuous γ ∧ γ 0 = x ∧ γ 1 = y ∧ ∀ t, γ t ∈ ⋃ i, segment ℝ (a i) (b i) := by
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : Set E, Γ = ⋃ i, segment ℝ (a i) (b i) := ⟨_, rfl⟩
  rw [← hΓ] at h hx hy ⊢
  have hsub : ∀ i, segment ℝ (a i) (b i) ⊆ Γ := fun i => by
    rw [hΓ]
    exact subset_iUnion (fun i => segment ℝ (a i) (b i)) i
  have hmem : ∀ p ∈ Γ, ∃ i, p ∈ segment ℝ (a i) (b i) := fun p hp => by
    rw [hΓ] at hp
    exact mem_iUnion.1 hp
  have hseg : ∀ i, ∀ p ∈ segment ℝ (a i) (b i), ∀ p' ∈ segment ℝ (a i) (b i),
      JoinedIn Γ p p' := fun i p hp p' hp' =>
    (((convex_segment (a i) (b i)).isPathConnected ⟨p, hp⟩).joinedIn p hp p' hp').mono (hsub i)
  -- the segments that can be reached from `x`, and the others
  let S : Set (Fin n) := {i | JoinedIn Γ x (a i)}
  have hclosed : ∀ T : Set (Fin n), IsClosed (⋃ i ∈ T, segment ℝ (a i) (b i)) := fun T =>
    (Set.toFinite T).isClosed_biUnion fun i _ => (isCompact_seg (a i) (b i)).isClosed
  have hjoin : JoinedIn Γ x y := by
    obtain ⟨i, hi⟩ := hmem y hy
    by_cases hiS : i ∈ S
    · have h1 : JoinedIn Γ x (a i) := hiS
      exact h1.trans (hseg i _ (left_mem_segment ℝ _ _) y hi)
    · exfalso
      obtain ⟨j, hj⟩ := hmem x hx
      have hjS : j ∈ S := hseg j x hj _ (left_mem_segment ℝ _ _)
      obtain ⟨p, hp, hp1, hp2⟩ := isPreconnected_closed_iff.1 h _ _ (hclosed S) (hclosed Sᶜ)
        (fun p hp => by
          obtain ⟨k, hk⟩ := hmem p hp
          by_cases hkS : k ∈ S
          · exact Or.inl (mem_iUnion₂.2 ⟨k, hkS, hk⟩)
          · exact Or.inr (mem_iUnion₂.2 ⟨k, hkS, hk⟩))
        ⟨x, hx, mem_iUnion₂.2 ⟨j, hjS, hj⟩⟩ ⟨y, hy, mem_iUnion₂.2 ⟨i, hiS, hi⟩⟩
      obtain ⟨k, hkS, hk⟩ := mem_iUnion₂.1 hp1
      obtain ⟨k', hkS', hk'⟩ := mem_iUnion₂.1 hp2
      refine hkS' ?_
      have h1 : JoinedIn Γ x (a k) := hkS
      exact (h1.trans (hseg k _ (left_mem_segment ℝ _ _) p hk)).trans
        (hseg k' p hk' _ (left_mem_segment ℝ _ _))
  obtain ⟨γ, hγ⟩ := hjoin
  refine ⟨fun t => γ (projIcc 0 1 zero_le_one t), γ.continuous.comp continuous_projIcc, ?_, ?_,
    fun t => hγ _⟩
  · change γ (projIcc (0 : ℝ) 1 zero_le_one 0) = x
    rw [projIcc_left]
    exact γ.source
  · change γ (projIcc (0 : ℝ) 1 zero_le_one 1) = y
    rw [projIcc_right]
    exact γ.target

/-- A continuous function that goes from at most `r₁` to at least `r₂` has an interval on which it
goes from `r₁` to `r₂` and stays between them. -/
theorem exists_shell_crossing {f : ℝ → ℝ} (hf : Continuous f) {r₁ r₂ : ℝ} (h0 : f 0 ≤ r₁)
    (h12 : r₁ ≤ r₂) (h1 : r₂ ≤ f 1) :
    ∃ t₁ t₂ : ℝ, t₁ ≤ t₂ ∧ f t₁ = r₁ ∧ f t₂ = r₂ ∧ ∀ s ∈ Icc t₁ t₂, r₁ ≤ f s ∧ f s ≤ r₂ := by
  -- the first time at `r₂`
  have hK : IsCompact (Icc (0 : ℝ) 1 ∩ f ⁻¹' Ici r₂) :=
    isCompact_Icc.inter_right (isClosed_Ici.preimage hf)
  obtain ⟨t₂, ⟨⟨h2, h3⟩, h4⟩, h5⟩ := hK.exists_isLeast ⟨1, ⟨zero_le_one, le_rfl⟩, h1⟩
  have h4' : r₂ ≤ f t₂ := h4
  have h6 : f t₂ = r₂ := by
    obtain ⟨s, ⟨h7, h8⟩, h9⟩ := intermediate_value_Icc h2 hf.continuousOn ⟨h0.trans h12, h4'⟩
    have h10 : t₂ ≤ s := h5 ⟨⟨h7, h8.trans h3⟩, h9.ge⟩
    rw [le_antisymm h10 h8, h9]
  -- the last time at `r₁` before it
  have hK' : IsCompact (Icc (0 : ℝ) t₂ ∩ f ⁻¹' Iic r₁) :=
    isCompact_Icc.inter_right (isClosed_Iic.preimage hf)
  obtain ⟨t₁, ⟨⟨h7, h8⟩, h9⟩, h10⟩ := hK'.exists_isGreatest ⟨0, ⟨le_rfl, h2⟩, h0⟩
  have h9' : f t₁ ≤ r₁ := h9
  have h11 : f t₁ = r₁ := by
    obtain ⟨s, ⟨h12', h13⟩, h14⟩ := intermediate_value_Icc h8 hf.continuousOn
      ⟨h9', by rw [h6]; exact h12⟩
    have h15 : s ≤ t₁ := h10 ⟨⟨h7.trans h12', h13⟩, h14.le⟩
    rw [le_antisymm h12' h15, h14]
  refine ⟨t₁, t₂, h8, h11, h6, fun s hs => ⟨?_, ?_⟩⟩
  · by_contra h13
    have h14 : s ≤ t₁ := h10 ⟨⟨h7.trans hs.1, hs.2⟩, (not_le.1 h13).le⟩
    rw [le_antisymm h14 hs.1, h11] at h13
    exact h13 le_rfl
  · by_contra h13
    have h14 : t₂ ≤ s := h5 ⟨⟨h7.trans hs.1, hs.2.trans h3⟩, (not_le.1 h13).le⟩
    rw [le_antisymm hs.2 h14, h6] at h13
    exact h13 le_rfl

theorem exists_zero {g : ℝ → ℝ} (hg : Continuous g) {t₁ t₂ : ℝ} (h : t₁ ≤ t₂)
    (h1 : g t₁ * g t₂ < 0) : ∃ s ∈ Icc t₁ t₂, g s = 0 := by
  rcases mul_neg_iff.1 h1 with ⟨h2, h3⟩ | ⟨h2, h3⟩
  · obtain ⟨s, hs, h4⟩ := intermediate_value_Icc' h hg.continuousOn ⟨h3.le, h2.le⟩
    exact ⟨s, hs, h4⟩
  · obtain ⟨s, hs, h4⟩ := intermediate_value_Icc h hg.continuousOn ⟨h2.le, h3.le⟩
    exact ⟨s, hs, h4⟩

end Paths

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Hyperplanes that separate both pairs see two far points of `Γ`.** -/
theorem exists_sees {Γ : Set E}
    (hΓ : ∀ x ∈ Γ, ∀ y ∈ Γ, ∃ γ : ℝ → E, Continuous γ ∧ γ 0 = x ∧ γ 1 = y ∧ ∀ t, γ t ∈ Γ)
    {A D : ℝ} (hA : 4 ≤ A) (hD : 0 < D) {q x₀ x₁ : E} (hx₀ : x₀ ∈ Γ) (h₀ : dist x₀ q ≤ A * D)
    (hx₁ : x₁ ∈ Γ) (h₁ : 2 * A * D ≤ dist x₁ q) :
    ∃ b y : E, A * D / 2 ≤ ‖y - b‖ ∧ ‖y - b‖ ≤ 4 * (A * D) ∧ dist b q ≤ 3 / 2 * (A * D) ∧
      ∀ z ∈ Γ, dist z q ≤ A * D → ∃ z' : E, ‖z' - z‖ = D ∧ ∀ x ∈ cuts b y z z',
        ∃ p ∈ Γ, ∃ p' ∈ Γ, inner ℝ x.1 p = x.2 ∧ inner ℝ x.1 p' = x.2 ∧
          dist p q ≤ 2 * A * D ∧ dist p' q ≤ 2 * A * D ∧ D ≤ dist p p' := by
  have hAD : 4 * D ≤ A * D := mul_le_mul_of_nonneg_right hA hD.le
  obtain ⟨γ, hγ, hγ0, hγ1, hγΓ⟩ := hΓ x₀ hx₀ x₁ hx₁
  obtain ⟨t₁, t₂, ht, hb, hy, hshell⟩ := exists_shell_crossing (f := fun t => dist (γ t) q)
    (hγ.dist continuous_const) (r₁ := 3 / 2 * (A * D)) (r₂ := 2 * A * D)
    (by simp only [hγ0]; linarith) (by linarith) (by simp only [hγ1]; exact h₁)
  have hb' : dist (γ t₁) q = 3 / 2 * (A * D) := hb
  have hy' : dist (γ t₂) q = 2 * A * D := hy
  have hshell' : ∀ s ∈ Icc t₁ t₂, 3 / 2 * (A * D) ≤ dist (γ s) q ∧ dist (γ s) q ≤ 2 * A * D :=
    hshell
  have h1 := dist_triangle (γ t₂) (γ t₁) q
  have h2 := dist_triangle_right (γ t₂) (γ t₁) q
  rw [dist_eq_norm (γ t₂) (γ t₁)] at h1 h2
  refine ⟨γ t₁, γ t₂, by linarith, by linarith, hb'.le, fun z hz hzq => ?_⟩
  obtain ⟨δ, hδ, hδ0, hδ1, hδΓ⟩ := hΓ z hz x₁ hx₁
  have h3 := dist_triangle x₁ z q
  obtain ⟨s₁, s₂, hs, hz1, hz2, hball⟩ := exists_shell_crossing (f := fun t => dist (δ t) z)
    (hδ.dist continuous_const) (r₁ := 0) (r₂ := D)
    (le_of_eq (by simp only [hδ0, dist_self])) hD.le (by simp only [hδ1]; linarith)
  have hz1' : δ s₁ = z := dist_eq_zero.1 hz1
  have hball' : ∀ s ∈ Icc s₁ s₂, 0 ≤ dist (δ s) z ∧ dist (δ s) z ≤ D := hball
  refine ⟨δ s₂, by rw [← dist_eq_norm]; exact hz2, ?_⟩
  rintro ⟨n, t⟩ ⟨-, h4, h5⟩
  simp only at h4 h5 ⊢
  obtain ⟨u, hu, h6⟩ := exists_zero (g := fun u => inner ℝ n (δ u) - t) (by fun_prop) hs
    (by simp only [hz1']; exact h5)
  obtain ⟨w, hw, h7⟩ := exists_zero (g := fun w => inner ℝ n (γ w) - t) (by fun_prop) ht h4
  have h6' : inner ℝ n (δ u) - t = 0 := h6
  have h7' : inner ℝ n (γ w) - t = 0 := h7
  have h8 := (hball' u hu).2
  obtain ⟨h9, h10⟩ := hshell' w hw
  have h11 := dist_triangle (δ u) z q
  have h12 := dist_triangle_left (γ w) q (δ u)
  exact ⟨δ u, hδΓ u, γ w, hγΓ w, by linarith, by linarith, by linarith, h10, by linarith⟩

end LightRoadNetworks
