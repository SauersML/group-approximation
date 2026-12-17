/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.Aspherical.CornerAt
public import AsphericalHopfQuestion.Aspherical.Exchange

/-!
# Pushing a space with corners away from its walls

Let `F j` be subsets of a space `X`, the mirrors, and let `x` be a point with corner coordinates:
near `x` the space is a part of `[0, ∞) ^ s × O`, and the mirrors are the walls `a r = 0`.

`CornerChart.exists_push`: near `x` the space can be pushed away from the mirrors.  Add `t * θ` to
all the coordinates `a r`, where `θ` is a bump function at `x`.  A point either does not move at
all, or all its coordinates become positive, and then it is in no mirror.
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

namespace AsphericalHopfQuestion.Aspherical

open Set Topology
open scoped unitInterval

/-- **Pushing away from the mirrors, near a point with corner coordinates.**  Let `x` be in the
source of the corner chart `c`, let `A` be a neighbourhood of `x`, and let `P` contain all points
that are in no mirror.  Then there is a homotopy that begins with the identity, that does not move
the points outside of `A`, that moves points only to points of `P`, and at whose end a neighbourhood
of `x` is in `P`. -/
theorem CornerChart.exists_push {X J O : Type*} [TopologicalSpace X] [NormalSpace X] [T1Space X]
    [TopologicalSpace O] {F : J → Set X} {s : Set J} (c : CornerChart F s O) {x : X}
    (hx : x ∈ c.source) {P : Set X} (hP : ∀ y, (∀ j, y ∉ F j) → y ∈ P) {A : Set X} (hA : A ∈ 𝓝 x) :
    ∃ H : C(I × X, X), (∀ y, H (0, y) = y) ∧ (∀ t, ∀ y ∉ A, H (t, y) = y) ∧
      (∀ t y, H (t, y) = y ∨ H (t, y) ∈ P) ∧ ∀ᶠ y in 𝓝 x, H (1, y) ∈ P := by
  classical
  -- the point `u`, moved by `τ`, in the coordinates
  let g : ℝ × X → (s → ℝ) × O := fun q ↦ (fun r ↦ (c.toFun q.2).1 r + q.1, (c.toFun q.2).2)
  have g0 : ∀ u, g (0, u) = c.toFun u := fun u ↦ Prod.ext (funext fun r ↦ add_zero _) rfl
  have hg : ContinuousOn g {q | q.2 ∈ c.source} := by
    have h1 : ContinuousOn (fun q : ℝ × X ↦ c.toFun q.2) {q | q.2 ∈ c.source} :=
      c.continuousOn_toFun.comp continuous_snd.continuousOn fun _ hq ↦ hq
    have h2 : ContinuousOn (fun (q : ℝ × X) (r : s) ↦ (c.toFun q.2).1 r + q.1)
        {q | q.2 ∈ c.source} := continuousOn_pi.2 fun r ↦
      ((continuous_apply r).comp_continuousOn (continuous_fst.comp_continuousOn h1)).add
        continuous_fst.continuousOn
    exact h2.prodMk (continuous_snd.comp_continuousOn h1)
  -- near `x`, and for small `τ`, the moved point is in the target of the chart and close to `x`
  have hxt : c.toFun x ∈ c.target := c.map_source' hx
  have h1 : c.invFun ⁻¹' A ∈ 𝓝[c.target] (c.toFun x) := by
    refine (c.continuousOn_invFun _ hxt).preimage_mem_nhdsWithin ?_
    rw [c.left_inv' hx]
    exact hA
  obtain ⟨K, hK, hKA⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 h1
  have hD : c.domain ∈ 𝓝 (c.toFun x) := by
    rw [c.target_eq] at hxt
    exact c.open_domain.mem_nhds hxt.1
  have hS : {q : ℝ × X | q.2 ∈ c.source} ∈ 𝓝 ((0 : ℝ), x) :=
    (c.open_source.preimage continuous_snd).mem_nhds
      (show ((0 : ℝ), x) ∈ Prod.snd ⁻¹' c.source from hx)
  have h2 : g ⁻¹' (K ∩ c.domain) ∈ 𝓝 ((0 : ℝ), x) := by
    refine ((hg (0, x) hx).continuousAt hS).preimage_mem_nhds ?_
    rw [g0]
    exact Filter.inter_mem hK hD
  obtain ⟨u, v, hu, h0u, hv, hxv, huv⟩ := mem_nhds_prod_iff'.1 h2
  obtain ⟨δ, hδ, hδu⟩ := Metric.isOpen_iff.1 hu 0 h0u
  have key : ∀ y ∈ v ∩ c.source, ∀ τ : ℝ, 0 ≤ τ → τ ≤ δ / 2 →
      g (τ, y) ∈ c.target ∧ c.invFun (g (τ, y)) ∈ A := by
    intro y hy τ h4 h5
    have h6 : τ ∈ u := by
      refine hδu ?_
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg h4]
      linarith
    have h7 : g (τ, y) ∈ K ∩ c.domain := huv ⟨h6, hy.1⟩
    have h8 : c.toFun y ∈ c.target := c.map_source' hy.2
    rw [c.target_eq] at h8
    have h9 : g (τ, y) ∈ c.target := by
      rw [c.target_eq]
      exact ⟨h7.2, fun r ↦ add_nonneg (h8.2 r) h4⟩
    exact ⟨h9, hKA ⟨h7.1, h9⟩⟩
  -- the bump function
  obtain ⟨b, V, hV, hxV, hb0, hb1⟩ := exists_bump (hv.inter c.open_source) isClosed_singleton
    (singleton_subset_iff.2 ⟨hxv, hx⟩)
  obtain ⟨θ, hθ⟩ : ∃ θ : X → ℝ, ∀ y, θ y = δ / 2 * max 0 (min 1 (1 - b y)) := ⟨_, fun _ ↦ rfl⟩
  have hθc : Continuous θ := by
    rw [show θ = fun y ↦ δ / 2 * max 0 (min 1 (1 - b y)) from funext hθ]
    exact continuous_const.mul (continuous_const.max (continuous_const.min
      (continuous_const.sub b.continuous)))
  have hθ0 : ∀ y, 0 ≤ θ y := fun y ↦ by
    rw [hθ]
    exact mul_nonneg (half_pos hδ).le (le_max_left _ _)
  have hθ1 : ∀ y, θ y ≤ δ / 2 := fun y ↦ by
    rw [hθ]
    exact mul_le_of_le_one_right (half_pos hδ).le (max_le zero_le_one (min_le_left _ _))
  have hθV : ∀ y ∈ V, θ y = δ / 2 := fun y hy ↦ by
    rw [hθ, hb0 y hy, sub_zero, min_self, max_eq_right zero_le_one, mul_one]
  have hθ' : ∀ y, y ∉ v ∩ c.source → ∀ᶠ y' in 𝓝 y, θ y' = 0 := fun y hy ↦
    (hb1 y hy).mono fun y' hy' ↦ by
      rw [hθ, hy', sub_self, min_eq_right zero_le_one, max_self, mul_zero]
  -- the homotopy
  have hτ : ∀ q : I × X, 0 ≤ (q.1 : ℝ) * θ q.2 ∧ (q.1 : ℝ) * θ q.2 ≤ δ / 2 := fun q ↦
    ⟨mul_nonneg q.1.2.1 (hθ0 _), (mul_le_of_le_one_left (hθ0 _) q.1.2.2).trans (hθ1 _)⟩
  let H : I × X → X := fun q ↦
    if q.2 ∈ v ∩ c.source then c.invFun (g ((q.1 : ℝ) * θ q.2, q.2)) else q.2
  have H1 : ∀ q : I × X, q.2 ∈ v ∩ c.source → H q = c.invFun (g ((q.1 : ℝ) * θ q.2, q.2)) :=
    fun q hq ↦ if_pos hq
  have H2 : ∀ q : I × X, (q.1 : ℝ) * θ q.2 = 0 → H q = q.2 := by
    intro q hq
    by_cases h4 : q.2 ∈ v ∩ c.source
    · rw [H1 q h4, hq, g0]
      exact c.left_inv' h4.2
    · exact if_neg h4
  have H3 : ∀ q : I × X, 0 < (q.1 : ℝ) * θ q.2 → H q ∈ P := by
    intro q hq
    have h4 : q.2 ∈ v ∩ c.source := by
      by_contra h4
      have h5 : θ q.2 = 0 := (hθ' _ h4).self_of_nhds
      rw [h5, mul_zero] at hq
      exact lt_irrefl _ hq
    have h5 : g ((q.1 : ℝ) * θ q.2, q.2) ∈ c.target := (key q.2 h4 _ (hτ q).1 (hτ q).2).1
    have h6 : c.invFun (g ((q.1 : ℝ) * θ q.2, q.2)) ∈ c.source := c.map_target' h5
    rw [H1 q h4]
    refine hP _ fun j hj ↦ ?_
    by_cases hjs : j ∈ s
    · have h7 := (c.mem_iff _ h6 ⟨j, hjs⟩).1 hj
      rw [c.right_inv' h5] at h7
      have h8 : c.toFun q.2 ∈ c.target := c.map_source' h4.2
      rw [c.target_eq] at h8
      have h9 : 0 < (c.toFun q.2).1 ⟨j, hjs⟩ + (q.1 : ℝ) * θ q.2 :=
        add_pos_of_nonneg_of_pos (h8.2 _) hq
      exact h9.ne' h7
    · exact c.notMem _ h6 j hjs hj
  have Hc : Continuous H := by
    rw [continuous_iff_continuousAt]
    intro q
    by_cases hq : q.2 ∈ v ∩ c.source
    · have hU : IsOpen {q : I × X | q.2 ∈ v ∩ c.source} :=
        (hv.inter c.open_source).preimage continuous_snd
      have h4 : Continuous fun q : I × X ↦ ((q.1 : ℝ) * θ q.2, q.2) :=
        ((continuous_subtypeVal.comp continuous_fst).mul (hθc.comp continuous_snd)).prodMk
          continuous_snd
      have h5 : ContinuousOn (fun q : I × X ↦ g ((q.1 : ℝ) * θ q.2, q.2))
          {q | q.2 ∈ v ∩ c.source} := hg.comp h4.continuousOn fun q hq ↦ hq.2
      have h6 : ContinuousOn (fun q : I × X ↦ c.invFun (g ((q.1 : ℝ) * θ q.2, q.2)))
          {q | q.2 ∈ v ∩ c.source} :=
        c.continuousOn_invFun.comp h5 fun q hq ↦ (key q.2 hq _ (hτ q).1 (hτ q).2).1
      exact (h6.congr fun q hq ↦ H1 q hq).continuousAt (hU.mem_nhds hq)
    · have h4 : ∀ᶠ q' : I × X in 𝓝 q, θ q'.2 = 0 :=
        (continuous_snd.tendsto q).eventually (hθ' _ hq)
      refine continuous_snd.continuousAt.congr (h4.mono fun q' hq' ↦ ?_)
      exact (H2 q' (mul_eq_zero_of_right _ hq')).symm
  refine ⟨⟨H, Hc⟩, fun y ↦ H2 (0, y) (mul_eq_zero_of_left rfl _), fun t y hy ↦ ?_, fun t y ↦ ?_, ?_⟩
  · refine H2 (t, y) (mul_eq_zero_of_right _ ?_)
    refine (hθ' y fun h4 ↦ hy ?_).self_of_nhds
    have h5 := (key y h4 0 le_rfl (half_pos hδ).le).2
    rw [g0, c.left_inv' h4.2] at h5
    exact h5
  · rcases (hτ (t, y)).1.eq_or_lt with h4 | h4
    · exact Or.inl (H2 (t, y) h4.symm)
    · exact Or.inr (H3 (t, y) h4)
  · filter_upwards [hV.mem_nhds (hxV rfl)] with y hy
    refine H3 (1, y) (mul_pos ?_ ?_)
    · exact zero_lt_one' ℝ
    · rw [hθV y hy]
      exact half_pos hδ

/-- The same for a point with corner coordinates in the sense of `CornerAt`. -/
theorem CornerAt.exists_push {n : ℕ} {X J : Type} [TopologicalSpace X] [NormalSpace X] [T1Space X]
    {F : J → Set X} {x : X} (hx : CornerAt n F x) {P : Set X} (hP : ∀ y, (∀ j, y ∉ F j) → y ∈ P)
    {A : Set X} (hA : A ∈ 𝓝 x) :
    ∃ H : C(I × X, X), (∀ y, H (0, y) = y) ∧ (∀ t, ∀ y ∉ A, H (t, y) = y) ∧
      (∀ t y, H (t, y) = y ∨ H (t, y) ∈ P) ∧ ∀ᶠ y in 𝓝 x, H (1, y) ∈ P := by
  obtain ⟨s, O, tO, c, hxc, -⟩ := hx
  exact c.exists_push hxc hP hA

end AsphericalHopfQuestion.Aspherical
