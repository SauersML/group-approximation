/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Smooth right inverses with prescribed values (the induction step of `lem:tubes`)

`exists_smooth_rightInverse`: a smooth family `σ x : F →L E` of right inverses of `A`, which is killed by
the functional `B q` where `g q x ≤ δ`, and which equals the given smooth families `τ i` on the closed
sets `K i`.  The families `τ i` must be such right inverses on their open sets and agree on overlaps.
-/

@[expose] public section

open Set Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace SmoothAsphericalDimFour.Geometry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
variable {Q ι : Type*} [Finite Q] [Finite ι]

/-- A right inverse of `A` that is killed by finitely many functionals exists, if `A` together with
these functionals is onto. -/
theorem exists_rightInverse_kill {n : Type*} [Finite n] (A : E →L[ℝ] F) (B : n → E →L[ℝ] ℝ)
    (h : ∀ (b : n → ℝ) (c : F), ∃ x, (∀ k, B k x = b k) ∧ A x = c) :
    ∃ σ : F →L[ℝ] E, A.comp σ = ContinuousLinearMap.id ℝ F ∧ ∀ k, (B k).comp σ = 0 := by
  set M : E →ₗ[ℝ] (n → ℝ) × F :=
    (LinearMap.pi fun k => (B k : E →ₗ[ℝ] ℝ)).prod (A : E →ₗ[ℝ] F) with hM
  have hsurj : LinearMap.range M = ⊤ := by
    refine LinearMap.range_eq_top.2 fun p => ?_
    obtain ⟨x, h1, h2⟩ := h p.1 p.2
    exact ⟨x, Prod.ext (funext h1) h2⟩
  obtain ⟨N, hN⟩ := M.exists_rightInverse_of_surjective hsurj
  set σ : F →ₗ[ℝ] E := N.comp (LinearMap.inr ℝ (n → ℝ) F) with hσ
  have key : ∀ c, M (σ c) = (0, c) := fun c => by
    have := LinearMap.congr_fun hN (0, c)
    simpa [hσ] using this
  refine ⟨σ.toContinuousLinearMap, ?_, fun k => ?_⟩
  · refine ContinuousLinearMap.ext fun c => ?_
    exact congrArg Prod.snd (key c)
  · refine ContinuousLinearMap.ext fun c => ?_
    exact congrFun (congrArg Prod.fst (key c)) k

/-- **Smooth right inverses with prescribed values.** -/
theorem exists_smooth_rightInverse (A : E →L[ℝ] F) (B : Q → E →L[ℝ] ℝ) (g : Q → E → ℝ)
    (hg : ∀ q, Continuous (g q)) (δ : ℝ) (O K : ι → Set E) (hO : ∀ i, IsOpen (O i))
    (hK : ∀ i, IsClosed (K i)) (hKO : ∀ i, K i ⊆ O i) (τ : ι → E → F →L[ℝ] E)
    (hτ : ∀ i, ContDiffOn ℝ ∞ (τ i) (O i))
    (hτA : ∀ i, ∀ x ∈ O i, A.comp (τ i x) = ContinuousLinearMap.id ℝ F)
    (hτB : ∀ i, ∀ x ∈ O i, ∀ q, g q x ≤ δ → (B q).comp (τ i x) = 0)
    (hττ : ∀ i j, ∀ x ∈ O i, x ∈ O j → τ i x = τ j x)
    (hloc : ∀ x, ∃ σ : F →L[ℝ] E, A.comp σ = ContinuousLinearMap.id ℝ F ∧
      ∀ q, g q x ≤ δ → (B q).comp σ = 0) :
    ∃ σ : E → F →L[ℝ] E, ContDiff ℝ ∞ σ ∧ (∀ x, A.comp (σ x) = ContinuousLinearMap.id ℝ F) ∧
      (∀ x q, g q x ≤ δ → (B q).comp (σ x) = 0) ∧ ∀ i, ∀ x ∈ K i, σ x = τ i x := by
  set t : E → Set (F →L[ℝ] E) := fun x =>
    {σ | A.comp σ = ContinuousLinearMap.id ℝ F ∧ (∀ q, g q x ≤ δ → (B q).comp σ = 0) ∧
      ∀ i, x ∈ K i → σ = τ i x} with ht
  have hconv : ∀ x, Convex ℝ (t x) := by
    intro x σ₁ h₁ σ₂ h₂ a b ha hb hab
    refine ⟨?_, fun q hq => ?_, fun i hi => ?_⟩
    · rw [ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_smul,
        ContinuousLinearMap.comp_smul, h₁.1, h₂.1, ← add_smul, hab, one_smul]
    · rw [ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_smul,
        ContinuousLinearMap.comp_smul, h₁.2.1 q hq, h₂.2.1 q hq, smul_zero, smul_zero, add_zero]
    · rw [h₁.2.2 i hi, h₂.2.2 i hi, ← add_smul, hab, one_smul]
  have local' : ∀ x : E, ∃ U ∈ 𝓝 x, ∃ s : E → F →L[ℝ] E,
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F →L[ℝ] E) ∞ s U ∧ ∀ y ∈ U, s y ∈ t y := by
    intro x
    have hfar : ∀ᶠ y in 𝓝 x, ∀ j, x ∉ K j → y ∉ K j := by
      refine eventually_all.2 fun j => ?_
      by_cases h : x ∈ K j
      · exact Eventually.of_forall fun _ h' => absurd h h'
      · filter_upwards [(hK j).isOpen_compl.mem_nhds h] with y hy _
        exact hy
    by_cases hx : ∃ i, x ∈ K i
    · obtain ⟨i, hi⟩ := hx
      have hnear : ∀ᶠ y in 𝓝 x, ∀ j, x ∈ K j → y ∈ O j := by
        refine eventually_all.2 fun j => ?_
        by_cases h : x ∈ K j
        · filter_upwards [(hO j).mem_nhds (hKO j h)] with y hy _
          exact hy
        · exact Eventually.of_forall fun _ h' => absurd h' h
      have hU : ∀ᶠ y in 𝓝 x, y ∈ O i ∧ τ i y ∈ t y := by
        filter_upwards [hfar, hnear, (hO i).mem_nhds (hKO i hi)] with y h1 h2 h3
        refine ⟨h3, hτA i y h3, hτB i y h3, fun j hj => ?_⟩
        have hxj : x ∈ K j := by
          by_contra h
          exact h1 j h hj
        exact hττ i j y h3 (h2 j hxj)
      have hsub : {y | y ∈ O i ∧ τ i y ∈ t y} ⊆ O i := fun _ h => And.left h
      exact ⟨{y | y ∈ O i ∧ τ i y ∈ t y}, hU, τ i,
        ((hτ i).mono hsub).contMDiffOn, fun y hy => And.right hy⟩
    · obtain ⟨σ, h1, h2⟩ := hloc x
      have hg' : ∀ᶠ y in 𝓝 x, ∀ q, g q y ≤ δ → g q x ≤ δ := by
        refine eventually_all.2 fun q => ?_
        by_cases h : g q x ≤ δ
        · exact Eventually.of_forall fun _ _ => h
        · filter_upwards [(hg q).continuousAt.eventually_const_lt (not_le.1 h)] with y hy h'
          exact absurd h' (not_le.2 hy)
      have hU : ∀ᶠ y in 𝓝 x, σ ∈ t y := by
        filter_upwards [hfar, hg'] with y h3 h4
        refine ⟨h1, fun q hq => h2 q (h4 q hq), fun j hj => ?_⟩
        exact absurd hj (h3 j fun h => hx ⟨j, h⟩)
      exact ⟨{y | σ ∈ t y}, hU, fun _ => σ, contMDiffOn_const, fun y hy => hy⟩
  obtain ⟨s, hs⟩ := exists_contMDiffMap_forall_mem_convex_of_local (I := 𝓘(ℝ, E)) (n := ⊤)
    hconv local'
  exact ⟨s, contMDiff_iff_contDiff.1 s.contMDiff, fun x => (hs x).1, fun x => (hs x).2.1,
    fun i x hx => (hs x).2.2 i hx⟩

end SmoothAsphericalDimFour.Geometry
