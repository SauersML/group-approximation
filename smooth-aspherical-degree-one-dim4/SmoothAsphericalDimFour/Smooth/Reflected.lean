/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import SmoothAsphericalDimFour.Smooth.LevelSet

/-!
# The smooth reflected manifold

Let `X` be a manifold without boundary of dimension `n` and `g j : X → ℝ` finitely many smooth functions
whose derivatives are independent at each point where they vanish.  The set
`{(x, u) ∈ X × ℝ^J | u j ^ 2 = g j x}` is a smooth `n`-manifold (`reflectedSet_isManifold`).  It is the
manifold that one gets by reflecting `{x | ∀ j, 0 ≤ g j x}` in the faces `g j = 0`, and it is compact if
that set is compact (`isCompact_reflectedSet`).
-/

@[expose] public section

open Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace SmoothAsphericalDimFour.Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {J : Type*} [Fintype J]

/-- The points `(x, u)` with `u j ^ 2 = g j x` for all `j`. -/
def reflectedSet (g : J → X → ℝ) : Set (X × (J → ℝ)) :=
  {p | ∀ j, p.2 j ^ 2 = g j p.1}

/-- At each point, the derivatives of the functions that vanish there are independent. -/
def IsRegularFamily (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*}
    [TopologicalSpace X] [ChartedSpace E X] {J : Type*} (g : J → X → ℝ) : Prop :=
  ∀ x : X, Function.Surjective fun (v : E) (j : {j // g j x = 0}) =>
    fderiv ℝ (g j ∘ (chartAt E x).symm) (chartAt E x x) v

/-- The product `X × F` as a manifold modelled on `E × F`. -/
@[implicit_reducible]
def prodCharts (E F X : Type*) [NormedAddCommGroup E] [NormedAddCommGroup F]
    [TopologicalSpace X] [ChartedSpace E X] : ChartedSpace (E × F) (X × F) :=
  prodChartedSpace E X F F

theorem prodCharts_isManifold (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    letI := prodCharts E F X
    IsManifold 𝓘(ℝ, E × F) ∞ (X × F) := by
  letI := prodCharts E F X
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod X F

theorem exists_sliceChart_reflected {g : J → X → ℝ} (hg : ∀ j, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (g j))
    (hreg : IsRegularFamily E g) {n : ℕ} (hn : Module.finrank ℝ E = n)
    (p : reflectedSet g) :
    letI := prodCharts E (J → ℝ) X
    ∃ s : SliceChart (E × (J → ℝ)) (J → ℝ) (reflectedSet g) n, (p : X × (J → ℝ)) ∈ s.e.source := by
  classical
  letI := prodCharts E (J → ℝ) X
  haveI := prodCharts_isManifold (E := E) (X := X) (J → ℝ)
  obtain ⟨⟨x, u⟩, hp⟩ := p
  set f : X × (J → ℝ) → (J → ℝ) := fun q j => q.2 j ^ 2 - g j q.1 with hfdef
  have hZ : reflectedSet g = f ⁻¹' {0} := by
    ext q
    simp only [reflectedSet, mem_setOf_eq, mem_preimage, mem_singleton_iff, funext_iff, hfdef,
      Pi.zero_apply, sub_eq_zero]
  have hf : ContMDiff 𝓘(ℝ, E × (J → ℝ)) 𝓘(ℝ, J → ℝ) ∞ f := by
    rw [modelWithCornersSelf_prod]
    refine contMDiff_pi_space.2 fun j => ?_
    have h1 : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, J → ℝ)) 𝓘(ℝ) ∞
        (fun q : X × (J → ℝ) => q.2 j) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : J => ℝ) j).contDiff.contMDiff.comp
        contMDiff_snd
    have h2 := ((contDiff_id.pow 2).contMDiff (n := ∞)).comp h1
    exact h2.sub ((hg j).comp contMDiff_fst)
  have hdim : n + Module.finrank ℝ (J → ℝ) = Module.finrank ℝ (E × (J → ℝ)) := by
    rw [Module.finrank_prod, hn]
  have hsur : Function.Surjective (fderiv ℝ (f ∘ (chartAt (E × (J → ℝ)) (x, u)).symm)
      (chartAt (E × (J → ℝ)) (x, u) (x, u))) := by
    set φ := chartAt E x with hφ
    set a := φ x with ha
    have haT : a ∈ φ.target := φ.map_source (mem_chart_source E x)
    have hcomp : f ∘ (chartAt (E × (J → ℝ)) (x, u)).symm =
        fun q : E × (J → ℝ) => fun j => q.2 j ^ 2 - g j (φ.symm q.1) := rfl
    have hat : chartAt (E × (J → ℝ)) (x, u) (x, u) = (a, u) := rfl
    have hgd : ∀ j, DifferentiableAt ℝ (g j ∘ φ.symm) a := fun j => by
      have h1 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ.symm φ.target := contMDiffOn_chart_symm
      have h2 := contMDiffOn_iff_contDiffOn.1 ((hg j).comp_contMDiffOn h1)
      exact (h2.contDiffAt (φ.open_target.mem_nhds haT)).differentiableAt (by simp)
    set D : J → E →L[ℝ] ℝ := fun j => fderiv ℝ (g j ∘ φ.symm) a with hD
    let L : E × (J → ℝ) →L[ℝ] (J → ℝ) := ContinuousLinearMap.pi fun j =>
      (2 * u j) • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : J => ℝ) j).comp
        (ContinuousLinearMap.snd ℝ E (J → ℝ))) - (D j).comp (ContinuousLinearMap.fst ℝ E (J → ℝ))
    have hL : HasFDerivAt (f ∘ (chartAt (E × (J → ℝ)) (x, u)).symm) L (a, u) := by
      rw [hcomp]
      refine hasFDerivAt_pi'' fun j => ?_
      have h1 : HasFDerivAt (fun q : E × (J → ℝ) => q.2 j)
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : J => ℝ) j).comp
            (ContinuousLinearMap.snd ℝ E (J → ℝ))) (a, u) :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : J => ℝ) j).comp
          (ContinuousLinearMap.snd ℝ E (J → ℝ))).hasFDerivAt
      have h2 : HasFDerivAt (fun q : E × (J → ℝ) => g j (φ.symm q.1))
          ((D j).comp (ContinuousLinearMap.fst ℝ E (J → ℝ))) (a, u) :=
        ((hgd j).hasFDerivAt.comp (a, u) (hasFDerivAt_fst (p := (a, u))) :)
      have h3 := (h1.pow 2).sub h2
      refine h3.congr_fderiv ?_
      ext v <;> simp [L]
    rw [hat, hL.fderiv]
    intro c
    obtain ⟨v, hv⟩ := hreg x fun j => -c j.1
    refine ⟨(v, fun j => if u j = 0 then 0 else (c j + D j v) / (2 * u j)), ?_⟩
    funext j
    have hLj : L (v, fun j => if u j = 0 then 0 else (c j + D j v) / (2 * u j)) j =
        2 * u j * (if u j = 0 then 0 else (c j + D j v) / (2 * u j)) - D j v := by
      simp [L]
    rw [hLj]
    by_cases hu : u j = 0
    · have hg0 : g j x = 0 := by
        have h := hp j
        simp only [hu] at h
        simpa using h.symm
      have h := congrFun hv ⟨j, hg0⟩
      change D j v = -c j at h
      rw [if_pos hu, h, hu]
      ring
    · rw [if_neg hu]
      field_simp
      ring
  obtain ⟨s, hs⟩ := exists_sliceChart hf hdim (x, u) hsur
  exact ⟨⟨s.e, s.smooth, s.smooth_symm, fun q hq => by rw [hZ]; exact s.mem_iff q hq⟩, hs⟩

/-- **The reflected set is a smooth manifold.** -/
theorem reflectedSet_isManifold {g : J → X → ℝ} (hg : ∀ j, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (g j))
    (hreg : IsRegularFamily E g) {n : ℕ} (hn : Module.finrank ℝ E = n) :
    ∃ _ : ChartedSpace (EuclideanSpace ℝ (Fin n)) (reflectedSet g),
      IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ (reflectedSet g) := by
  letI := prodCharts E (J → ℝ) X
  have h := exists_sliceChart_reflected hg hreg hn
  choose c hc using h
  exact ⟨SliceChart.chartedSpace c hc, SliceChart.isManifold c hc⟩

theorem isCompact_reflectedSet [T2Space X] {g : J → X → ℝ} (hg : ∀ j, Continuous (g j))
    (hK : IsCompact {x | ∀ j, 0 ≤ g j x}) : IsCompact (reflectedSet g) := by
  have hclosed : IsClosed (reflectedSet g) := by
    have h : reflectedSet g = ⋂ j, {p : X × (J → ℝ) | p.2 j ^ 2 = g j p.1} := by
      ext p
      simp [reflectedSet]
    rw [h]
    exact isClosed_iInter fun j => isClosed_eq (by fun_prop) ((hg j).comp continuous_fst)
  have hC : ∀ j, ∃ C : ℝ, ∀ x ∈ {x | ∀ j, 0 ≤ g j x}, g j x ≤ C := fun j => by
    obtain ⟨C, hC⟩ := hK.bddAbove_image (hg j).continuousOn
    exact ⟨C, fun x hx => hC (mem_image_of_mem _ hx)⟩
  choose C hC using hC
  refine (hK.prod (isCompact_univ_pi fun j => isCompact_Icc
    (a := -(C j + 1)) (b := C j + 1))).of_isClosed_subset hclosed fun p hp => ?_
  have hx : p.1 ∈ {x | ∀ j, 0 ≤ g j x} := fun j => (hp j) ▸ sq_nonneg _
  refine ⟨hx, fun j _ => ?_⟩
  have h1 : p.2 j ^ 2 ≤ C j := (hp j).le.trans (hC j _ hx)
  have h2 : 0 ≤ C j := (sq_nonneg _).trans h1
  constructor <;> nlinarith [sq_nonneg (p.2 j - 1), sq_nonneg (p.2 j + 1)]

end SmoothAsphericalDimFour.Smooth
