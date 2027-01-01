/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import SmoothAsphericalDimFour.Aspherical.HigherHomotopy
public import SmoothAsphericalDimFour.Aspherical.Reflection

/-!
# The product with a circle

This raises the dimension by one.  For a manifold `M` and a map `f : M → M` the map `f × id` of
`M × S¹` keeps the properties that we need.

* `exists_isManifold_prod_circle`: `M × S¹` is a smooth manifold of dimension `n + 1`.
* `higherHomotopyTrivial_prod_circle`: it is aspherical if `M` is.
* `surjective_pi_one_prod`, `not_injective_pi_one_prod`: what `f × id` does on `π₁`.
-/

@[expose] public section

open Set Topology Metric
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace SmoothAsphericalDimFour.Smooth

open SmoothAsphericalDimFour.Aspherical

/-! ## Changing the model space -/

theorem exists_isManifold_model {E E' M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] (e : E ≃L[ℝ] E') [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] :
    ∃ _ : ChartedSpace E' M, IsManifold 𝓘(ℝ, E') ∞ M := by
  let h : OpenPartialHomeomorph E E' := e.toHomeomorph.toOpenPartialHomeomorph
  let C : ChartedSpace E' M :=
    { atlas := (fun c : OpenPartialHomeomorph M E => c.trans h) '' atlas E M
      chartAt := fun x => (chartAt E x).trans h
      mem_chart_source := fun x => ⟨mem_chart_source E x, mem_univ _⟩
      chart_mem_atlas := fun x => mem_image_of_mem _ (chart_mem_atlas E x) }
  refine ⟨C, isManifold_of_contDiffOn _ _ _ fun a b ha hb => ?_⟩
  obtain ⟨c, hc, rfl⟩ := ha
  obtain ⟨c', hc', rfl⟩ := hb
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp,
    Function.comp_id, preimage_id_eq, id_eq, range_id, inter_univ]
  set U := ((c.trans h).symm.trans (c'.trans h)).source with hU
  have h1 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c.symm c.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc)
  have h2 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c' c'.source :=
    contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc')
  have h3 : ContDiffOn ℝ ∞ (c' ∘ c.symm) (e ⁻¹' U) :=
    contMDiffOn_iff_contDiffOn.1 (h2.comp
      (h1.mono fun y hy => show y ∈ c.target by simpa [h] using hy.1.2)
      fun y hy => show c.symm y ∈ c'.source by simpa [h] using hy.2.1)
  have h4 : ContDiffOn ℝ ∞ (e ∘ (c' ∘ c.symm) ∘ e.symm) U := by
    refine e.contDiff.comp_contDiffOn (h3.comp e.symm.contDiff.contDiffOn fun y hy => ?_)
    change e (e.symm y) ∈ U
    rwa [e.apply_symm_apply]
  exact h4.congr fun y _ => rfl

set_option synthInstance.maxHeartbeats 200000 in
theorem exists_isManifold_prod_circle {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M] :
    ∃ _ : ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) (M × Circle),
      IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞ (M × Circle) := by
  let E := EuclideanSpace ℝ (Fin n)
  let F := EuclideanSpace ℝ (Fin 1)
  letI C : ChartedSpace (E × F) (M × Circle) := prodChartedSpace E M F Circle
  haveI : IsManifold 𝓘(ℝ, E × F) ∞ (M × Circle) := by
    rw [modelWithCornersSelf_prod]
    exact IsManifold.prod M Circle
  have hd : Module.finrank ℝ (E × F) = Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin,
      finrank_euclideanSpace_fin]
  exact exists_isManifold_model (ContinuousLinearEquiv.ofFinrankEq hd)

/-! ## Homotopy groups of a product -/

theorem subsingleton_homotopyGroup_prod {N X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {y : Y} (hX : Subsingleton (HomotopyGroup N X x))
    (hY : Subsingleton (HomotopyGroup N Y y)) :
    Subsingleton (HomotopyGroup N (X × Y) (x, y)) := by
  rw [subsingleton_homotopyGroup_iff] at hX hY ⊢
  intro f
  let f₁ : GenLoop N X x := ⟨ContinuousMap.fst.comp f.1, fun t ht => congrArg Prod.fst (f.2 t ht)⟩
  let f₂ : GenLoop N Y y := ⟨ContinuousMap.snd.comp f.1, fun t ht => congrArg Prod.snd (f.2 t ht)⟩
  obtain ⟨H₁⟩ := hX f₁
  obtain ⟨H₂⟩ := hY f₂
  refine ⟨{ toFun := fun p => (H₁ p, H₂ p)
            continuous_toFun := H₁.continuous.prodMk H₂.continuous
            map_zero_left := fun t => Prod.ext (H₁.apply_zero t) (H₂.apply_zero t)
            map_one_left := fun t => Prod.ext (H₁.apply_one t) (H₂.apply_one t)
            prop' := fun s t ht => ?_ }⟩
  exact Prod.ext (H₁.prop s t ht) (H₂.prop s t ht)

theorem weaklyContractible_real : WeaklyContractible (univ : Set ℝ) := by
  refine ⟨univ_nonempty, fun ι _ f hf _ => ?_⟩
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq (Y := ℝ) (isClosed_sphere (x := (0 : ι → ℝ))
    (ε := 1)) ⟨_, hf.restrict⟩
  refine ⟨g, g.continuous.continuousOn, fun _ _ => mem_univ _, fun z hz => ?_⟩
  exact DFunLike.congr_fun hg ⟨z, hz⟩

theorem subsingleton_homotopyGroup_circle {k : ℕ} (hk : 2 ≤ k) (z : Circle) :
    Subsingleton (HomotopyGroup.Pi k Circle z) :=
  (Circle.isCoveringMap_exp.liftsCubes Circle.exp_surjective).subsingleton_homotopyGroup
    weaklyContractible_real hk z

theorem higherHomotopyTrivial_prod_circle {M : Type*} [TopologicalSpace M]
    (h : HigherHomotopyTrivial M) : HigherHomotopyTrivial (M × Circle) := fun k hk p =>
  subsingleton_homotopyGroup_prod (h k hk p.1) (subsingleton_homotopyGroup_circle hk p.2)

/-! ## The fundamental group of a product -/

variable {M C : Type*} [TopologicalSpace M] [TopologicalSpace C]

theorem surjective_pi_one_prod (f : C(M, M)) (x : M) (c : C)
    (hf : Function.Surjective (FundamentalGroup.map f x)) :
    Function.Surjective (FundamentalGroup.map (f.prodMap (ContinuousMap.id C)) (x, c)) := by
  intro g
  obtain ⟨a, ha⟩ := hf (FundamentalGroup.fromPath (Path.Homotopic.projLeft g.toPath))
  refine ⟨FundamentalGroup.fromPath
    (Path.Homotopic.prod a.toPath (Path.Homotopic.projRight g.toPath)), ?_⟩
  have h1 : a.toPath.map f = Path.Homotopic.projLeft g.toPath :=
    congrArg FundamentalGroup.toPath ha
  have h2 : ∀ (p : Path.Homotopic.Quotient x x) (q : Path.Homotopic.Quotient c c),
      (Path.Homotopic.prod p q).map (f.prodMap (ContinuousMap.id C)) =
        Path.Homotopic.prod (p.map f) q := by
    intro p q
    induction p using Path.Homotopic.Quotient.ind
    induction q using Path.Homotopic.Quotient.ind
    rfl
  change FundamentalGroup.fromPath _ = g
  refine (congrArg FundamentalGroup.fromPath ((h2 _ _).trans ?_))
  rw [h1]
  exact Path.Homotopic.prod_projLeft_projRight g.toPath

theorem not_injective_pi_one_prod (f : C(M, M)) (x : M) (c : C)
    (hf : ¬ Function.Injective (FundamentalGroup.map f x)) :
    ¬ Function.Injective (FundamentalGroup.map (f.prodMap (ContinuousMap.id C)) (x, c)) := by
  intro hinj
  apply hf
  intro a b hab
  have h2 : ∀ p : Path.Homotopic.Quotient x x,
      (Path.Homotopic.prod p (Path.Homotopic.Quotient.refl c)).map
          (f.prodMap (ContinuousMap.id C)) =
        Path.Homotopic.prod (p.map f) (Path.Homotopic.Quotient.refl c) := by
    intro p
    induction p using Path.Homotopic.Quotient.ind
    rfl
  have h := @hinj (FundamentalGroup.fromPath
      (Path.Homotopic.prod a.toPath (Path.Homotopic.Quotient.refl c)))
    (FundamentalGroup.fromPath
      (Path.Homotopic.prod b.toPath (Path.Homotopic.Quotient.refl c))) (by
    have hab' : a.toPath.map f = b.toPath.map f := congrArg FundamentalGroup.toPath hab
    refine congrArg FundamentalGroup.fromPath ((h2 _).trans (Eq.trans ?_ (h2 _).symm))
    rw [hab'])
  have h' := congrArg (fun g => Path.Homotopic.projLeft (FundamentalGroup.toPath g)) h
  exact congrArg FundamentalGroup.fromPath
    ((Path.Homotopic.projLeft_prod a.toPath (Path.Homotopic.Quotient.refl c)).symm.trans
      (h'.trans (Path.Homotopic.projLeft_prod b.toPath (Path.Homotopic.Quotient.refl c))))

end SmoothAsphericalDimFour.Smooth
