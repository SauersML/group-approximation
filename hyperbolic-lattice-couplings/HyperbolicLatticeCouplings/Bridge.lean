/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HyperbolicLatticeCouplings.Defs
public import HyperbolicLatticeCouplings.Taut.Frame.Quaternionic
public import HyperbolicLatticeCouplings.Taut.Isometries.Lattices
public import HyperbolicLatticeCouplings.Taut.Lattice.Orientation
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# From the definitions of the statement to those of the proof

The statement is written with as few notions as possible: the hyperbolic distance is a formula on
the unit ball, an isometry is a map of the ball, and the integrability of a coupling is stated with
a cocycle. The proof has definitions of its own, in the namespace `Lib`, that are easier to work
with. This file goes from the first to the second.

* `hypDist_val`: the formula for the distance is the distance of the metric space `Lib.Taut.Hyp`.
* `isomEquiv`: the two isometry groups are isomorphic. The isomorphism is a homeomorphism, so it
  carries Haar measures and lattices along (`IsLattice.map`).
* `isGivenByIsometries_of_taut`: the equation for the family of isometries has the two groups in
  the other order there, so the family is replaced by its inverse; `measurable_symm_apply` shows
  that this is measurable too.
* `integrable_of_taut` and `measureEquivalent_of_taut` are the first two theorems, obtained from
  `Lib.Taut.theoremOne` and `Lib.Taut.Quaternionic.measureEquivalent_lattice`.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal Matrix Quaternion

namespace HyperbolicLatticeCouplings

open Lib

section Couplings

variable {A B : Type*} [Group A] [Group B] {Ω : Type*} [MeasurableSpace Ω] [MulAction (A × B) Ω]
  {m : Measure Ω}

theorem IsLeftDomain.toTaut {Y : Set Ω} (h : IsLeftDomain A B m Y) : Taut.IsLeftDomain A B m Y :=
  ⟨h.measurableSet, h.measure_ne_top, h.existsUnique⟩

theorem IsRightDomain.toTaut {X : Set Ω} (h : IsRightDomain A B m X) :
    Taut.IsRightDomain A B m X :=
  ⟨h.measurableSet, h.measure_ne_top, h.existsUnique⟩

theorem IsCoupling.toTaut (h : IsCoupling A B m) : Taut.IsCoupling A B m :=
  ⟨fun g => (h.measurePreserving g).measurable, fun g => (h.measurePreserving g).map_eq, h.ne_zero,
    h.left.imp fun _ hY => hY.toTaut, h.right.imp fun _ hX => hX.toTaut⟩

theorem IsErgodic.toTaut (h : IsErgodic A B m) : Taut.IsErgodic A B m :=
  fun E hE hi => h E hE fun g ω => Set.ext_iff.1 (hi g) ω

theorem wordLength_eq {G : Type*} [Group G] (S : Finset G) (g : G) :
    wordLength S g = WordMetric.wordNorm (S : Set G) g := by
  have h : {k : ℕ | ∃ l : List G, (∀ s ∈ l, s ∈ S) ∧ l.prod = g ∧ l.length = k} =
      WordMetric.wordLengths (S : Set G) g := by
    ext k
    exact ⟨fun ⟨l, h1, h2, h3⟩ => ⟨l, ⟨fun x hx => Finset.mem_coe.2 (h1 x hx), h2⟩, h3⟩,
      fun ⟨l, h, h3⟩ => ⟨l, fun x hx => Finset.mem_coe.1 (h.letters x hx), h.prod_eq, h3⟩⟩
  exact congrArg sInf h

theorem IsRightIntegrable.toTaut (h : IsRightIntegrable A B m) : Taut.IsRightIntegrable A B m := by
  obtain ⟨S, X, c, hS, hX, hc⟩ := h
  refine ⟨S, X, ⟨fun x hx => hS.1 x hx, hS.2⟩, hX.toTaut, fun a => ?_⟩
  refine ne_top_of_le_ne_top (hc a).2 (lintegral_mono_ae ?_)
  filter_upwards [(hc a).1] with ω hω
  rw [wordLength_eq]
  exact iInf₂_le (c a ω) hω

theorem IsLeftIntegrable.toTaut (h : IsLeftIntegrable A B m) : Taut.IsLeftIntegrable A B m := by
  obtain ⟨S, Y, c, hS, hY, hc⟩ := h
  refine ⟨S, Y, ⟨fun x hx => hS.1 x hx, hS.2⟩, hY.toTaut, fun b => ?_⟩
  refine ne_top_of_le_ne_top (hc b).2 (lintegral_mono_ae ?_)
  filter_upwards [(hc b).1] with ω hω
  rw [wordLength_eq]
  exact iInf₂_le (c b ω) hω

theorem IsIntegrable.toTaut (h : IsIntegrable A B m) : Taut.IsIntegrable A B m :=
  ⟨h.1.toTaut, h.2.toTaut⟩

end Couplings

/-- If all functions `ω ↦ Θ ω y` are measurable, for a family of isometries `Θ ω`, then so are those
of the inverse maps. -/
theorem measurable_symm_apply {H : Type*} [MetricSpace H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H] {Ω : Type*} [MeasurableSpace Ω] {Θ : Ω → (H ≃ᵢ H)}
    (h : ∀ y : H, Measurable fun ω => Θ ω y) (y : H) : Measurable fun ω => (Θ ω).symm y := by
  have : Nonempty H := ⟨y⟩
  have hd : ∀ (ω : Ω) (z : H), dist ((Θ ω).symm y) z = dist y (Θ ω z) := fun ω z => by
    rw [← (Θ ω).dist_eq, (Θ ω).apply_symm_apply]
  refine measurable_of_isOpen fun U hU => ?_
  have h1 : (fun ω => (Θ ω).symm y) ⁻¹' U =
      ⋃ (k : ℕ) (j : ℕ) (_ : Metric.ball (TopologicalSpace.denseSeq H k) (1 / ((j : ℝ) + 1)) ⊆ U),
        {ω | dist y (Θ ω (TopologicalSpace.denseSeq H k)) < 1 / ((j : ℝ) + 1)} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    constructor
    · intro hω
      obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hU _ hω
      obtain ⟨j, hj⟩ := exists_nat_one_div_lt (half_pos hε)
      obtain ⟨k, hk⟩ := (TopologicalSpace.denseRange_denseSeq H).exists_dist_lt ((Θ ω).symm y)
        (Nat.one_div_pos_of_nat (α := ℝ) (n := j))
      refine ⟨k, j, fun w hw => hb ?_, by rwa [← hd]⟩
      rw [Metric.mem_ball] at hw ⊢
      rw [dist_comm] at hk
      have h2 := dist_triangle w (TopologicalSpace.denseSeq H k) ((Θ ω).symm y)
      linarith
    · rintro ⟨k, j, hb, hk⟩
      exact hb (by rwa [Metric.mem_ball, hd])
  rw [h1]
  exact MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ =>
    measurableSet_lt (measurable_const.dist (h _)) measurable_const

section Space

variable {K : Type*} [NormedDivisionRing K] [StarRing K] [InnerProductSpace ℝ K]
  [Taut.IsHypScalar K] {n : ℕ}

theorem hypDist_val (x y : Taut.Hyp K n) : hypDist x.val y.val = dist x y := by
  have h : form (column x.val) (column y.val) = 1 - Taut.hdot x.val y.val :=
    Taut.form_lift x.val y.val
  rw [Taut.Hyp.dist_eq, Taut.hdist, Taut.coshD, Taut.ch, Taut.ch, ← mul_inv, ← div_eq_mul_inv,
    hypDist, h]

omit [StarRing K] [InnerProductSpace ℝ K] [Taut.IsHypScalar K] in
theorem val_mem (x : Taut.Hyp K n) : x.val ∈ hypSpace K n := mem_ball_zero_iff.2 x.norm_lt

omit [StarRing K] [InnerProductSpace ℝ K] [Taut.IsHypScalar K] in
theorem exists_val {x : Vec K n} (hx : x ∈ hypSpace K n) : ∃ z : Taut.Hyp K n, z.val = x :=
  ⟨Taut.Hyp.mk x (mem_ball_zero_iff.1 hx), rfl⟩

theorem IsUniformLattice.toTaut {Γ : Subgroup (Taut.hypGroup K n)}
    (h : IsUniformLattice (K := K) (n := n) Γ) : Taut.IsUniformLattice Γ := by
  refine ⟨h.discrete, h.torsionFree, ?_⟩
  obtain ⟨C, hC, hCs, hcov⟩ := h.cocompact
  refine ⟨Taut.Hyp.val ⁻¹' C, ?_, fun y => hcov y.val (val_mem y)⟩
  have h1 : (Taut.Hyp.val : Taut.Hyp K n → Taut.V K n) '' (Taut.Hyp.val ⁻¹' C) = C := by
    refine Set.image_preimage_eq_of_subset ?_
    rw [Taut.range_hypVal]
    exact hCs
  rw [Taut.Hyp.isOpenEmbedding_val.isInducing.isCompact_iff, h1]
  exact hC

/-- An isometry of the hyperbolic space of the library as a map of columns. Outside the ball it is
the identity. -/
noncomputable def extend (T : Taut.Hyp K n ≃ᵢ Taut.Hyp K n) (x : Vec K n) : Vec K n :=
  if hx : ‖x‖ < 1 then (T (Taut.Hyp.mk x hx)).val else x

theorem extend_val (T : Taut.Hyp K n ≃ᵢ Taut.Hyp K n) (x : Taut.Hyp K n) :
    extend T x.val = (T x).val := dite_eq_left x.norm_lt

theorem isHypIsometry_extend (T : Taut.Hyp K n ≃ᵢ Taut.Hyp K n) : IsHypIsometry (extend T) := by
  refine ⟨⟨fun x hx => ?_, fun x hx y hy h => ?_, fun y hy => ?_⟩, fun x hx y hy => ?_⟩
  · obtain ⟨z, rfl⟩ := exists_val hx
    rw [extend_val]
    exact val_mem _
  · obtain ⟨z, rfl⟩ := exists_val hx
    obtain ⟨w, rfl⟩ := exists_val hy
    rw [extend_val, extend_val] at h
    exact congrArg Taut.Hyp.val (T.injective (Taut.Hyp.val_injective h))
  · obtain ⟨w, rfl⟩ := exists_val hy
    exact ⟨(T.symm w).val, val_mem _, by rw [extend_val, T.apply_symm_apply]⟩
  · obtain ⟨z, rfl⟩ := exists_val hx
    obtain ⟨w, rfl⟩ := exists_val hy
    rw [extend_val, extend_val, hypDist_val, hypDist_val, T.dist_eq]

theorem isGivenByIsometries_of_taut {Γ : Subgroup (Taut.hypGroup K n)} {Ω : Type*}
    [MeasurableSpace Ω] [act' : MulAction (Γ × Γ) Ω] {m : Measure Ω}
    (h : Taut.IsGivenByIsometries Γ Γ (Taut.Hyp K n) m) :
    @IsGivenByIsometries K _ _ n Γ Ω _ act' m := by
  obtain ⟨Θ, hΘ, he⟩ := h
  have key : ∀ g h : Γ, ∀ᵐ ω ∂m, ∀ y ∈ hypSpace K n,
      extend (Θ ((g, h) • ω)).symm (Taut.frac h.1 y) = Taut.frac g.1 (extend (Θ ω).symm y) := by
    intro g h
    filter_upwards [he g h] with ω hω y hy
    obtain ⟨z, rfl⟩ := exists_val hy
    have h1 : (Θ ((g, h) • ω)).symm (h • z) = g • (Θ ω).symm z := by
      rw [IsometryEquiv.symm_apply_eq, hω, (Θ ω).apply_symm_apply]
    exact (extend_val _ (h • z)).trans ((congrArg Taut.Hyp.val h1).trans
      (congrArg (Taut.frac g.1) (extend_val (Θ ω).symm z).symm))
  refine ⟨fun ω => extend (Θ ω).symm, fun ω => isHypIsometry_extend _, fun y hy U hU => ?_, key⟩
  obtain ⟨z, rfl⟩ := exists_val hy
  have h1 : MeasurableSet (Taut.Hyp.val ⁻¹' U : Set (Taut.Hyp K n)) :=
    (hU.preimage Taut.Hyp.continuous_val).measurableSet
  have h2 : {ω | extend (Θ ω).symm z.val ∈ U} =
      (fun ω => (Θ ω).symm z) ⁻¹' (Taut.Hyp.val ⁻¹' U) := by
    ext ω
    rw [Set.mem_ofPred_eq, extend_val]
    rfl
  change MeasurableSet {ω | extend (Θ ω).symm z.val ∈ U}
  rw [h2]
  exact measurable_symm_apply hΘ z h1

/-- The integrable case, for all three kinds of scalars. -/
theorem integrable_of_taut (hn : 2 ≤ n) (hN : 4 ≤ n * Module.finrank ℝ K)
    {Γ : Subgroup (Taut.hypGroup K n)} (hΓ : IsUniformLattice (K := K) (n := n) Γ)
    (hO : Taut.OrientedInChart Γ (Taut.Hyp.val : Taut.Hyp K n → Taut.V K n)) {Ω : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω] {act' : MulAction (Γ × Γ) Ω} {m : Measure Ω}
    (hm : IsCoupling Γ Γ m) (he : IsErgodic Γ Γ m) (hi : IsIntegrable Γ Γ m) :
    @IsGivenByIsometries K _ _ n Γ Ω _ act' m :=
  isGivenByIsometries_of_taut
    (Taut.theoremOne K n hn hN Γ hΓ.toTaut hO Ω m hm.toTaut he.toTaut hi.toTaut)

end Space

theorem MeasureEquivalent.toTaut {A B : Type} [Group A] [Group B] (h : MeasureEquivalent A B) :
    Taut.MeasureEquivalent A B := by
  obtain ⟨Ω, mΩ, sb, act, m, hm⟩ := h
  exact ⟨Ω, mΩ, sb, act, m, hm.toTaut⟩

/-- An isomorphism of groups that is a homeomorphism carries lattices to lattices. -/
theorem IsLattice.map {G G' : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [Group G'] [TopologicalSpace G'] [MeasurableSpace G'] [BorelSpace G']
    {μ : Measure G} {Γ : Subgroup G} (h : IsLattice μ Γ) (e : G ≃* G') (he : Continuous e)
    (he' : Continuous e.symm) : IsLattice (μ.map e) (Γ.map (e : G →* G')) := by
  obtain ⟨F, hF, hFμ, hFc⟩ := h.covolume
  have := h.discrete
  have h1 : ∀ g : Γ.map (e : G →* G'), e.symm g.1 ∈ Γ := by
    rintro ⟨_, γ, hγ, rfl⟩
    change e.symm (e γ) ∈ Γ
    rw [e.symm_apply_apply]
    exact hγ
  have hc : Continuous fun g : Γ.map (e : G →* G') => (⟨e.symm g.1, h1 g⟩ : Γ) :=
    (he'.comp continuous_subtypeVal).subtype_mk _
  refine ⟨DiscreteTopology.of_continuous_injective hc fun a b hab =>
    Subtype.ext (e.symm.injective (congrArg Subtype.val hab)), e.symm ⁻¹' F,
    he'.measurable hF, ?_, fun g => ?_⟩
  · have h2 : e ⁻¹' (e.symm ⁻¹' F) = F := by
      ext g
      change e.symm (e g) ∈ F ↔ g ∈ F
      rw [e.symm_apply_apply]
    rw [Measure.map_apply he.measurable (he'.measurable hF), h2]
    exact hFμ
  · obtain ⟨γ, hγ, hg⟩ := hFc (e.symm g)
    refine ⟨e γ, Subgroup.mem_map_of_mem (e : G →* G') hγ, ?_⟩
    change e.symm (g * e γ) ∈ F
    rw [map_mul, e.symm_apply_apply]
    exact hg

section Isometries

variable {K : Type*} [NormedDivisionRing K] [StarRing K] [InnerProductSpace ℝ K]
  [Taut.IsHypScalar K] {n : ℕ}

theorem toEquiv_mem (S : Taut.Hyp K n ≃ᵢ Taut.Hyp K n) :
    (S.toEquiv : Equiv.Perm (hypSpace K n)) ∈ isomGroup K n := by
  have h : ∀ x y : Taut.Hyp K n, hypDist (S x).val (S y).val = hypDist x.val y.val := fun x y => by
    rw [hypDist_val, hypDist_val, S.dist_eq]
  exact h

theorem isometry_of_mem {T : Equiv.Perm (hypSpace K n)} (hT : T ∈ isomGroup K n) :
    Isometry (α := Taut.Hyp K n) (β := Taut.Hyp K n) T := by
  have h : ∀ x y : hypSpace K n, hypDist (T x).1 (T y).1 = hypDist x.1 y.1 := hT
  exact isometry_iff_dist_eq.2 fun x y =>
    (hypDist_val (T x) (T y)).symm.trans ((h x y).trans (hypDist_val x y))

variable (K n) in
/-- The group of the isometries of the ball is the isometry group of the hyperbolic space of the
library. -/
noncomputable def isomEquiv : isomGroup K n ≃* (Taut.Hyp K n ≃ᵢ Taut.Hyp K n) where
  toFun T := ⟨T.1, isometry_of_mem T.2⟩
  invFun S := ⟨S.toEquiv, toEquiv_mem S⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

theorem continuous_isomEquiv : Continuous (isomEquiv K n) := by
  refine Taut.IsomGroup.continuous_iff.2 fun x => ?_
  rw [Taut.Hyp.isOpenEmbedding_val.isInducing.continuous_iff]
  have h : Continuous fun (T : isomGroup K n) (y : hypSpace K n) => (T.1 y).1 :=
    continuous_induced_dom
  exact continuous_pi_iff.1 h x

theorem continuous_isomEquiv_symm : Continuous (isomEquiv K n).symm :=
  continuous_induced_rng.2 (continuous_pi fun x =>
    Taut.Hyp.continuous_val.comp (Taut.IsomGroup.continuous_eval (X := Taut.Hyp K n) x))

instance : BorelSpace (isomGroup K n) := ⟨rfl⟩

instance : IsTopologicalGroup (isomGroup K n) :=
  Topology.IsInducing.isTopologicalGroup (isomEquiv K n)
    (Homeomorph.mk (isomEquiv K n).toEquiv continuous_isomEquiv continuous_isomEquiv_symm).isInducing

end Isometries

/-- The statement on all groups, from the one of the library. -/
theorem measureEquivalent_of_taut {n : ℕ} (hn : 2 ≤ n)
    (μ : Measure (isomGroup ℍ n)) [μ.IsHaarMeasure] {Γ : Subgroup (isomGroup ℍ n)}
    (hΓ : IsLattice μ Γ) (Λ : Type) [Group Λ] [Countable Λ] (h : MeasureEquivalent Λ Γ) :
    ∃ ρ : Λ →* isomGroup ℍ n, Finite ρ.ker ∧ IsLattice μ ρ.range := by
  have he := continuous_isomEquiv (K := ℍ) (n := n)
  have he' := continuous_isomEquiv_symm (K := ℍ) (n := n)
  have : (μ.map (isomEquiv ℍ n)).IsHaarMeasure := (isomEquiv ℍ n).isHaarMeasure_map μ he he'
  have h1 := hΓ.map (isomEquiv ℍ n) he he'
  obtain ⟨ρ, hρ, hρL⟩ := Taut.Quaternionic.measureEquivalent_lattice hn (μ.map (isomEquiv ℍ n)) Λ _
    ⟨h1.discrete, h1.covolume⟩ (h.toTaut.congr_right ((isomEquiv ℍ n).subgroupMap Γ))
  refine ⟨((isomEquiv ℍ n).symm : _ →* isomGroup ℍ n).comp ρ, ?_, ?_⟩
  · have h2 : (((isomEquiv ℍ n).symm : _ →* isomGroup ℍ n).comp ρ).ker = ρ.ker := by
      ext l
      rw [MonoidHom.mem_ker, MonoidHom.mem_ker]
      exact (isomEquiv ℍ n).symm.map_eq_one_iff
    rw [h2]
    exact hρ
  · have h2 : IsLattice (μ.map (isomEquiv ℍ n)) ρ.range := ⟨hρL.discrete, hρL.covolume⟩
    have h3 := h2.map (isomEquiv ℍ n).symm he' he
    have h4 : (isomEquiv ℍ n).symm ∘ (isomEquiv ℍ n) = id :=
      funext (isomEquiv ℍ n).symm_apply_apply
    rw [Measure.map_map he'.measurable he.measurable, h4, Measure.map_id, MonoidHom.map_range] at h3
    exact h3

theorem rStar_eq (n : ℕ) : rStar n = Lib.Taut.Lr.rStar n := rfl

end HyperbolicLatticeCouplings
