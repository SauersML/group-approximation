/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Defs
public import QuaternionicCayleyMERigidity.Taut.Frame.PlaneFinal
public import QuaternionicCayleyMERigidity.Taut.Frame.Quaternionic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# From the definitions of the statement to those of the proof

The hyperbolic distance of the statement is the distance of `Lib.Taut.Hyp` and `cayleyDist` that of
`Lib.Taut.Plane.cayleyPlane` in its chart, the isometry groups are isomorphic and homeomorphic, so lattices, couplings and tautness carry over.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal Quaternion

namespace QuaternionicCayleyMERigidity

open QuaternionicCayleyMERigidity.Lib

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

end Couplings

section Space

variable {K : Type*} [NormedDivisionRing K] [StarRing K] [InnerProductSpace ℝ K]
  [Taut.IsHypScalar K] [MeasurableSpace K] [BorelSpace K] {n : ℕ}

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
  [Taut.IsHypScalar K] [MeasurableSpace K] [BorelSpace K] {n : ℕ}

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

section Cayley

open Lib.Taut.Cayley.Octo Lib.Taut.Plane

/-- The point of the chart that stands for a point of the ball. -/
noncomputable def ballEquiv : cayleyBall ≃ cayleyModel.Point where
  toFun x := cayleyModel.chart.symm (ofPt x.1)
  invFun p := ⟨pt (cayleyModel.chart p), mem_ball_zero_iff.2 (norm_pt_lt _)⟩
  left_inv x := by
    refine Subtype.ext ?_
    change pt (cayleyModel.chart (cayleyModel.chart.symm (ofPt x.1))) = x.1
    rw [cayleyModel.chart.apply_symm_apply, pt_ofPt (mem_ball_zero_iff.1 x.2)]
  right_inv p := by
    change cayleyModel.chart.symm (ofPt (pt (cayleyModel.chart p))) = p
    rw [ofPt_pt, cayleyModel.chart.symm_apply_apply]

theorem cayleyForm_eq_q (x y : OctPlane) : cayleyForm x y = cayleyModel.q x y :=
  (cayleyModel.q_eq x y).symm

theorem cayleyDist_eq (x y : cayleyBall) :
    cayleyDist x.1 y.1 = dist (ballEquiv x) (ballEquiv y) := by
  have hx : ‖x.1‖ < 1 := mem_ball_zero_iff.1 x.2
  have hy : ‖y.1‖ < 1 := mem_ball_zero_iff.1 y.2
  have h := Model.cosh_sq_dst (M := cayleyModel) (ofPt x.1) (ofPt y.1)
  rw [pt_ofPt hx, pt_ofPt hy, ← cayleyForm_eq_q] at h
  have h1 : 0 < (1 - ‖x.1‖ ^ 2) * (1 - ‖y.1‖ ^ 2) :=
    mul_pos (sub_pos.2 (pow_lt_one₀ (norm_nonneg _) hx two_ne_zero))
      (sub_pos.2 (pow_lt_one₀ (norm_nonneg _) hy two_ne_zero))
  have h2 : dist (ballEquiv x) (ballEquiv y) = cayleyModel.dst (ofPt x.1) (ofPt y.1) := rfl
  rw [h2, cayleyDist, ← h, mul_div_cancel_right₀ _ h1.ne',
    Real.sqrt_sq (Real.cosh_pos _).le, Real.arcosh_cosh (Model.dst_nonneg _ _)]

theorem isometry_of_mem_cayley {T : Equiv.Perm cayleyBall} (hT : T ∈ cayleyIsomGroup) :
    Isometry (ballEquiv.symm.trans (T.trans ballEquiv)) := by
  have h : ∀ x y : cayleyBall, cayleyDist (T x).1 (T y).1 = cayleyDist x.1 y.1 := hT
  refine isometry_iff_dist_eq.2 fun p r => ?_
  have h1 := h (ballEquiv.symm p) (ballEquiv.symm r)
  rw [cayleyDist_eq, cayleyDist_eq, ballEquiv.apply_symm_apply, ballEquiv.apply_symm_apply] at h1
  exact h1

theorem mem_cayleyIsomGroup {T : Equiv.Perm cayleyBall} : T ∈ cayleyIsomGroup ↔
    ∀ x y : cayleyBall, cayleyDist (T x).1 (T y).1 = cayleyDist x.1 y.1 := Iff.rfl

/-- The map of the ball that belongs to an isometry of the chart. -/
noncomputable def ballPerm (S : CayleyIsom) : Equiv.Perm cayleyBall :=
  ballEquiv.trans (S.toEquiv.trans ballEquiv.symm)

theorem ballPerm_apply (S : CayleyIsom) (x : cayleyBall) :
    ballPerm S x = ballEquiv.symm (S (ballEquiv x)) := rfl

theorem ballPerm_mem (S : CayleyIsom) : ballPerm S ∈ cayleyIsomGroup := by
  refine mem_cayleyIsomGroup.2 fun x y => ?_
  rw [cayleyDist_eq, cayleyDist_eq, ballPerm_apply, ballPerm_apply, ballEquiv.apply_symm_apply,
    ballEquiv.apply_symm_apply, S.dist_eq]

/-- The isometry of the chart that belongs to an isometry of the ball. -/
noncomputable def chartIsom (T : cayleyIsomGroup) : CayleyIsom :=
  ⟨ballEquiv.symm.trans (T.1.trans ballEquiv), isometry_of_mem_cayley T.2⟩

theorem chartIsom_apply (T : cayleyIsomGroup) (p : cayleyModel.Point) :
    chartIsom T p = ballEquiv (T.1 (ballEquiv.symm p)) := rfl

/-- The group of the isometries of the ball is the isometry group of the plane of the library. -/
noncomputable def cayleyEquiv : cayleyIsomGroup ≃* CayleyIsom where
  toFun := chartIsom
  invFun S := ⟨ballPerm S, ballPerm_mem S⟩
  left_inv T := by
    refine Subtype.ext (Equiv.ext fun x => ?_)
    rw [ballPerm_apply, chartIsom_apply, ballEquiv.symm_apply_apply, ballEquiv.symm_apply_apply]
  right_inv S := by
    refine IsometryEquiv.ext fun p => ?_
    rw [chartIsom_apply, ballPerm_apply, ballEquiv.apply_symm_apply, ballEquiv.apply_symm_apply]
  map_mul' S T := by
    refine IsometryEquiv.ext fun p => ?_
    change chartIsom (S * T) p = chartIsom S (chartIsom T p)
    rw [chartIsom_apply, chartIsom_apply, chartIsom_apply, ballEquiv.symm_apply_apply]
    rfl

theorem continuous_cayleyEquiv : Continuous cayleyEquiv := by
  refine Lib.Taut.IsomGroup.continuous_iff.2 fun p => ?_
  have h : Continuous fun (T : cayleyIsomGroup) (y : cayleyBall) => (T.1 y).1 :=
    continuous_induced_dom
  have h1 : Continuous fun T : cayleyIsomGroup => (T.1 (ballEquiv.symm p)).1 :=
    continuous_pi_iff.1 h (ballEquiv.symm p)
  have h2 : ContinuousOn (ofPt : OctPlane → OctPlane) (Metric.ball 0 1) := fun y hy =>
    (contDiffAt_ofPt (n := 0) (mem_ball_zero_iff.1 hy)).continuousAt.continuousWithinAt
  exact cayleyModel.chart.symm.continuous.comp
    (h2.comp_continuous h1 fun T => (T.1 (ballEquiv.symm p)).2)

theorem continuous_cayleyEquiv_symm : Continuous cayleyEquiv.symm := by
  refine continuous_induced_rng.2 (continuous_pi fun x => ?_)
  have h : Continuous fun S : CayleyIsom => pt (cayleyModel.chart (S (ballEquiv x))) :=
    (contDiff_pt (n := 0)).continuous.comp
      (cayleyModel.chart.continuous.comp (Lib.Taut.IsomGroup.continuous_eval (ballEquiv x)))
  exact h

instance : BorelSpace cayleyIsomGroup := ⟨rfl⟩

instance : IsTopologicalGroup cayleyIsomGroup :=
  Topology.IsInducing.isTopologicalGroup cayleyEquiv
    (Homeomorph.mk cayleyEquiv.toEquiv continuous_cayleyEquiv
      continuous_cayleyEquiv_symm).isInducing

end Cayley

section Transfer

variable {G G' : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [Group G'] [TopologicalSpace G'] [MeasurableSpace G'] [BorelSpace G']
  [IsTopologicalGroup G'] [LocallyCompactSpace G'] [PolishSpace G']

/-- The statement on lattices passes along an isomorphism that is a homeomorphism. -/
theorem measureEquivalent_transfer (e : G ≃* G') (he : Continuous e) (he' : Continuous e.symm)
    (H : ∀ (ν : Measure G') [ν.IsHaarMeasure] (Λ : Type) [Group Λ] [Countable Λ]
      (Γ : Subgroup G'), Taut.Couplings.IsLattice ν Γ → Taut.MeasureEquivalent Λ Γ →
      ∃ ρ : Λ →* G', Finite ρ.ker ∧ Taut.Couplings.IsLattice ν ρ.range)
    (μ : Measure G) [μ.IsHaarMeasure] (Γ : Subgroup G)
    (hΓ : IsLattice μ Γ) (Λ : Type) [Group Λ] [Countable Λ] (h : MeasureEquivalent Λ Γ) :
    ∃ ρ : Λ →* G, Finite ρ.ker ∧ IsLattice μ ρ.range := by
  haveI : (μ.map e).IsHaarMeasure := e.isHaarMeasure_map μ he he'
  have h1 := hΓ.map e he he'
  obtain ⟨ρ, hρ, hρL⟩ := H (μ.map e) Λ _ ⟨h1.discrete, h1.covolume⟩
    (h.toTaut.congr_right (e.subgroupMap Γ))
  refine ⟨(e.symm : G' →* G).comp ρ, ?_, ?_⟩
  · have h2 : ((e.symm : G' →* G).comp ρ).ker = ρ.ker := by
      ext l
      rw [MonoidHom.mem_ker, MonoidHom.mem_ker]
      exact e.symm.map_eq_one_iff
    rw [h2]
    exact hρ
  · have h2 : IsLattice (μ.map e) ρ.range := ⟨hρL.discrete, hρL.covolume⟩
    have h3 := h2.map e.symm he' he
    have h4 : e.symm ∘ e = id := funext e.symm_apply_apply
    rw [Measure.map_map he'.measurable he.measurable, h4, Measure.map_id, MonoidHom.map_range] at h3
    exact h3

/-- Tautness passes along an isomorphism that is a homeomorphism. -/
theorem isTaut_transfer (e : G ≃* G') (he : Continuous e) (he' : Continuous e.symm)
    (htaut : ∀ (ν : Measure G') [ν.IsHaarMeasure], Taut.Couplings.IsTaut ν)
    (μ : Measure G) [μ.IsHaarMeasure] : IsTaut μ := by
  intro Ω _ _ act m hm
  haveI : (μ.map e).IsHaarMeasure := e.isHaarMeasure_map μ he he'
  letI act' : MulAction (G' × G') Ω :=
    MulAction.compHom Ω (e.symm.toMonoidHom.prodMap e.symm.toMonoidHom)
  have hs : ∀ (g h : G) (ω : Ω), (e g, e h) • ω = (g, h) • ω := fun g h ω => by
    change (e.symm (e g), e.symm (e h)) • ω = (g, h) • ω
    rw [e.symm_apply_apply, e.symm_apply_apply]
  have hmp : MeasurePreserving e.symm (μ.map e) μ := by
    refine ⟨he'.measurable, ?_⟩
    have h4 : e.symm ∘ e = id := funext e.symm_apply_apply
    rw [Measure.map_map he'.measurable he.measurable, h4, Measure.map_id]
  have hsm : ∀ (ν : Type) [MeasurableSpace ν] (ρ : Measure ν) [IsFiniteMeasure ρ],
      MeasurePreserving (Prod.map e.symm (id : ν → ν)) ((μ.map e).prod ρ) (μ.prod ρ) :=
    fun ν _ ρ _ => hmp.prod (MeasurePreserving.id ρ)
  have hc : Taut.Couplings.IsHaarCoupling (μ.map e) m := by
    refine ⟨?_, fun g => hm.invariant (e.symm g.1, e.symm g.2), hm.ne_zero, ?_, ?_⟩
    · exact hm.measurable_smul.comp
        ((Measurable.prodMap he'.measurable he'.measurable).prodMap measurable_id)
    · obtain ⟨Y, _, ν, _, i, i', hi, hi', h1, h2, h3⟩ := hm.left
      refine ⟨Y, inferInstance, ν, inferInstance, i ∘ Prod.map e.symm id,
        Prod.map e id ∘ i', hi.comp (hsm Y ν),
        (Measurable.prodMap he.measurable measurable_id).comp hi', ?_, ?_, fun g => ?_⟩
      · filter_upwards [(hsm Y ν).quasiMeasurePreserving.ae h1] with p hp
        change Prod.map e id (i' (i (Prod.map e.symm id p))) = p
        rw [hp]
        exact Prod.ext (e.apply_symm_apply _) rfl
      · filter_upwards [h2] with ω hω
        change i (Prod.map e.symm id (Prod.map e id (i' ω))) = ω
        have h5 : Prod.map e.symm id (Prod.map e id (i' ω)) = i' ω :=
          Prod.ext (e.symm_apply_apply _) rfl
        rw [h5, hω]
      · filter_upwards [(hsm Y ν).quasiMeasurePreserving.ae (h3 (e.symm g))] with p hp
        change i (e.symm (g * p.1), p.2) = (e.symm g, e.symm 1) • i (e.symm p.1, p.2)
        rw [map_mul, map_one]
        exact hp
    · obtain ⟨X, _, ν, _, j, j', hj, hj', h1, h2, h3⟩ := hm.right
      refine ⟨X, inferInstance, ν, inferInstance, j ∘ Prod.map e.symm id,
        Prod.map e id ∘ j', hj.comp (hsm X ν),
        (Measurable.prodMap he.measurable measurable_id).comp hj', ?_, ?_, fun g => ?_⟩
      · filter_upwards [(hsm X ν).quasiMeasurePreserving.ae h1] with p hp
        change Prod.map e id (j' (j (Prod.map e.symm id p))) = p
        rw [hp]
        exact Prod.ext (e.apply_symm_apply _) rfl
      · filter_upwards [h2] with ω hω
        change j (Prod.map e.symm id (Prod.map e id (j' ω))) = ω
        have h5 : Prod.map e.symm id (Prod.map e id (j' ω)) = j' ω :=
          Prod.ext (e.symm_apply_apply _) rfl
        rw [h5, hω]
      · filter_upwards [(hsm X ν).quasiMeasurePreserving.ae (h3 (e.symm g))] with p hp
        change j (e.symm (g * p.1), p.2) = (e.symm 1, e.symm g) • j (e.symm p.1, p.2)
        rw [map_mul, map_one]
        exact hp
  obtain ⟨⟨Φ, hΦ⟩, huniq⟩ := htaut (μ.map e) Ω m hc
  refine ⟨⟨e.symm ∘ Φ, he'.measurable.comp hΦ.measurable, fun g h => ?_⟩, fun Φ₁ Φ₂ h1 h2 => ?_⟩
  · filter_upwards [hΦ.equivariant (e g) (e h)] with ω hω
    change e.symm (Φ ((g, h) • ω)) = g * e.symm (Φ ω) * h⁻¹
    rw [← hs g h ω, hω]
    simp only [MonoidHom.id_apply, map_mul, map_inv, MulEquiv.symm_apply_apply]
  · have key : ∀ Ψ : Ω → G, IsTautening m Ψ →
        Taut.Couplings.IsTautening (MonoidHom.id _) m (e ∘ Ψ) := by
      intro Ψ hΨ
      refine ⟨he.measurable.comp hΨ.measurable, fun a b => ?_⟩
      filter_upwards [hΨ.equivariant (e.symm a) (e.symm b)] with ω hω
      change e (Ψ ((e.symm a, e.symm b) • ω)) = a * e (Ψ ω) * b⁻¹
      rw [hω, map_mul, map_mul, map_inv, e.apply_symm_apply, e.apply_symm_apply]
    filter_upwards [huniq _ _ (key Φ₁ h1) (key Φ₂ h2)] with ω hω
    exact e.injective hω

end Transfer

end QuaternionicCayleyMERigidity
