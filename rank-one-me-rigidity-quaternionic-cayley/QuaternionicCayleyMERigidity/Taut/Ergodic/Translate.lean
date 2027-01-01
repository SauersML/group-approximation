/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import Mathlib.MeasureTheory.Group.ModularCharacter
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.ContinuousPreimage
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.Metrizable.Urysohn

/-!
# Right translations over a quotient of finite measure, and the argument of Mautner

A countable group `Λ` acts on a locally compact group `G` by left multiplications and on a measure
space `Ω`.  If the diagonal action on `G × Ω` has a fundamental domain `F` of finite measure, then
the right translations of the first factor preserve the measure of the quotient
(`measure_rtr_inter`).

F. Mautner (Ann. of Math. 65 (1957), 416-431) observed: a function on the quotient that is invariant
under the powers of `a` is invariant under every `u` with `a⁻ⁿ u aⁿ → 1`.  Here this is
`ae_rtr_mem_iff`, for sets and with a short proof.  It needs that the measure of
`{x ∈ F | x v ∈ A, x ∉ A or x v ∉ A, x ∈ A}` tends to `0` as `v → 1`, for every measurable set `A`.
-/

set_option autoImplicit false

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Pointwise Topology symmDiff

namespace QuaternionicCayleyMERigidity.Lib.Taut.Ergodic

section Tower

variable {G Λ : Type*} [Group G] [Group Λ] [MulAction Λ G] [IsScalarTower Λ G G]

theorem smul_eq_smul_one_mul (l : Λ) (g : G) : l • g = l • (1 : G) * g := (smul_one_mul l g).symm

variable [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable (G Λ) in
omit [SecondCountableTopology G] in
theorem measurableConstSMul_of_tower : MeasurableConstSMul Λ G where
  measurable_const_smul l := by
    have h : (fun x : G ↦ l • x) = fun x ↦ l • (1 : G) * x := funext (smul_eq_smul_one_mul l)
    change Measurable fun x : G ↦ l • x
    rw [h]
    exact measurable_id'.const_mul _

variable (Λ) in
omit [SecondCountableTopology G] in
theorem smulInvariantMeasure_of_tower (μ : Measure G) [μ.IsMulLeftInvariant] :
    SMulInvariantMeasure Λ G μ where
  measure_preimage_smul l s _ := by
    have h : (fun x : G ↦ l • x) = fun x ↦ l • (1 : G) * x := funext (smul_eq_smul_one_mul l)
    rw [h]
    exact measure_preimage_mul μ _ s

/-- A group with a lattice is unimodular. -/
theorem isMulRightInvariant_of_fundamentalDomain [LocallyCompactSpace G] [T2Space G] [Countable Λ]
    {μ : Measure G} [μ.IsHaarMeasure] {D : Set G} (hD : IsFundamentalDomain Λ D μ)
    (hfin : μ D ≠ ∞) : μ.IsMulRightInvariant where
  map_mul_right_eq_self h := by
    have := smulInvariantMeasure_of_tower Λ μ
    have := measurableConstSMul_of_tower G Λ
    have hc := Measure.map_right_mul_eq_modularCharacterFun_smul μ h
    have hq : QuasiMeasurePreserving (fun x : G ↦ x * h) μ μ :=
      ⟨(measurable_id'.mul_const h).aemeasurable, by
        rw [hc]
        exact fun s hs ↦ by rw [Measure.smul_apply, hs, smul_zero]⟩
    have hD' : IsFundamentalDomain Λ ((fun x : G ↦ x * h) ⁻¹' D) μ :=
      hD.preimage_of_equiv hq (e := id) Function.bijective_id fun l x ↦ smul_mul_assoc l x h
    have h2 : Measure.map (fun x : G ↦ x * h) μ D = μ D := by
      rw [Measure.map_apply₀ hq.aemeasurable (hD.nullMeasurableSet.mono_ac hq.absolutelyContinuous)]
      exact hD'.measure_eq hD
    rw [hc] at h2 ⊢
    have h0 : μ D ≠ 0 := hD.measure_ne_zero (NeZero.ne μ)
    have h3 : (Measure.modularCharacterFun h : ℝ≥0∞) * μ D = 1 * μ D := by
      rw [one_mul]
      exact h2
    have h4 : (Measure.modularCharacterFun h : ℝ≥0∞) = 1 := (ENNReal.mul_left_inj h0 hfin).1 h3
    rw [ENNReal.coe_eq_one.1 h4, one_smul]

end Tower

/-! ## Translations of `G × Ω` in the first factor -/

/-- Right multiplication by `h` in the first factor. -/
def rtr {G Ω : Type*} [Mul G] (h : G) (x : G × Ω) : G × Ω := (x.1 * h, x.2)

section Product

variable {G Λ Ω : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace Ω] {μ : Measure G} {m : Measure Ω}

omit [SecondCountableTopology G] in
theorem measurable_rtr (h : G) : Measurable (rtr h : G × Ω → G × Ω) :=
  (measurable_fst.mul_const h).prodMk measurable_snd

omit [SecondCountableTopology G] in
theorem measurePreserving_rtr [SFinite μ] [SFinite m] [μ.IsMulRightInvariant] (h : G) :
    MeasurePreserving (rtr h : G × Ω → G × Ω) (μ.prod m) (μ.prod m) :=
  (measurePreserving_mul_right μ h).prod (MeasurePreserving.id m)

/-- For a set of finite measure in `G` right translation is continuous at `1`. -/
theorem tendsto_measure_mul_right_symmDiff [LocallyCompactSpace G] [T2Space G] [μ.IsHaarMeasure]
    [μ.IsMulRightInvariant] {T : Set G} (hT : MeasurableSet T) (hfin : μ T ≠ ∞) :
    Tendsto (fun v : G ↦ μ (((fun g : G ↦ g * v) ⁻¹' T) ∆ T)) (𝓝 1) (𝓝 0) := by
  let f : G → C(G, G) := fun v ↦ ⟨fun x ↦ x * v, by fun_prop⟩
  have hf : Continuous f := ContinuousMap.continuous_of_continuous_uncurry f
    (continuous_snd.mul continuous_fst)
  have hf1 : f 1 = ContinuousMap.id G := by
    ext x
    exact mul_one x
  have hlim : Tendsto f (𝓝 1) (𝓝 (ContinuousMap.id G)) := hf1 ▸ hf.tendsto 1
  have hmp : ∀ v : G, MeasurePreserving (f v) μ μ := fun v ↦ measurePreserving_mul_right μ v
  have hid : MeasurePreserving (ContinuousMap.id G) μ μ := MeasurePreserving.id μ
  have h := tendsto_measure_symmDiff_preimage_nhds_zero hlim (Eventually.of_forall hmp) hid
    hT.nullMeasurableSet hfin
  have h1 : (ContinuousMap.id G : G → G) ⁻¹' T = T := rfl
  have h2 : ∀ v : G, (f v : G → G) ⁻¹' T = (fun g : G ↦ g * v) ⁻¹' T := fun _ ↦ rfl
  exact h.congr fun v ↦ by rw [h1, h2]

/-- For a set of finite measure right translation is continuous at `1`. -/
theorem tendsto_measure_rtr_symmDiff [LocallyCompactSpace G] [T2Space G] [μ.IsHaarMeasure]
    [μ.IsMulRightInvariant] [SFinite m] {S : Set (G × Ω)} (hS : MeasurableSet S)
    (hfin : μ.prod m S ≠ ∞) :
    Tendsto (fun v : G ↦ μ.prod m ((rtr v ⁻¹' S) ∆ S)) (𝓝 1) (𝓝 0) := by
  have hmeas : ∀ v : G, MeasurableSet ((rtr v ⁻¹' S) ∆ S) := fun v ↦
    (measurable_rtr v hS).symmDiff hS
  have hsec : ∀ ω : Ω, MeasurableSet ((fun g : G ↦ (g, ω)) ⁻¹' S) := fun ω ↦
    measurable_prodMk_right hS
  have hfin' : ∫⁻ ω, μ ((fun g : G ↦ (g, ω)) ⁻¹' S) ∂m ≠ ∞ := by
    rwa [← Measure.prod_apply_symm hS]
  have key : (fun v : G ↦ μ.prod m ((rtr v ⁻¹' S) ∆ S)) =
      fun v ↦ ∫⁻ ω, μ ((fun g : G ↦ (g, ω)) ⁻¹' ((rtr v ⁻¹' S) ∆ S)) ∂m :=
    funext fun v ↦ Measure.prod_apply_symm (hmeas v)
  have h0 : (0 : ℝ≥0∞) = ∫⁻ _ : Ω, 0 ∂m := by simp
  rw [key, h0]
  refine tendsto_lintegral_filter_of_dominated_convergence
    (fun ω ↦ 2 * μ ((fun g : G ↦ (g, ω)) ⁻¹' S))
    (Eventually.of_forall fun v ↦ measurable_measure_prodMk_right (hmeas v))
    (Eventually.of_forall fun v ↦ Eventually.of_forall fun ω ↦ ?_) ?_ ?_
  · have h1 : μ ((fun g : G ↦ g * v) ⁻¹' ((fun g : G ↦ (g, ω)) ⁻¹' S)) =
        μ ((fun g : G ↦ (g, ω)) ⁻¹' S) :=
      (measurePreserving_mul_right μ v).measure_preimage (hsec ω).nullMeasurableSet
    have h2 : (fun g : G ↦ (g, ω)) ⁻¹' ((rtr v ⁻¹' S) ∆ S) ⊆
        (fun g : G ↦ g * v) ⁻¹' ((fun g : G ↦ (g, ω)) ⁻¹' S) ∪ (fun g : G ↦ (g, ω)) ⁻¹' S := by
      rintro g (hg | hg)
      · exact Or.inl hg.1
      · exact Or.inr hg.1
    calc μ ((fun g : G ↦ (g, ω)) ⁻¹' ((rtr v ⁻¹' S) ∆ S))
        ≤ μ ((fun g : G ↦ g * v) ⁻¹' ((fun g : G ↦ (g, ω)) ⁻¹' S)) +
          μ ((fun g : G ↦ (g, ω)) ⁻¹' S) := (measure_mono h2).trans (measure_union_le _ _)
      _ = 2 * μ ((fun g : G ↦ (g, ω)) ⁻¹' S) := by rw [h1, two_mul]
  · rw [lintegral_const_mul _ (measurable_measure_prodMk_right hS)]
    exact ENNReal.mul_ne_top (by simp) hfin'
  · filter_upwards [ae_lt_top (measurable_measure_prodMk_right hS) hfin'] with ω hω
    have he : ∀ v : G, (fun g : G ↦ (g, ω)) ⁻¹' ((rtr v ⁻¹' S) ∆ S) =
        ((fun g : G ↦ g * v) ⁻¹' ((fun g : G ↦ (g, ω)) ⁻¹' S)) ∆ ((fun g : G ↦ (g, ω)) ⁻¹' S) := by
      intro v
      ext g
      simp only [mem_preimage, mem_symmDiff, rtr]
    exact (tendsto_measure_mul_right_symmDiff (hsec ω) hω.ne).congr fun v ↦ by rw [he v]

variable [Group Λ] [MulAction Λ G] [IsScalarTower Λ G G] [MulAction Λ Ω]

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] [MeasurableSpace Ω] in
theorem rtr_smul (l : Λ) (h : G) (x : G × Ω) : rtr h (l • x) = l • rtr h x :=
  Prod.ext (smul_mul_assoc l x.1 h) rfl

variable (G Λ Ω) in
omit [SecondCountableTopology G] in
theorem measurableConstSMul_prod [MeasurableConstSMul Λ Ω] : MeasurableConstSMul Λ (G × Ω) where
  measurable_const_smul l := by
    have := measurableConstSMul_of_tower G Λ
    exact ((measurable_const_smul l).comp measurable_fst).prodMk
      ((measurable_const_smul l).comp measurable_snd)

variable (Λ μ m) in
omit [SecondCountableTopology G] in
theorem smulInvariantMeasure_prod [MeasurableConstSMul Λ Ω] [μ.IsMulLeftInvariant] [SFinite μ]
    [SFinite m] [SMulInvariantMeasure Λ Ω m] : SMulInvariantMeasure Λ (G × Ω) (μ.prod m) where
  measure_preimage_smul l s hs := by
    have := measurableConstSMul_of_tower G Λ
    have := smulInvariantMeasure_of_tower Λ μ
    exact ((measurePreserving_smul l μ).prod (measurePreserving_smul l m)).measure_preimage
      hs.nullMeasurableSet

variable [Countable Λ] [MeasurableConstSMul Λ Ω] [SMulInvariantMeasure Λ Ω m] [SFinite m]
  [LocallyCompactSpace G] [T2Space G] [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {F : Set (G × Ω)}

omit [T2Space G] in
/-- The measure of an invariant set inside a fundamental domain does not change under right
translation. -/
theorem measure_rtr_inter (hF : IsFundamentalDomain Λ F (μ.prod m)) {A : Set (G × Ω)}
    (hA : MeasurableSet A) (hinv : ∀ (l : Λ) (x : G × Ω), l • x ∈ A ↔ x ∈ A) (h : G) :
    μ.prod m (rtr h ⁻¹' A ∩ F) = μ.prod m (A ∩ F) := by
  have := measurableConstSMul_prod G Λ Ω
  have := smulInvariantMeasure_prod Λ μ m
  have hF' : IsFundamentalDomain Λ (rtr h ⁻¹' F) (μ.prod m) :=
    hF.preimage_of_equiv (measurePreserving_rtr h).quasiMeasurePreserving (e := id)
      Function.bijective_id fun l x ↦ rtr_smul l h x
  calc μ.prod m (rtr h ⁻¹' A ∩ F) = μ.prod m (rtr h ⁻¹' A ∩ rtr h ⁻¹' F) :=
        hF.measure_set_eq hF' (measurable_rtr h hA) fun l ↦ by
          ext x
          simp only [mem_preimage, rtr_smul, hinv]
    _ = μ.prod m (rtr h ⁻¹' (A ∩ F)) := rfl
    _ = μ.prod m (A ∩ F) := (measurePreserving_rtr h).measure_preimage
        (hA.nullMeasurableSet.inter hF.nullMeasurableSet)

/-- **The argument of Mautner.**  Let `A` be invariant under `Λ` and under right translation by
`c 0, c 1, ...`.  If `(c n)⁻¹ * u * c n` tends to `1`, then `A` is invariant under right translation
by `u`, up to a null set. -/
theorem ae_rtr_mem_iff (hF : IsFundamentalDomain Λ F (μ.prod m)) (hfin : μ.prod m F ≠ ∞)
    {A : Set (G × Ω)} (hA : MeasurableSet A)
    (hinv : ∀ (l : Λ) (x : G × Ω), l • x ∈ A ↔ x ∈ A) {c : ℕ → G}
    (hc : ∀ (n : ℕ) (x : G × Ω), rtr (c n) x ∈ A ↔ x ∈ A) {u : G}
    (hu : Tendsto (fun n ↦ (c n)⁻¹ * u * c n) atTop (𝓝 1)) :
    ∀ᵐ x ∂μ.prod m, rtr u x ∈ A ↔ x ∈ A := by
  have := measurableConstSMul_prod G Λ Ω
  have := smulInvariantMeasure_prod Λ μ m
  have hmeas : ∀ v : G, MeasurableSet ((rtr v ⁻¹' A) ∆ A) := fun v ↦
    (measurable_rtr v hA).symmDiff hA
  have hWinv : ∀ (v : G) (l : Λ) (x : G × Ω),
      l • x ∈ (rtr v ⁻¹' A) ∆ A ↔ x ∈ (rtr v ⁻¹' A) ∆ A := fun v l x ↦ by
    simp only [mem_symmDiff, mem_preimage, rtr_smul, hinv]
  -- the measure in question is the same for `u` and its conjugates
  have hconj : ∀ n : ℕ, μ.prod m ((rtr ((c n)⁻¹ * u * c n) ⁻¹' A) ∆ A ∩ F) =
      μ.prod m ((rtr u ⁻¹' A) ∆ A ∩ F) := fun n ↦ by
    rw [← measure_rtr_inter hF (hmeas _) (hWinv _) (c n)]
    congr 2
    ext x
    have h1 : rtr ((c n)⁻¹ * u * c n) (rtr (c n) x) = rtr (c n) (rtr u x) := by
      simp [rtr, mul_assoc]
    simp only [mem_preimage, mem_symmDiff, h1, hc]
  -- and it tends to `0`
  have hlim : Tendsto (fun v : G ↦ μ.prod m ((rtr v ⁻¹' A) ∆ A ∩ F)) (𝓝 1) (𝓝 0) := by
    obtain ⟨F₀, hFF₀, hF₀, hF₀m⟩ := exists_measurable_superset (μ.prod m) F
    have hF₀fin : μ.prod m F₀ ≠ ∞ := hF₀m ▸ hfin
    have h1 := tendsto_measure_rtr_symmDiff (hA.inter hF₀)
      (measure_ne_top_of_subset inter_subset_right hF₀fin)
    have h2 := tendsto_measure_rtr_symmDiff hF₀ hF₀fin
    have h3 := h1.add h2
    rw [add_zero] at h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3
      (fun _ ↦ zero_le) fun v ↦ (measure_mono ?_).trans (measure_union_le _ _)
    rintro x ⟨hx, hxF⟩
    have hx₀ := hFF₀ hxF
    by_cases hv : rtr v x ∈ F₀
    · refine Or.inl ?_
      rcases hx with hx | hx
      · exact Or.inl ⟨⟨hx.1, hv⟩, fun h ↦ hx.2 h.1⟩
      · exact Or.inr ⟨⟨hx.1, hx₀⟩, fun h ↦ hx.2 h.1⟩
    · exact Or.inr (Or.inr ⟨hx₀, hv⟩)
  have hzero : μ.prod m ((rtr u ⁻¹' A) ∆ A ∩ F) = 0 :=
    tendsto_nhds_unique tendsto_const_nhds ((hlim.comp hu).congr hconj)
  have hnull : μ.prod m ((rtr u ⁻¹' A) ∆ A) = 0 :=
    hF.measure_zero_of_invariant _ (fun l ↦ by
      ext x
      rw [mem_smul_set_iff_inv_smul_mem, hWinv]) hzero
  exact eventuallyEqSet_iff.1 (measure_symmDiff_eq_zero_iff.1 hnull)

end Product

/-! ## Fundamental domains in the product -/

/-- If `Γ₁` has the fundamental domain `D` in `G` and `Γ₂` has the fundamental domain `Y` in `Ω`,
then `Γ₁ × Γ₂` has the fundamental domain `D × Y` in `G × Ω`, where `Γ₂` acts trivially on `G`. -/
theorem isFundamentalDomain_prod {G Ω Γ₁ Γ₂ : Type*} [Group Γ₁] [Group Γ₂] [Countable Γ₁]
    [Countable Γ₂] [MeasurableSpace G] [MeasurableSpace Ω] [MulAction Γ₁ G] [MulAction Γ₁ Ω]
    [MulAction Γ₂ Ω] [SMulCommClass Γ₁ Γ₂ Ω] [MulAction (Γ₁ × Γ₂) G] [MulAction (Γ₁ × Γ₂) Ω]
    (h₁ : ∀ (l : Γ₁ × Γ₂) (g : G), l • g = l.1 • g)
    (h₂ : ∀ (l : Γ₁ × Γ₂) (ω : Ω), l • ω = l.1 • l.2 • ω)
    {μ : Measure G} {m : Measure Ω} [SFinite μ] [SFinite m]
    [MeasurableConstSMul Γ₁ Ω] [SMulInvariantMeasure Γ₁ Ω m]
    [MeasurableConstSMul (Γ₁ × Γ₂) (G × Ω)] [SMulInvariantMeasure (Γ₁ × Γ₂) (G × Ω) (μ.prod m)]
    {D : Set G} {Y : Set Ω} (hD : IsFundamentalDomain Γ₁ D μ) (hY : IsFundamentalDomain Γ₂ Y m) :
    IsFundamentalDomain (Γ₁ × Γ₂) (D ×ˢ Y) (μ.prod m) := by
  refine IsFundamentalDomain.mk'' (hD.nullMeasurableSet.prod hY.nullMeasurableSet) ?_ ?_
    fun l ↦ (measurePreserving_smul l (μ.prod m)).quasiMeasurePreserving
  · have h3 : ∀ᵐ ω ∂m, ∀ g : Γ₁, ∃ h : Γ₂, h • g • ω ∈ Y := ae_all_iff.2 fun g ↦
      (measurePreserving_smul g m).quasiMeasurePreserving.ae hY.ae_covers
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hD.ae_covers,
      Measure.quasiMeasurePreserving_snd.ae h3] with x ⟨g, hg⟩ hx
    obtain ⟨h, hh⟩ := hx g
    refine ⟨(g, h), mem_prod.2 ⟨?_, ?_⟩⟩
    · simpa only [Prod.smul_fst, h₁] using hg
    · rw [Prod.smul_snd, h₂, smul_comm]
      exact hh
  · rintro ⟨g, h⟩ hl
    by_cases hg : g = 1
    · subst hg
      have hh : h ≠ 1 := fun e ↦ hl (by rw [e]; rfl)
      have h4 : m (h • Y ∩ (1 : Γ₂) • Y) = 0 := hY.aedisjoint hh
      rw [one_smul] at h4
      refine measure_mono_null ?_ (Measure.quasiMeasurePreserving_snd.preimage_null h4)
      rintro _ ⟨⟨x, hx, rfl⟩, hx'⟩
      refine ⟨⟨x.2, hx.2, ?_⟩, hx'.2⟩
      simp only [Prod.smul_snd, h₂, one_smul]
    · have h4 : μ (g • D ∩ (1 : Γ₁) • D) = 0 := hD.aedisjoint hg
      rw [one_smul] at h4
      refine measure_mono_null ?_ (Measure.quasiMeasurePreserving_fst.preimage_null h4)
      rintro _ ⟨⟨x, hx, rfl⟩, hx'⟩
      refine ⟨⟨x.1, hx.1, ?_⟩, hx'.1⟩
      simp only [Prod.smul_fst, h₁]

end QuaternionicCayleyMERigidity.Lib.Taut.Ergodic
