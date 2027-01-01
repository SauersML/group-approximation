/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Couplings.Strict
public import QuaternionicCayleyMERigidity.Taut.Couplings.Unique

/-!
# Couplings from actions of one group

`A × B` acts on `Ω`, and `D` meets every orbit of `B` in exactly one point, so that `A` acts on `D`
by `quotAct hD`. A measure `ν` on `D` that is invariant under `A` gives a measure `suspend A B ν` on
`Ω` that is invariant under `A × B`: the sum of the translates of `ν` by the elements of `B`. If `ν` is
a probability measure, this is a coupling as soon as `A` has a fundamental domain of finite measure
(`isCoupling_suspend`), and it is ergodic if `ν` is (`isErgodic_suspend`).

For `A = B = Γ`, an equivariant map from the coupling to `G` is the same as a map `f : D → G` with
`f (γ x) = ι γ * f x * (ι s)⁻¹`, where `(γ, s)` is the element that moves `x` to the point `γ x` of `D`
(`IsTwisted`).
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace QuaternionicCayleyMERigidity.Lib.Taut.Couplings

section Suspend

variable {A B Ω : Type*} [Group A] [Group B] [MulAction (A × B) Ω] {D : Set Ω}

/-- The number of points of the orbit of `ω` under `B` that lie in `E`. -/
theorem tsum_indicator_smul (hD : ∀ ω : Ω, ∃! b : B, ((1 : A), b) • ω ∈ D) (g : A × B) (E : Set Ω)
    (ω : Ω) : ∑' b : B, E.indicator (1 : Ω → ℝ≥0∞) (g • ((1 : A), b) • ω) =
      ∑' b : B, E.indicator (1 : Ω → ℝ≥0∞) (((1 : A), b) • (rep hD ((g.1, (1 : B)) • ω) : Ω)) := by
  obtain ⟨a, c⟩ := g
  have h : ∀ b : B, (a, c) • ((1 : A), b) • ω = ((1 : A), c * b *
      (toDom hD ((a, (1 : B)) • ω))⁻¹) • (rep hD ((a, (1 : B)) • ω) : Ω) := fun b => by
    simp only [coe_rep, smul_smul, Prod.mk_mul_mk, mul_one, one_mul, inv_mul_cancel_right]
  refine Eq.trans (tsum_congr fun b => ?_)
    (((Equiv.mulLeft c).trans (Equiv.mulRight (toDom hD ((a, (1 : B)) • ω))⁻¹)).tsum_eq
      fun b : B => E.indicator (1 : Ω → ℝ≥0∞) (((1 : A), b) • (rep hD ((a, (1 : B)) • ω) : Ω)))
  exact congrArg (E.indicator (1 : Ω → ℝ≥0∞)) (h b)

variable [MeasurableSpace Ω]

/-- The sum of the translates of `ν` by the elements of `B`. -/
noncomputable def suspend (A B : Type*) {Ω : Type*} [Group A] [Group B] [MulAction (A × B) Ω]
    [MeasurableSpace Ω] {D : Set Ω} (ν : Measure D) : Measure Ω :=
  Measure.sum fun b : B => ν.map fun x : D => ((1 : A), b) • (x : Ω)

variable [Countable B] {ν : Measure D}

theorem ae_of_ae_suspend (hm : ∀ g : A × B, Measurable fun ω : Ω => g • ω) {P : Ω → Prop}
    (h : ∀ᵐ ω ∂suspend A B ν, P ω) : ∀ᵐ (x : D) ∂ν, P (x : Ω) := by
  have h1 := ae_of_ae_map ((hm (1, 1)).comp measurable_subtype_coe).aemeasurable
    (Measure.ae_sum_iff.1 h 1)
  filter_upwards [h1] with x hx
  have h2 : P (((1 : A), (1 : B)) • (x : Ω)) := hx
  rwa [Prod.mk_one_one, one_smul] at h2

theorem ae_suspend (hm : ∀ g : A × B, Measurable fun ω : Ω => g • ω) {P : Ω → Prop}
    (hP : MeasurableSet {ω | P ω}) (h : ∀ᵐ (x : D) ∂ν, ∀ b : B, P (((1 : A), b) • (x : Ω))) :
    ∀ᵐ ω ∂suspend A B ν, P ω :=
  Measure.ae_sum_iff.2 fun b =>
    (ae_map_iff ((hm (1, b)).comp measurable_subtype_coe).aemeasurable hP).2 (h.mono fun _ hx => hx b)

theorem measurable_count (hm : ∀ g : A × B, Measurable fun ω : Ω => g • ω) {E : Set Ω}
    (hE : MeasurableSet E) : Measurable fun x : D =>
      ∑' b : B, E.indicator (1 : Ω → ℝ≥0∞) (((1 : A), b) • (x : Ω)) :=
  Measurable.tsum fun b =>
    (measurable_one.indicator hE).comp ((hm (1, b)).comp measurable_subtype_coe)

theorem suspend_apply (hm : ∀ g : A × B, Measurable fun ω : Ω => g • ω) {E : Set Ω}
    (hE : MeasurableSet E) : suspend A B ν E =
      ∫⁻ x : D, ∑' b : B, E.indicator (1 : Ω → ℝ≥0∞) (((1 : A), b) • (x : Ω)) ∂ν := by
  have hmb : ∀ b : B, Measurable fun x : D => ((1 : A), b) • (x : Ω) := fun b =>
    (hm (1, b)).comp measurable_subtype_coe
  have h1 : ∫⁻ x : D, ∑' b : B, E.indicator (1 : Ω → ℝ≥0∞) (((1 : A), b) • (x : Ω)) ∂ν =
      ∑' b : B, ∫⁻ x : D, E.indicator (1 : Ω → ℝ≥0∞) (((1 : A), b) • (x : Ω)) ∂ν :=
    lintegral_tsum fun b => ((measurable_one.indicator hE).comp (hmb b)).aemeasurable
  rw [h1, suspend, Measure.sum_apply _ hE]
  refine tsum_congr fun b => ?_
  rw [Measure.map_apply (hmb b) hE, ← lintegral_indicator_one (hmb b hE)]
  exact lintegral_congr fun x => rfl

theorem suspend_domain (hD : ∀ ω : Ω, ∃! b : B, ((1 : A), b) • ω ∈ D)
    (hm : ∀ g : A × B, Measurable fun ω : Ω => g • ω) (hDm : MeasurableSet D) :
    suspend A B ν D = ν univ := by
  letI : MulAction B Ω := MulAction.compHom Ω (MonoidHom.inr A B)
  rw [suspend_apply hm hDm, ← lintegral_one]
  exact lintegral_congr fun x => tsum_indicator_eq_one (K := B) (hD x)

theorem map_suspend (hD : ∀ ω : Ω, ∃! b : B, ((1 : A), b) • ω ∈ D)
    (hm : ∀ g : A × B, Measurable fun ω : Ω => g • ω) (hDm : MeasurableSet D)
    (hν : ∀ a : A, ν.map (fun x : D => rep hD ((a, (1 : B)) • (x : Ω))) = ν) (g : A × B) :
    (suspend A B ν).map (fun ω => g • ω) = suspend A B ν := by
  refine Measure.ext fun E hE => ?_
  rw [Measure.map_apply (hm g) hE, suspend_apply hm (hm g hE), suspend_apply hm hE]
  calc ∫⁻ x : D, ∑' b : B, ((fun ω => g • ω) ⁻¹' E).indicator (1 : Ω → ℝ≥0∞)
          (((1 : A), b) • (x : Ω)) ∂ν
      = ∫⁻ x : D, ∑' b : B, E.indicator (1 : Ω → ℝ≥0∞)
          (((1 : A), b) • (rep hD ((g.1, (1 : B)) • (x : Ω)) : Ω)) ∂ν :=
        lintegral_congr fun x => tsum_indicator_smul hD g E x
    _ = ∫⁻ x : D, ∑' b : B, E.indicator (1 : Ω → ℝ≥0∞) (((1 : A), b) • (x : Ω))
          ∂ν.map (fun x : D => rep hD ((g.1, (1 : B)) • (x : Ω))) :=
        (lintegral_map (measurable_count hm hE) (measurable_quotAct hD hm hDm g.1)).symm
    _ = _ := by rw [hν]

/-- If `ν` is invariant under `A`, the sum of its translates is a coupling. -/
theorem isCoupling_suspend (hD : ∀ ω : Ω, ∃! b : B, ((1 : A), b) • ω ∈ D)
    (hm : ∀ g : A × B, Measurable fun ω : Ω => g • ω) (hDm : MeasurableSet D)
    [IsProbabilityMeasure ν]
    (hν : ∀ a : A, ν.map (fun x : D => rep hD ((a, (1 : B)) • (x : Ω))) = ν) {Y : Set Ω}
    (hY : MeasurableSet Y) (hYd : ∀ ω : Ω, ∃! a : A, (a, (1 : B)) • ω ∈ Y)
    (hYfin : suspend A B ν Y ≠ ∞) : IsCoupling A B (suspend A B ν) where
  measurable_smul := hm
  invariant := map_suspend hD hm hDm hν
  ne_zero := by
    intro h0
    have h1 : suspend A B ν D = 1 := by rw [suspend_domain hD hm hDm, measure_univ]
    rw [h0] at h1
    simp at h1
  left := ⟨Y, ⟨hY, hYfin, Filter.Eventually.of_forall hYd⟩⟩
  right := ⟨D, ⟨hDm, by
    rw [suspend_domain hD hm hDm, measure_univ]
    exact ENNReal.one_ne_top, Filter.Eventually.of_forall hD⟩⟩

/-- If `ν` is ergodic, so is the coupling. -/
theorem isErgodic_suspend (hD : ∀ ω : Ω, ∃! b : B, ((1 : A), b) • ω ∈ D)
    (hm : ∀ g : A × B, Measurable fun ω : Ω => g • ω)
    (hν : ∀ S : Set D, MeasurableSet S →
      (∀ a : A, (fun x : D => rep hD ((a, (1 : B)) • (x : Ω))) ⁻¹' S = S) → ν S = 0 ∨ ν Sᶜ = 0) :
    IsErgodic A B (suspend A B ν) := by
  intro E hE hEi
  have hmem : ∀ (g : A × B) (ω : Ω), g • ω ∈ E ↔ ω ∈ E := fun g ω => by
    have h1 : ω ∈ (fun ω => g • ω) ⁻¹' E ↔ ω ∈ E := by rw [hEi]
    exact h1
  have key : ∀ E' : Set Ω, MeasurableSet E' → (∀ (g : A × B) (ω : Ω), g • ω ∈ E' ↔ ω ∈ E') →
      ν (((↑) : D → Ω) ⁻¹' E') = 0 → suspend A B ν E' = 0 := by
    intro E' hE' hi h0
    have h1 : ∀ᵐ (x : D) ∂ν, (x : Ω) ∉ E' := by
      rw [ae_iff]
      refine measure_mono_null (fun x hx => ?_) h0
      exact not_not.1 hx
    have h2 : ∀ᵐ ω ∂suspend A B ν, ω ∉ E' := by
      refine ae_suspend hm hE'.compl ?_
      filter_upwards [h1] with x hx b
      rwa [hi]
    rw [ae_iff] at h2
    refine measure_mono_null (fun ω hω => ?_) h2
    exact not_not.2 hω
  have hinv : ∀ a : A, (fun x : D => rep hD ((a, (1 : B)) • (x : Ω))) ⁻¹' (((↑) : D → Ω) ⁻¹' E) =
      ((↑) : D → Ω) ⁻¹' E := by
    intro a
    ext x
    change ((rep hD ((a, (1 : B)) • (x : Ω)) : D) : Ω) ∈ E ↔ (x : Ω) ∈ E
    rw [coe_rep, hmem, hmem]
  rcases hν _ (measurable_subtype_coe hE) hinv with h | h
  · exact Or.inl (key E hE hmem h)
  · exact Or.inr (key Eᶜ hE.compl (fun g ω => not_congr (hmem g ω)) h)

/-- The measure of a coupling is the sum of the translates of its restriction to `D`. -/
theorem suspend_comap (hD : ∀ ω : Ω, ∃! b : B, ((1 : A), b) • ω ∈ D) (hDm : MeasurableSet D)
    {m : Measure Ω} (hM : ∀ g : A × B, MeasurePreserving (fun ω : Ω => g • ω) m m) :
    suspend A B (m.comap ((↑) : D → Ω)) = m := by
  refine Measure.ext fun E hE => ?_
  letI : MulAction B Ω := MulAction.compHom Ω (MonoidHom.inr A B)
  rw [measure_eq_tsum_domain (K := B) (fun b => hM (1, b)) hE hDm (Filter.Eventually.of_forall hD),
    suspend, Measure.sum_apply _ hE]
  refine tsum_congr fun b => ?_
  have hmb : Measurable fun x : D => ((1 : A), b) • (x : Ω) :=
    (hM (1, b)).measurable.comp measurable_subtype_coe
  rw [Measure.map_apply hmb hE, comap_subtype_coe_apply hDm]
  congr 1
  ext ω
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨hx, x.2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨ω, h2⟩, h1, rfl⟩

end Suspend

/-! ## Equivariant maps on the domain -/

section Twisted

variable {Γ G Ω : Type*} [Group Γ] [Group G] [MulAction (Γ × Γ) Ω] {D : Set Ω}
  [MeasurableSpace Ω]

/-- The equation of an equivariant map, written for its restriction to the domain `D`. -/
def IsTwisted (ι : Γ →* G) (hD : ∀ ω : Ω, ∃! b : Γ, ((1 : Γ), b) • ω ∈ D) (ν : Measure D)
    (f : D → G) : Prop :=
  ∀ a : Γ, ∀ᵐ (x : D) ∂ν, f (rep hD ((a, (1 : Γ)) • (x : Ω))) =
    ι a * f x * (ι (toDom hD ((a, (1 : Γ)) • (x : Ω))))⁻¹

variable {ι : Γ →* G} (hD : ∀ ω : Ω, ∃! b : Γ, ((1 : Γ), b) • ω ∈ D) {ν : Measure D}

/-- The extension of a map from `D` to `Ω`. -/
noncomputable def extend (ι : Γ →* G) (hD : ∀ ω : Ω, ∃! b : Γ, ((1 : Γ), b) • ω ∈ D) (f : D → G)
    (ω : Ω) : G :=
  f (rep hD ω) * ι (toDom hD ω)

omit [MeasurableSpace Ω] in
theorem extend_coe (f : D → G) (x : D) : extend ι hD f x = f x := by
  rw [extend, rep_coe, toDom_coe, map_one, mul_one]

variable [Countable Γ]

/-- If `ν` is invariant, a map that agrees with a solution almost everywhere is a solution. -/
theorem IsTwisted.congr (hm : ∀ g : Γ × Γ, Measurable fun ω : Ω => g • ω) (hDm : MeasurableSet D)
    (hν : ∀ a : Γ, ν.map (fun x : D => rep hD ((a, (1 : Γ)) • (x : Ω))) = ν) {f f' : D → G}
    (h : IsTwisted ι hD ν f) (he : f =ᵐ[ν] f') : IsTwisted ι hD ν f' := by
  intro a
  have hmp : MeasurePreserving (fun x : D => rep hD ((a, (1 : Γ)) • (x : Ω))) ν ν :=
    ⟨measurable_quotAct hD hm hDm a, hν a⟩
  filter_upwards [h a, he, hmp.quasiMeasurePreserving.ae he] with x h1 h2 h3
  have h3' : f (rep hD ((a, (1 : Γ)) • (x : Ω))) = f' (rep hD ((a, (1 : Γ)) • (x : Ω))) := h3
  rw [← h3', h1, h2]

variable [MeasurableSpace G]

theorem isTwisted_of_isTautening (hm : ∀ g : Γ × Γ, Measurable fun ω : Ω => g • ω) {Φ : Ω → G}
    (hΦ : IsTautening ι (suspend Γ Γ ν) Φ) : IsTwisted ι hD ν fun x => Φ x := by
  intro a
  filter_upwards [ae_of_ae_suspend hm (ae_all_iff.2 fun h => hΦ.equivariant a h)] with x hx
  have e : (rep hD ((a, (1 : Γ)) • (x : Ω)) : Ω) =
      (a, toDom hD ((a, (1 : Γ)) • (x : Ω))) • (x : Ω) := by
    rw [coe_rep, smul_smul, Prod.mk_mul_mk, one_mul, mul_one]
  have h1 := hx (toDom hD ((a, (1 : Γ)) • (x : Ω)))
  rw [← e] at h1
  exact h1

variable [MeasurableMul₂ G]

theorem measurable_extend (hm : ∀ g : Γ × Γ, Measurable fun ω : Ω => g • ω) (hDm : MeasurableSet D)
    {f : D → G} (hf : Measurable f) : Measurable (extend ι hD f) :=
  measurable_comp_toDom hD hm hDm (F := fun q ω => f (rep hD ω) * ι q) fun _ =>
    (hf.comp (measurable_rep hD hm hDm)).mul measurable_const

variable [MeasurableEq G]

theorem isTautening_extend (hm : ∀ g : Γ × Γ, Measurable fun ω : Ω => g • ω)
    (hDm : MeasurableSet D) {f : D → G} (hf : Measurable f) (h : IsTwisted ι hD ν f) :
    IsTautening ι (suspend Γ Γ ν) (extend ι hD f) := by
  have hext := measurable_extend (ι := ι) hD hm hDm hf
  refine ⟨hext, fun g k => ae_suspend hm (measurableSet_eq_fun (hext.comp (hm (g, k)))
    ((measurable_const.mul hext).mul measurable_const)) ?_⟩
  filter_upwards [h g] with x hx b
  have e1 : (g, k) • ((1 : Γ), b) • (x : Ω) = ((1 : Γ), k * b) • (g, (1 : Γ)) • (x : Ω) := by
    rw [smul_smul, smul_smul, Prod.mk_mul_mk, Prod.mk_mul_mk, one_mul, mul_one, mul_one]
  have e2 : extend ι hD f (((1 : Γ), b) • (x : Ω)) = f x * (ι b)⁻¹ := by
    rw [extend, rep_smul_right, toDom_smul_right, rep_coe, toDom_coe, one_mul, map_inv]
  rw [e1, e2, extend, rep_smul_right, toDom_smul_right, hx, map_mul, map_inv, map_mul]
  group

variable [MeasurableInv G]

/-- Two solutions on `D` agree almost everywhere. -/
theorem IsTwisted.ae_eq (hICC : StronglyICC ι) (hm : ∀ g : Γ × Γ, Measurable fun ω : Ω => g • ω)
    (hDm : MeasurableSet D) (hc : IsCoupling Γ Γ (suspend Γ Γ ν)) {f f' : D → G}
    (hf : Measurable f) (hf' : Measurable f') (h : IsTwisted ι hD ν f)
    (h' : IsTwisted ι hD ν f') : f =ᵐ[ν] f' := by
  have h1 := (isTautening_extend hD hm hDm hf h).ae_eq hICC hc (isTautening_extend hD hm hDm hf' h')
  filter_upwards [ae_of_ae_suspend hm h1] with x hx
  rwa [extend_coe, extend_coe] at hx

end Twisted

end QuaternionicCayleyMERigidity.Lib.Taut.Couplings
