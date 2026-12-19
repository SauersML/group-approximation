/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HyperbolicLatticeCouplings.Taut.Couplings.Choice
public import HyperbolicLatticeCouplings.Taut.Couplings.Ergodic
public import HyperbolicLatticeCouplings.Taut.Couplings.Rigidity
public import HyperbolicLatticeCouplings.Taut.Couplings.Suspend

/-!
# Couplings that are not ergodic

If every ergodic self-coupling of `Γ` has an equivariant map to `G`, and `G` is strongly ICC relative
to `Γ`, then every self-coupling of `Γ` has one (`nonergodicStatement`). This is Lemma A.5 of
U. Bader, A. Furman and R. Sauer, arXiv:1006.5193.

Let `X` be a fundamental domain for the second factor. The first factor acts on it. Almost every
ergodic component of `X` gives an ergodic self-coupling, hence an equivariant map, and the map is
unique. Therefore it can be chosen measurably in the component (file `Choice`), and the maps of all
components form one map.

Together with the file `Rigidity` this proves `RigidityStatement`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal

namespace HyperbolicLatticeCouplings.Lib.Taut.Couplings

universe u

section Measurable

variable {Γ G Ω : Type*} [Group Γ] [Countable Γ] [Group G] [MulAction (Γ × Γ) Ω] {D : Set Ω}
  [MeasurableSpace Ω] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] [MeasurableEq G]
  {ι : Γ →* G} (hD : ∀ ω : Ω, ∃! b : Γ, ((1 : Γ), b) • ω ∈ D)

omit [MeasurableInv G] [MeasurableEq G] [MeasurableMul₂ G] in
theorem measurable_shift (hm : ∀ g : Γ × Γ, Measurable fun ω : Ω => g • ω) (hDm : MeasurableSet D)
    (a : Γ) : Measurable fun x : D => (ι (toDom hD ((a, (1 : Γ)) • (x : Ω))))⁻¹ :=
  (measurable_comp_toDom hD hm hDm (F := fun q _ => (ι q)⁻¹) fun _ => measurable_const).comp
    ((hm (a, 1)).comp measurable_subtype_coe)

omit [MeasurableInv G] in
/-- For a measurable family of maps and measures the solutions form a measurable set. -/
theorem measurableSet_isTwisted {S : Type*} [MeasurableSpace S]
    (hm : ∀ g : Γ × Γ, Measurable fun ω : Ω => g • ω) (hDm : MeasurableSet D) (η : Kernel S D)
    [IsFiniteKernel η] {F : S × D → G} (hF : Measurable F) :
    MeasurableSet {s : S | IsTwisted ι hD (η s) fun x => F (s, x)} := by
  let Bad : Γ → Set (S × D) := fun a =>
    {z | F (z.1, rep hD ((a, (1 : Γ)) • (z.2 : Ω))) =
      ι a * F z * (ι (toDom hD ((a, (1 : Γ)) • (z.2 : Ω))))⁻¹}ᶜ
  have hBad : ∀ a, MeasurableSet (Bad a) := fun a =>
    (measurableSet_eq_fun
      (hF.comp (measurable_fst.prodMk ((measurable_quotAct hD hm hDm a).comp measurable_snd)))
      ((measurable_const.mul hF).mul ((measurable_shift hD hm hDm a).comp measurable_snd))).compl
  have h : {s : S | IsTwisted ι hD (η s) fun x => F (s, x)} =
      ⋂ a : Γ, (fun s => η s (Prod.mk s ⁻¹' Bad a)) ⁻¹' {0} := by
    ext s
    rw [mem_iInter]
    exact forall_congr' fun a => ae_iff
  rw [h]
  exact MeasurableSet.iInter fun a =>
    (Kernel.measurable_kernel_prodMk_left (hBad a)) (measurableSet_singleton 0)

end Measurable

/-- The solution on the domain `X` of the second factor. -/
theorem exists_isTwisted {Γ G Ω : Type u} [Group Γ] [Countable Γ] [Group G] [MeasurableSpace G]
    [StandardBorelSpace G] [MeasurableMul₂ G] [MeasurableInv G] {ι : Γ →* G}
    (hICC : StronglyICC ι) (hT : ErgodicCouplingsTaut ι) [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MulAction (Γ × Γ) Ω] {m : Measure Ω} {Y X : Set Ω} (h : StrictCoupling Γ Γ m Y X) :
    ∃ f : X → G, Measurable f ∧ IsTwisted ι h.domX (m.comap ((↑) : X → Ω)) f := by
  have hm := h.measurable_smul
  have hD := h.domX
  have hDm := h.measX
  haveI : StandardBorelSpace X := hDm.standardBorel
  haveI : Nonempty X := by
    by_contra hcon
    rw [not_nonempty_iff] at hcon
    exact h.measX_ne_zero (by rw [isEmpty_coe_sort.1 hcon, measure_empty])
  haveI : Nonempty G := ⟨1⟩
  let μ : Measure X := m.comap ((↑) : X → Ω)
  haveI : IsFiniteMeasure μ := ⟨by
    change m.comap ((↑) : X → Ω) univ < ∞
    rw [comap_subtype_coe_apply hDm, image_univ, Subtype.range_coe]
    exact h.finX.lt_top⟩
  letI act : MulAction Γ X := quotAct hD
  have hμ : ∀ γ : Γ, MeasurePreserving (fun x : X => γ • x) μ μ := fun γ =>
    ⟨measurable_quotAct hD hm hDm γ, map_quotAct hD h.mp hDm γ⟩
  obtain ⟨κ, _, hκ⟩ := exists_disintegration μ (orbitMap Γ : X → OrbitSpace Γ X)
  have hp : Measurable (orbitMap Γ : X → OrbitSpace Γ X) := measurable_orbitMap
  have hsc : suspend Γ Γ μ = m := suspend_comap hD hDm h.mp
  -- the good components
  have hfin : ∀ᵐ b ∂μ.map (orbitMap Γ), suspend Γ Γ (κ b) Y < ∞ := by
    have h1 : ∀ b, suspend Γ Γ (κ b) Y =
        ∫⁻ x : X, ∑' c : Γ, Y.indicator (1 : Ω → ℝ≥0∞) (((1 : Γ), c) • (x : Ω)) ∂κ b := fun b =>
      suspend_apply hm h.measY
    have h2 : ∫⁻ b, ∫⁻ x : X, ∑' c : Γ, Y.indicator (1 : Ω → ℝ≥0∞) (((1 : Γ), c) • (x : Ω)) ∂κ b
        ∂μ.map (orbitMap Γ) = m Y := by
      rw [hκ.lintegral_eq hp (measurable_count hm h.measY), ← suspend_apply hm h.measY, hsc]
    have h3 : ∀ᵐ b ∂μ.map (orbitMap Γ), ∫⁻ x : X, ∑' c : Γ,
        Y.indicator (1 : Ω → ℝ≥0∞) (((1 : Γ), c) • (x : Ω)) ∂κ b < ∞ :=
      ae_lt_top (measurable_count hm h.measY).lintegral_kernel (by rw [h2]; exact h.finY)
    filter_upwards [h3] with b hb
    rw [h1]
    exact hb
  have hgood := (ae_invariant hμ hκ).and ((ae_ergodic hκ hμ).and hfin)
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hgood)
  have hg : ∀ b ∉ N, (∀ γ : Γ, (κ b).map (fun x : X => rep hD ((γ, (1 : Γ)) • (x : Ω))) = κ b) ∧
      (∀ S : Set X, MeasurableSet S →
        (∀ γ : Γ, (fun x : X => rep hD ((γ, (1 : Γ)) • (x : Ω))) ⁻¹' S = S) →
          κ b S = 0 ∨ κ b Sᶜ = 0) ∧ suspend Γ Γ (κ b) Y < ∞ := by
    intro b hb
    by_contra hcon
    exact hb (hN hcon)
  have hcoup : ∀ b ∉ N, IsCoupling Γ Γ (suspend Γ Γ (κ b)) := fun b hb =>
    isCoupling_suspend hD hm hDm (hg b hb).1 h.measY h.domY (hg b hb).2.2.ne
  let T₀ : Set X := orbitMap Γ ⁻¹' Nᶜ
  let θ : Kernel X X := κ.comap (orbitMap Γ) hp
  haveI : IsFiniteKernel θ := inferInstanceAs (IsFiniteKernel (κ.comap (orbitMap Γ) hp))
  -- the choice
  obtain ⟨L, c, hL, hc, hLP, hcc⟩ := exists_measurable_choice (G := G) θ (T₀ := T₀) (hp hNm.compl)
    (fun t f => IsTwisted ι hD (κ (orbitMap Γ t)) f)
    (fun L hL => measurableSet_isTwisted (S := X × Code) hD hm hDm (Kernel.prodMkRight Code θ)
      (F := fun z => L (z.1.2, z.2)) (hL.comp ((measurable_snd.comp measurable_fst).prodMk
        measurable_snd)))
    (fun t ht f f' hf hf' h1 h2 =>
      IsTwisted.ae_eq hD hICC hm hDm (hcoup (orbitMap Γ t) ht) hf hf' h1 h2)
    (fun t ht => by
      obtain ⟨Φ, hΦ⟩ := hT Ω (suspend Γ Γ (κ (orbitMap Γ t))) (hcoup (orbitMap Γ t) ht)
        (isErgodic_suspend hD hm (hg (orbitMap Γ t) ht).2.1)
      have h1 := isTwisted_of_isTautening hD hm hΦ
      exact ⟨fun x => Φ x, hΦ.measurable.comp measurable_subtype_coe, h1,
        fun f' _ he => h1.congr hD hm hDm (hg (orbitMap Γ t) ht).1 he⟩)
  have hT₀ : ∀ᵐ x ∂μ, x ∈ T₀ := by
    have h1 : ∀ᵐ b ∂μ.map (orbitMap Γ), b ∉ N := by
      rw [ae_iff]
      refine measure_mono_null (fun b hb => ?_) hN0
      exact not_not.1 hb
    exact ae_of_ae_map hp.aemeasurable h1
  have hTs : ∀ (γ : Γ) (x : X), x ∈ T₀ → γ • x ∈ T₀ := fun γ x hx => by
    change orbitMap Γ (γ • x) ∈ Nᶜ
    rw [orbitMap_smul]
    exact hx
  have hci : ∀ γ : Γ, ∀ᵐ x ∂μ, c (γ • x) = c x := fun γ => hT₀.mono fun x hx =>
    hcc _ (hTs γ x hx) _ hx (congrArg (fun b => κ b) (orbitMap_smul γ x)) fun f =>
      iff_of_eq (congrArg (fun b => IsTwisted ι hD (κ b) f) (orbitMap_smul γ x))
  -- the code as a function of the component
  obtain ⟨g, hgm, hgc⟩ := exists_factor (fun γ => (hμ γ).measurable) hc hci 0
  have hsol : ∀ᵐ b ∂μ.map (orbitMap Γ), IsTwisted ι hD (κ b) fun x => L (g b, x) := by
    refine (ae_map_iff hp.aemeasurable (measurableSet_isTwisted hD hm hDm κ
      (F := fun z => L (g z.1, z.2))
      (hL.comp ((hgm.comp measurable_fst).prodMk measurable_snd)))).2 ?_
    filter_upwards [hT₀, hgc] with x h1 h2
    have h3 : IsTwisted ι hD (κ (orbitMap Γ x)) fun y => L (c x, y) := hLP x h1
    rw [← h2] at h3
    exact h3
  have hf : Measurable fun x : X => L (c x, x) := hL.comp (hc.prodMk measurable_id)
  refine ⟨fun x => L (c x, x), hf, fun a => ?_⟩
  have hBad : MeasurableSet {x : X | L (c (a • x), a • x) =
      ι a * L (c x, x) * (ι (toDom hD ((a, (1 : Γ)) • (x : Ω))))⁻¹} :=
    measurableSet_eq_fun (hf.comp (hμ a).measurable)
      ((measurable_const.mul hf).mul (measurable_shift hD hm hDm a))
  refine ae_iff.2 (hκ.measure_eq_zero hp hBad.compl ?_)
  filter_upwards [hsol, hκ.ae_fibre hp hgm, hκ.ae hp hgc, hκ.ae hp (hci a)] with b e1 e2 e3 e4
  have h1 : ∀ᵐ (x : X) ∂κ b, L (c (a • x), a • x) =
      ι a * L (c x, x) * (ι (toDom hD ((a, (1 : Γ)) • (x : Ω))))⁻¹ := by
    filter_upwards [e1 a, e2, e3, e4] with x u1 u2 u3 u4
    rw [u4, ← u3, u2]
    exact u1
  exact ae_iff.1 h1

/-- **Couplings that are not ergodic.** -/
theorem couplingsTaut_of_ergodic {Γ G : Type u} [Group Γ] [Countable Γ] [Group G]
    [MeasurableSpace G] [StandardBorelSpace G] [MeasurableMul₂ G] [MeasurableInv G] {ι : Γ →* G}
    (hICC : StronglyICC ι) (hT : ErgodicCouplingsTaut ι) : CouplingsTaut ι := by
  intro Ω _ _ _ m hc
  obtain ⟨S, hS, hSc, Y, X, h⟩ := exists_strict hc
  haveI : StandardBorelSpace S := MeasurableSet.standardBorel hS
  obtain ⟨f, hf, hft⟩ := exists_isTwisted hICC hT h
  have h1 := isTautening_extend h.domX h.measurable_smul h.measX hf hft
  rw [suspend_comap h.domX h.measX h.mp] at h1
  obtain ⟨Φ, hΦ, hΦe⟩ := (MeasurableEmbedding.subtype_coe hS).exists_measurable_extend
    h1.measurable fun _ => ⟨1⟩
  refine ⟨Φ, hΦ, fun g k => ?_⟩
  have h2 := (comap_subtype_coe_apply hS m _).symm.trans (ae_iff.1 (h1.equivariant g k))
  rw [ae_iff]
  refine measure_mono_null (fun ω hω => ?_) (measure_union_null h2 hSc)
  by_cases hωS : ω ∈ S
  · refine Or.inl ⟨⟨ω, hωS⟩, fun h3 => hω ?_, rfl⟩
    have h4 : Φ ((g, k) • ω) = extend ι h.domX f ((g, k) • (⟨ω, hωS⟩ : S)) :=
      congrFun hΦe ((g, k) • (⟨ω, hωS⟩ : S))
    have h5 : Φ ω = extend ι h.domX f (⟨ω, hωS⟩ : S) := congrFun hΦe ⟨ω, hωS⟩
    rw [h4, h5]
    exact h3
  · exact Or.inr hωS

theorem nonergodicStatement : NonergodicStatement := by
  intro Γ G _ _ _ _ _ _ _ ι hICC hT
  exact couplingsTaut_of_ergodic hICC hT

/-- **Rigidity.** Every countable group that is measure equivalent to a lattice in `G` is, up to a
finite normal subgroup, a lattice in `G`. -/
theorem rigidityStatement : RigidityStatement := by
  intro Γ G Λ _ _ _ _ _ _ _ _ _ μ _ _ ι hι hΓ hICC hT _ _ Γ' hΓ' hME
  exact rigidity_of_couplingsTaut hι hΓ hICC (couplingsTaut_of_ergodic hICC hT) hΓ' hME

end HyperbolicLatticeCouplings.Lib.Taut.Couplings
