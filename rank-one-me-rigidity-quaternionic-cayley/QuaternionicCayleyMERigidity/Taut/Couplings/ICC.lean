/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Couplings.Discrete
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.Algebra.MulAction

/-!
# The strong ICC property

`stronglyICC_id_of_dynamics`: let `G` act continuously, transitively and faithfully on a metric space
`B`, and let `a` be an element that fixes a point `q` and moves all other points to `p` in the limit.
Then the only probability measure on `G` that is invariant under conjugation is the point mass at
`1`. The reason: if `x q ≠ q`, then `aⁿ x a⁻ⁿ q = aⁿ (x q)` tends to `p`. But conjugation by `aⁿ`
does not change the distribution of `x q` on this set, so `x q = p` for almost all such `x`; and `p`
can be replaced by another point.

`stronglyICC_of_isLattice`: then `G` is also strongly ICC relative to every lattice (U. Bader,
A. Furman and R. Sauer, arXiv:1006.5193, Lemma A.6, by averaging over the lattice). For groups of
homeomorphisms the strong ICC property is their Lemma 2.4, which has another proof.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Topology Filter
open scoped ENNReal

namespace QuaternionicCayleyMERigidity.Lib.Taut.Couplings

section Dynamics

variable {G B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [MetricSpace B] [MulAction G B] [ContinuousSMul G B]
  {κ : Measure G}

/-- For almost every `x` the image of the repelling point `q` is `q` or the attracting point `p`. -/
theorem ae_smul_eq_or [IsProbabilityMeasure κ] {a : G} {p q : B} (hq : a • q = q)
    (ha : ∀ b : B, b ≠ q → Tendsto (fun n : ℕ => a ^ n • b) atTop (𝓝 p))
    (hκ : ∀ g : G, κ.map (fun x => g * x * g⁻¹) = κ) : ∀ᵐ x ∂κ, x • q = q ∨ x • q = p := by
  have hpow : ∀ n : ℕ, a ^ n • q = q := fun n => by
    induction n with
    | zero => rw [pow_zero, one_smul]
    | succ n ih => rw [pow_succ, mul_smul, hq, ih]
  have hpow' : ∀ n : ℕ, (a ^ n)⁻¹ • q = q := fun n => by
    rw [inv_smul_eq_iff, hpow]
  have hcs : Continuous fun x : G => x • q := continuous_id.smul continuous_const
  have hconj : ∀ (n : ℕ) (x : G), (a ^ n * x * (a ^ n)⁻¹) • q = a ^ n • x • q := fun n x => by
    rw [mul_smul, mul_smul, hpow']
  -- the points that stay away from `p`
  have key : ∀ r : ℝ, 0 < r → κ {x : G | x • q ≠ q ∧ r ≤ dist (x • q) p} = 0 := by
    intro r hr
    let S : Set G := {x : G | x • q ≠ q ∧ r ≤ dist (x • q) p}
    have hS : MeasurableSet S :=
      ((isClosed_singleton (x := q)).preimage hcs).measurableSet.compl.inter
        (isClosed_le continuous_const (hcs.dist continuous_const)).measurableSet
    let T : ℕ → Set G := fun n => {x : G | x • q ≠ q ∧ r ≤ dist (a ^ n • x • q) p}
    have hTS : ∀ n, T n = (fun x => a ^ n * x * (a ^ n)⁻¹) ⁻¹' S := by
      intro n
      ext x
      change (x • q ≠ q ∧ r ≤ dist (a ^ n • x • q) p) ↔
        ((a ^ n * x * (a ^ n)⁻¹) • q ≠ q ∧ r ≤ dist ((a ^ n * x * (a ^ n)⁻¹) • q) p)
      rw [hconj]
      refine and_congr_left fun _ => not_congr ⟨fun h => by rw [h, hpow], fun h => ?_⟩
      exact (inv_smul_smul (a ^ n) (x • q)).symm.trans
        ((congrArg (fun b : B => (a ^ n)⁻¹ • b) h).trans (hpow' n))
    have hc : ∀ n : ℕ, Measurable fun x : G => a ^ n * x * (a ^ n)⁻¹ := fun n =>
      ((continuous_const.mul continuous_id).mul continuous_const).measurable
    have hTm : ∀ n, MeasurableSet (T n) := fun n => by
      rw [hTS]
      exact hc n hS
    have hTκ : ∀ n, κ (T n) = κ S := fun n => by
      rw [hTS, ← Measure.map_apply (hc n) hS, hκ]
    let U : ℕ → Set G := fun N => ⋃ n : {n : ℕ // N ≤ n}, T n
    have hU : Antitone U := fun N N' h x hx => by
      obtain ⟨n, hn⟩ := mem_iUnion.1 hx
      exact mem_iUnion.2 ⟨⟨n, h.trans n.2⟩, hn⟩
    have hUempty : ⋂ N, U N = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx => ?_
      rw [mem_iInter] at hx
      have hx0 : x • q ≠ q := by
        obtain ⟨n, hn⟩ := mem_iUnion.1 (hx 0)
        exact hn.1
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (ha _ hx0) r hr
      obtain ⟨n, hn⟩ := mem_iUnion.1 (hx N)
      exact absurd (hN n n.2) (not_lt.2 hn.2)
    have hlim := tendsto_measure_iInter_atTop (μ := κ) (s := U)
      (fun N => (MeasurableSet.iUnion fun n : {n : ℕ // N ≤ n} => hTm n).nullMeasurableSet) hU
      ⟨0, measure_ne_top κ _⟩
    rw [hUempty, measure_empty] at hlim
    refine le_antisymm (ge_of_tendsto' hlim fun N => ?_) zero_le
    calc κ S = κ (T N) := (hTκ N).symm
      _ ≤ κ (U N) := measure_mono (subset_iUnion_of_subset ⟨N, le_rfl⟩ subset_rfl)
  have h1 : κ (⋃ n : ℕ, {x : G | x • q ≠ q ∧ 1 / ((n : ℝ) + 1) ≤ dist (x • q) p}) = 0 :=
    measure_iUnion_null fun n => key _ (by positivity)
  rw [ae_iff]
  refine measure_mono_null (fun x hx => ?_) h1
  rw [mem_ofPred_eq, not_or] at hx
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (dist_pos.2 hx.2)
  exact mem_iUnion.2 ⟨n, hx.1, hn.le⟩

/-- **Strongly ICC from the dynamics on the boundary.** -/
theorem stronglyICC_id_of_dynamics [SecondCountableTopology B] [MulAction.IsPretransitive G B]
    (hfaith : ∀ x : G, (∀ b : B, x • b = b) → x = 1) {a : G} {p q : B} (hq : a • q = q)
    (ha : ∀ b : B, b ≠ q → Tendsto (fun n : ℕ => a ^ n • b) atTop (𝓝 p)) {g : G} (hgq : g • q = q)
    (hgp : g • p ≠ p) : StronglyICC (MonoidHom.id G) := by
  intro κ hprob hκ
  have hκ' : ∀ g : G, κ.map (fun x => g * x * g⁻¹) = κ := hκ
  have hc : ∀ g : G, Measurable fun x : G => g * x * g⁻¹ := fun g =>
    ((continuous_const.mul continuous_id).mul continuous_const).measurable
  -- a property that holds almost everywhere also holds after conjugation
  have hpull : ∀ (g : G) {P : G → Prop}, (∀ᵐ x ∂κ, P x) → ∀ᵐ x ∂κ, P (g * x * g⁻¹) := by
    intro g P hP
    have h : ∀ᵐ x ∂κ.map (fun x => g * x * g⁻¹), P x := by rwa [hκ']
    exact ae_of_ae_map (hc g).aemeasurable h
  have h1 := ae_smul_eq_or hq ha hκ'
  have h2 : ∀ᵐ x ∂κ, x • q = q := by
    filter_upwards [h1, hpull g h1] with x hx hx'
    have hgq' : g⁻¹ • q = q := by rw [inv_smul_eq_iff, hgq]
    rw [mul_smul, mul_smul, hgq'] at hx'
    refine hx.resolve_right fun hxp => ?_
    rw [hxp] at hx'
    rcases hx' with h | h
    · refine hgp ?_
      have h3 : p = q := by rw [← hgq', ← h, inv_smul_smul]
      rw [h3, hgq]
    · exact hgp h
  have h3 : ∀ b : B, ∀ᵐ x ∂κ, x • b = b := by
    intro b
    obtain ⟨h, rfl⟩ := MulAction.exists_smul_eq G q b
    filter_upwards [hpull h⁻¹ h2] with x hx
    rw [inv_inv, mul_smul, mul_smul, inv_smul_eq_iff] at hx
    exact hx
  haveI : Nonempty B := ⟨q⟩
  have h4 : ∀ᵐ x ∂κ, ∀ n : ℕ, x • TopologicalSpace.denseSeq B n = TopologicalSpace.denseSeq B n :=
    ae_all_iff.2 fun n => h3 _
  filter_upwards [h4] with x hx
  refine hfaith x fun b => ?_
  have h5 : (fun b : B => x • b) = id :=
    (TopologicalSpace.denseRange_denseSeq B).equalizer (continuous_const_smul x) continuous_id
      (funext hx)
  exact congrFun h5 b

end Dynamics

/-- A group that is strongly ICC is strongly ICC relative to each of its lattices. -/
theorem stronglyICC_of_isLattice {Γ G : Type*} [Group Γ] [Countable Γ] [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] {μ : Measure G} [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] [NeZero μ]
    {ι : Γ →* G} (hι : Function.Injective ι) (hΓ : IsLattice μ ι.range)
    (hG : StronglyICC (MonoidHom.id G)) : StronglyICC ι := by
  intro κ hprob hκ
  obtain ⟨F, hF, hFfin, hFd⟩ := exists_domain_of_isLattice hι hΓ
  letI act : MulAction Γ G :=
    { smul := fun k g => g * (ι k)⁻¹
      one_smul := fun g => by
        change g * (ι 1)⁻¹ = g
        rw [map_one, inv_one, mul_one]
      mul_smul := fun k k' g => by
        change g * (ι (k * k'))⁻¹ = g * (ι k')⁻¹ * (ι k)⁻¹
        rw [map_mul, mul_inv_rev, mul_assoc] }
  have hact : ∀ k : Γ, MeasurePreserving (fun g : G => k • g) μ μ := fun k =>
    measurePreserving_mul_right μ (ι k)⁻¹
  have hF0 : μ F ≠ 0 := by
    intro h0
    refine NeZero.ne μ (Measure.measure_univ_eq_zero.1 ?_)
    refine measure_mono_null (t := ⋃ k : Γ, (fun g : G => k • g) ⁻¹' F) (fun g _ => ?_)
      (measure_iUnion_null fun k => ?_)
    · obtain ⟨k, hk, -⟩ := hFd g
      exact mem_iUnion.2 ⟨k, hk⟩
    · rw [(hact k).measure_preimage hF.nullMeasurableSet, h0]
  have hconjm : Measurable fun p : G × G => p.1 * p.2 * p.1⁻¹ :=
    (measurable_fst.mul measurable_snd).mul measurable_fst.inv
  -- the measure of a set after conjugation by `g`
  let φ : Set G → G → ℝ≥0∞ := fun E g => κ (Prod.mk g ⁻¹' ((fun p : G × G => p.1 * p.2 * p.1⁻¹) ⁻¹' E))
  have hφm : ∀ E, MeasurableSet E → Measurable (φ E) := fun E hE =>
    measurable_measure_prodMk_left (hconjm hE)
  have hφi : ∀ E, MeasurableSet E → ∀ (k : Γ) (g : G), φ E (g * (ι k)⁻¹) = φ E g := by
    intro E hE k g
    have hm1 : Measurable fun x : G => ι k⁻¹ * x * (ι k⁻¹)⁻¹ :=
      (measurable_const.mul measurable_id).mul measurable_const
    have hm2 : MeasurableSet (Prod.mk g ⁻¹' ((fun p : G × G => p.1 * p.2 * p.1⁻¹) ⁻¹' E)) :=
      measurable_prodMk_left (hconjm hE)
    have h1 : φ E g = κ.map (fun x => ι k⁻¹ * x * (ι k⁻¹)⁻¹)
        (Prod.mk g ⁻¹' ((fun p : G × G => p.1 * p.2 * p.1⁻¹) ⁻¹' E)) := by
      change κ _ = _
      rw [hκ]
    rw [h1, Measure.map_apply hm1 hm2]
    change κ _ = κ _
    congr 1
    ext x
    change g * (ι k)⁻¹ * x * (g * (ι k)⁻¹)⁻¹ ∈ E ↔ g * (ι k⁻¹ * x * (ι k⁻¹)⁻¹) * g⁻¹ ∈ E
    have e : g * (ι k)⁻¹ * x * (g * (ι k)⁻¹)⁻¹ = g * (ι k⁻¹ * x * (ι k⁻¹)⁻¹) * g⁻¹ := by
      rw [map_inv]
      group
    rw [e]
  let ν : Measure G :=
    (μ F)⁻¹ • ((μ.restrict F).prod κ).map fun p : G × G => p.1 * p.2 * p.1⁻¹
  have hνdef : ν = (μ F)⁻¹ • ((μ.restrict F).prod κ).map fun p : G × G => p.1 * p.2 * p.1⁻¹ := rfl
  have hmap : ∀ E, MeasurableSet E →
      ((μ.restrict F).prod κ).map (fun p : G × G => p.1 * p.2 * p.1⁻¹) E = ∫⁻ g in F, φ E g ∂μ :=
    fun E hE => (Measure.map_apply hconjm hE).trans (Measure.prod_apply (hconjm hE))
  haveI : IsFiniteMeasure (μ.restrict F) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hFfin.lt_top⟩
  have hνprob : IsProbabilityMeasure ν := ⟨by
    rw [hνdef, Measure.smul_apply, Measure.map_apply hconjm MeasurableSet.univ, preimage_univ,
      ← univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ, measure_univ, mul_one,
      smul_eq_mul, ENNReal.inv_mul_cancel hF0 hFfin]⟩
  have hνinv : ∀ h : G, ν.map (fun x => h * x * h⁻¹) = ν := by
    intro h
    have hc : Measurable fun x : G => h * x * h⁻¹ :=
      (measurable_const.mul measurable_id).mul measurable_const
    rw [hνdef, Measure.map_smul _ hc.aemeasurable]
    congr 1
    refine Measure.ext fun E hE => ?_
    rw [Measure.map_apply hc hE, hmap _ (hc hE), hmap _ hE]
    have hmul := measurePreserving_mul_left μ h
    have e : ∀ g : G, φ ((fun x => h * x * h⁻¹) ⁻¹' E) g = φ E (h * g) := by
      intro g
      change κ _ = κ _
      congr 1
      ext x
      change h * (g * x * g⁻¹) * h⁻¹ ∈ E ↔ h * g * x * (h * g)⁻¹ ∈ E
      have e' : h * (g * x * g⁻¹) * h⁻¹ = h * g * x * (h * g)⁻¹ := by group
      rw [e']
    calc ∫⁻ g in F, φ ((fun x => h * x * h⁻¹) ⁻¹' E) g ∂μ = ∫⁻ g in F, φ E (h * g) ∂μ :=
          lintegral_congr fun g => e g
      _ = ∫⁻ g in (fun g => h * g) ⁻¹' F, φ E (h * g) ∂μ := by
          refine lintegral_domain_eq (K := Γ) hact hF (hmul.measurable hF)
            (Eventually.of_forall hFd) (Eventually.of_forall fun g => ?_)
            ((hφm E hE).comp hmul.measurable) fun k => Eventually.of_forall fun g => ?_
          · obtain ⟨k, hk, hu⟩ := hFd (h * g)
            refine ⟨k, ?_, fun k' hk' => hu k' ?_⟩
            · change h * (g * (ι k)⁻¹) ∈ F
              rw [← mul_assoc]
              exact hk
            · have h1 : h * (g * (ι k')⁻¹) ∈ F := hk'
              rwa [← mul_assoc] at h1
          · change φ E (h * (g * (ι k)⁻¹)) = φ E (h * g)
            rw [← mul_assoc, hφi E hE]
      _ = ∫⁻ g in F, φ E g ∂μ := hmul.setLIntegral_comp_preimage hF (hφm E hE)
  have h1 : ν {x | ¬ x = 1} = 0 := ae_iff.1 (hG ν hνprob hνinv)
  have h2 : ((μ.restrict F).prod κ).map (fun p : G × G => p.1 * p.2 * p.1⁻¹) {x | ¬ x = 1} = 0 := by
    rw [hνdef, Measure.smul_apply, smul_eq_mul, mul_eq_zero] at h1
    exact h1.resolve_left (ENNReal.inv_ne_zero.2 hFfin)
  have h3 : ∀ᵐ p ∂(μ.restrict F).prod κ, p.1 * p.2 * p.1⁻¹ = 1 :=
    ae_of_ae_map hconjm.aemeasurable (ae_iff.2 h2)
  haveI : (ae (μ.restrict F)).NeBot := ae_neBot.2 fun h0 => hF0 (Measure.restrict_eq_zero.1 h0)
  obtain ⟨g, hg⟩ := (Measure.ae_ae_of_ae_prod h3).exists
  filter_upwards [hg] with x hx
  have hx' : g * x * g⁻¹ = 1 := hx
  exact conj_eq_one_iff.1 hx'

end QuaternionicCayleyMERigidity.Lib.Taut.Couplings
