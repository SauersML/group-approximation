/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Area.Count
public import Mathlib.Analysis.Calculus.FDeriv.Const
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.LinearAlgebra.FreeModule.Determinant
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
public import Mathlib.Topology.MetricSpace.Polish

set_option autoImplicit false

/-!
# Cutting a family of maps into injective pieces

Let `Q ω` be a family of maps, measurable in `(ω, y)` and continuous in `y` on an open set `U`.

* On `U` the derivative in `y` is a measurable function of `(ω, y)`. The graph of the derivative is
  given by countably many conditions, and it lies over the set of differentiable points
  injectively; so this follows from the theorem of Lusin and Souslin.
* The points at which the derivative is invertible are covered by countably many measurable sets on
  which `(ω, y) ↦ (ω, Q ω y)` is injective. For near such a point `y` we have
  `|y' - y| ≤ k |Q ω y' - Q ω y|` for some `k`, at a scale `1 / k`, and by continuity it is enough
  to ask this for `y'` in a countable dense set.
-/

@[expose] public section

open MeasureTheory Set Function
open scoped ENNReal Topology

namespace QuaternionicCayleyMERigidity.Lib.Taut.Area

/-- An inequality between continuous functions extends from a dense subset. -/
theorem le_of_dense {E : Type*} [PseudoMetricSpace E] {D U : Set E} (hDU : D ⊆ U)
    (hD : U ⊆ closure D) {a b : E → ℝ} (ha : ContinuousOn a U) (hb : ContinuousOn b U) {y : E}
    {r : ℝ} (h : ∀ x ∈ D, dist x y < r → a x ≤ b x) : ∀ x ∈ U, dist x y < r → a x ≤ b x := by
  intro x hx hxr
  by_contra hlt
  rw [not_le] at hlt
  have h₁ : ∀ᶠ x' in 𝓝[U] x, b x' < a x' := Filter.Tendsto.eventually_lt (hb x hx) (ha x hx) hlt
  have h₂ : ∀ᶠ x' in 𝓝[U] x, x' ∈ Metric.ball y r :=
    mem_nhdsWithin_of_mem_nhds (Metric.isOpen_ball.mem_nhds hxr)
  haveI : (𝓝[D] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hD hx)
  obtain ⟨x', ⟨h₁', h₂'⟩, h₃'⟩ :=
    (((h₁.and h₂).filter_mono (nhdsWithin_mono x hDU)).and self_mem_nhdsWithin).exists
  exact absurd (h x' h₃' h₂') (not_le.2 h₁')

variable {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem differentiableAt_of_det_ne_zero [FiniteDimensional ℝ E] {Q : E → E} {y : E}
    (h : (fderiv ℝ Q y).det ≠ 0) : DifferentiableAt ℝ Q y := by
  by_contra hd
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact hd (hasFDerivAt_of_subsingleton Q y).differentiableAt
  · rw [fderiv_zero_of_not_differentiableAt hd] at h
    exact h (LinearMap.det_zero'' (R := ℝ) (M := E))

/-- The points of `U` from which `Q` moves the points at distance less than `1 / (k + 1)` away, up
to the factor `k + 1`. -/
def expanding (Q : E → E) (U : Set E) (k : ℕ) : Set E :=
  {y | y ∈ U ∧ ∀ x ∈ U, dist x y < 1 / ((k : ℝ) + 1) → dist x y ≤ ((k : ℝ) + 1) * dist (Q x) (Q y)}

theorem exists_mem_expanding [FiniteDimensional ℝ E] {Q : E → E} {U : Set E} {y : E} (hy : y ∈ U)
    (h : (fderiv ℝ Q y).det ≠ 0) : ∃ k, y ∈ expanding Q U k := by
  have hd := (differentiableAt_of_det_ne_zero h).hasFDerivAt
  set L := fderiv ℝ Q y
  let e := L.toContinuousLinearEquivOfDetNeZero h
  set C : ℝ := ‖(e.symm : E →L[ℝ] E)‖ + 1
  have hC : 0 < C := by positivity
  have hv : ∀ v, ‖v‖ ≤ C * ‖L v‖ := by
    intro v
    have h₁ : (e.symm : E →L[ℝ] E) (L v) = v := by
      have hev : e v = L v := L.toContinuousLinearEquivOfDetNeZero_apply h v
      rw [← hev]
      exact e.symm_apply_apply v
    have h₂ := (e.symm : E →L[ℝ] E).le_opNorm (L v)
    rw [h₁] at h₂
    exact h₂.trans (mul_le_mul_of_nonneg_right (by simp [C]) (norm_nonneg _))
  have hc : 0 < 1 / (2 * C) := by positivity
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
    (Asymptotics.isLittleO_iff.1 (hasFDerivAt_iff_isLittleO.1 hd) hc)
  obtain ⟨k, hk⟩ := exists_nat_ge (max (2 * C) (1 / δ))
  have hk₁ : 2 * C ≤ k := (le_max_left _ _).trans hk
  have hk₂ : 1 / δ ≤ k := (le_max_right _ _).trans hk
  refine ⟨k, hy, fun x _ hx => ?_⟩
  have hxδ : dist x y < δ := by
    refine hx.trans_le ?_
    rw [div_le_iff₀ hδ] at hk₂
    rw [div_le_iff₀ (by positivity)]
    linarith [mul_comm δ (k : ℝ), mul_add δ (k : ℝ) 1]
  have h₃ := hball hxδ
  have h₄ := hv (x - y)
  have h₅ : ‖L (x - y)‖ ≤ ‖Q x - Q y‖ + ‖Q x - Q y - L (x - y)‖ := by
    have h' := norm_sub_le (Q x - Q y) (Q x - Q y - L (x - y))
    rwa [sub_sub_cancel] at h'
  have h₆ := mul_le_mul_of_nonneg_left (h₅.trans (add_le_add le_rfl h₃)) hC.le
  have h₇ : C * (1 / (2 * C) * ‖x - y‖) = ‖x - y‖ / 2 := by
    field_simp
  rw [mul_add, h₇] at h₆
  have h₈ : ‖x - y‖ ≤ 2 * C * ‖Q x - Q y‖ := by linarith
  rw [dist_eq_norm, dist_eq_norm]
  exact h₈.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

variable [MeasurableSpace Ω] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {U : Set E} {Q : Ω → E → E}

theorem measurableSet_expanding (hU : IsOpen U) (hm : Measurable fun p : Ω × E => Q p.1 p.2)
    (hc : ∀ ω, ContinuousOn (Q ω) U) (k : ℕ) :
    MeasurableSet {p : Ω × E | p.2 ∈ expanding (Q p.1) U k} := by
  obtain ⟨D, hDU, hDc, hD⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace U).exists_countable_dense_subset
  have h : {p : Ω × E | p.2 ∈ expanding (Q p.1) U k} = Prod.snd ⁻¹' U ∩
      ⋂ x ∈ D, {p : Ω × E | dist x p.2 < 1 / ((k : ℝ) + 1) →
        dist x p.2 ≤ ((k : ℝ) + 1) * dist (Q p.1 x) (Q p.1 p.2)} := by
    ext ⟨ω, y⟩
    simp only [mem_inter_iff, mem_iInter, mem_setOf_eq, mem_preimage]
    refine and_congr_right fun _ => ⟨fun h x hx => h x (hDU hx), fun h => ?_⟩
    exact le_of_dense hDU hD (continuousOn_dist continuousOn_id continuousOn_const)
      (continuousOn_const.mul (continuousOn_dist (hc ω) continuousOn_const)) h
  rw [h]
  refine (measurable_snd hU.measurableSet).inter (.biInter hDc fun x _ => ?_)
  have hx : Measurable fun p : Ω × E => Q p.1 x := hm.comp (measurable_fst.prodMk measurable_const)
  exact (measurableSet_lt (measurable_const.dist measurable_snd) measurable_const).imp
    (measurableSet_le (measurable_const.dist measurable_snd) ((hx.dist hm).const_mul _))

/-- The derivatives of a family form a measurable set. -/
theorem measurableSet_hasFDerivAt (hU : IsOpen U) (hm : Measurable fun p : Ω × E => Q p.1 p.2)
    (hc : ∀ ω, ContinuousOn (Q ω) U) :
    MeasurableSet {q : (Ω × E) × (E →L[ℝ] E) | q.1.2 ∈ U ∧ HasFDerivAt (Q q.1.1) q.2 q.1.2} := by
  obtain ⟨D, hDU, hDc, hD⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace U).exists_countable_dense_subset
  have h : {q : (Ω × E) × (E →L[ℝ] E) | q.1.2 ∈ U ∧ HasFDerivAt (Q q.1.1) q.2 q.1.2} =
      (fun q => q.1.2) ⁻¹' U ∩ ⋂ n : ℕ, ⋃ m : ℕ, ⋂ x ∈ D,
        {q : (Ω × E) × (E →L[ℝ] E) | dist x q.1.2 < 1 / ((m : ℝ) + 1) →
          ‖Q q.1.1 x - Q q.1.1 q.1.2 - q.2 (x - q.1.2)‖ ≤ 1 / ((n : ℝ) + 1) * ‖x - q.1.2‖} := by
    ext ⟨⟨ω, y⟩, L⟩
    simp only [mem_inter_iff, mem_iInter, mem_iUnion, mem_setOf_eq, mem_preimage]
    refine and_congr_right fun hy => ?_
    rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    constructor
    · intro h n
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
        (h (Nat.one_div_pos_of_nat (α := ℝ) (n := n)))
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
      exact ⟨m, fun x _ hx => hball (hx.trans hm)⟩
    · intro h c hc'
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hc'
      obtain ⟨m, hm⟩ := h n
      have hL : ContinuousOn (fun x => L (x - y)) U :=
        (L.continuous.comp (continuous_id.sub continuous_const)).continuousOn
      have h' := le_of_dense hDU hD (((hc ω).sub continuousOn_const).sub hL).norm
        (continuousOn_const.mul (continuousOn_id.sub continuousOn_const).norm) hm
      filter_upwards [hU.mem_nhds hy,
        Metric.ball_mem_nhds y (Nat.one_div_pos_of_nat (α := ℝ) (n := m))] with x hxU hxb
      exact (h' x hxU hxb).trans (mul_le_mul_of_nonneg_right hn.le (norm_nonneg _))
  rw [h]
  have h₂ : Measurable fun q : (Ω × E) × (E →L[ℝ] E) => q.1.2 :=
    measurable_snd.comp measurable_fst
  refine (h₂ hU.measurableSet).inter (.iInter fun n => .iUnion fun m => .biInter hDc fun x _ => ?_)
  have happ : Measurable fun r : (E →L[ℝ] E) × E => r.1 r.2 :=
    (continuous_fst.clm_apply continuous_snd).measurable
  have h₃ : Measurable fun q : (Ω × E) × (E →L[ℝ] E) => Q q.1.1 x :=
    hm.comp ((measurable_fst.comp measurable_fst).prodMk measurable_const)
  have h₄ : Measurable fun q : (Ω × E) × (E →L[ℝ] E) => Q q.1.1 q.1.2 := hm.comp measurable_fst
  have h₅ : Measurable fun q : (Ω × E) × (E →L[ℝ] E) => q.2 (x - q.1.2) :=
    happ.comp (measurable_snd.prodMk (measurable_const.sub h₂))
  exact (measurableSet_lt (measurable_const.dist h₂) measurable_const).imp
    (measurableSet_le ((h₃.sub h₄).sub h₅).norm ((measurable_const.sub h₂).norm.const_mul _))

/-- On `U` the derivative is a measurable function of the parameter and the point. -/
theorem exists_measurable_fderiv [StandardBorelSpace Ω] (hU : IsOpen U)
    (hm : Measurable fun p : Ω × E => Q p.1 p.2) (hc : ∀ ω, ContinuousOn (Q ω) U) :
    ∃ D : Ω × E → E →L[ℝ] E, Measurable D ∧
      ∀ p : Ω × E, p.2 ∈ U → D p = fderiv ℝ (Q p.1) p.2 := by
  set V := {p : Ω × E | p.2 ∈ U ∧ DifferentiableAt ℝ (Q p.1) p.2}
  have h : ∀ S : Set (E →L[ℝ] E), MeasurableSet S →
      MeasurableSet ((fun p : Ω × E => fderiv ℝ (Q p.1) p.2) ⁻¹' S ∩ V) := by
    intro S hS
    have hset : (fun p : Ω × E => fderiv ℝ (Q p.1) p.2) ⁻¹' S ∩ V = Prod.fst ''
        ({q : (Ω × E) × (E →L[ℝ] E) | q.1.2 ∈ U ∧ HasFDerivAt (Q q.1.1) q.2 q.1.2} ∩
          Prod.snd ⁻¹' S) := by
      ext p
      constructor
      · rintro ⟨h₁, h₂, h₃⟩
        exact ⟨(p, fderiv ℝ (Q p.1) p.2), ⟨⟨h₂, h₃.hasFDerivAt⟩, h₁⟩, rfl⟩
      · rintro ⟨⟨p', L⟩, ⟨⟨h₁, h₂⟩, h₃⟩, rfl⟩
        exact ⟨(congrArg (· ∈ S) h₂.fderiv).mpr h₃, h₁, h₂.differentiableAt⟩
    rw [hset]
    refine ((measurableSet_hasFDerivAt hU hm hc).inter
      (measurable_snd hS)).image_of_measurable_injOn measurable_fst ?_
    rintro ⟨p, L⟩ ⟨⟨_, h₁⟩, _⟩ ⟨p', L'⟩ ⟨⟨_, h₂⟩, _⟩ hpp
    obtain rfl : p = p' := hpp
    exact Prod.ext rfl (h₁.unique h₂)
  have hV : MeasurableSet V := by simpa using h univ .univ
  refine ⟨V.indicator fun p => fderiv ℝ (Q p.1) p.2, fun S hS => ?_, fun p hp => ?_⟩
  · rw [indicator_preimage]
    have h0 : MeasurableSet ((0 : Ω × E → E →L[ℝ] E) ⁻¹' S) :=
      (measurable_const (a := (0 : E →L[ℝ] E))) hS
    exact (h S hS).union (h0.diff hV)
  · by_cases hd : DifferentiableAt ℝ (Q p.1) p.2
    · exact indicator_of_mem (show p ∈ V from ⟨hp, hd⟩) _
    · rw [indicator_of_notMem fun h' : p ∈ V => hd h'.2, fderiv_zero_of_not_differentiableAt hd]

/-- A measurable set of points with invertible derivative is a disjoint union of countably many
measurable sets on which `(ω, y) ↦ (ω, Q ω y)` is injective. -/
theorem exists_partition (hU : IsOpen U) (hm : Measurable fun p : Ω × E => Q p.1 p.2)
    (hc : ∀ ω, ContinuousOn (Q ω) U) {A : Set (Ω × E)} (hA : MeasurableSet A)
    (hAU : ∀ p ∈ A, p.2 ∈ U) (hAd : ∀ p ∈ A, (fderiv ℝ (Q p.1) p.2).det ≠ 0) :
    ∃ C : ℕ → Set (Ω × E), (∀ n, MeasurableSet (C n)) ∧ Pairwise (Disjoint on C) ∧
      ⋃ n, C n = A ∧ ∀ n, InjOn (fun p : Ω × E => (p.1, Q p.1 p.2)) (C n) := by
  let B : ℕ × ℕ → Set (Ω × E) := fun i => (A ∩ {p | p.2 ∈ expanding (Q p.1) U i.1}) ∩
    Prod.snd ⁻¹' Metric.ball (TopologicalSpace.denseSeq E i.2) (1 / ((i.1 : ℝ) + 1) / 2)
  have hB : ∀ i, MeasurableSet (B i) := fun i =>
    (hA.inter (measurableSet_expanding hU hm hc i.1)).inter (measurable_snd measurableSet_ball)
  have hBinj : ∀ i, InjOn (fun p : Ω × E => (p.1, Q p.1 p.2)) (B i) := by
    rintro ⟨k, m⟩ ⟨ω, y⟩ ⟨⟨_, hy⟩, hyb⟩ ⟨ω', x⟩ ⟨⟨hx, _⟩, hxb⟩ hxy
    obtain ⟨hω, hQ⟩ : ω = ω' ∧ Q ω y = Q ω' x := Prod.mk.inj hxy
    subst hω
    have h₁ : dist y (TopologicalSpace.denseSeq E m) < 1 / ((k : ℝ) + 1) / 2 := hyb
    have h₂ : dist x (TopologicalSpace.denseSeq E m) < 1 / ((k : ℝ) + 1) / 2 := hxb
    have h₃ : dist x y < 1 / ((k : ℝ) + 1) := by
      linarith [dist_triangle_right x y (TopologicalSpace.denseSeq E m)]
    have h₄ : dist x y ≤ ((k : ℝ) + 1) * dist (Q ω x) (Q ω y) := hy.2 x (hAU _ hx) h₃
    rw [hQ, dist_self, mul_zero] at h₄
    exact Prod.ext rfl (dist_le_zero.1 h₄).symm
  refine ⟨disjointed fun n => B n.unpair, fun n => .disjointed (fun n => hB _) n,
    disjoint_disjointed _, ?_, fun n => (hBinj n.unpair).mono (disjointed_subset _ n)⟩
  rw [iUnion_disjointed]
  refine Subset.antisymm (iUnion_subset fun n p hp => hp.1.1) fun p hp => ?_
  obtain ⟨k, hk⟩ := exists_mem_expanding (hAU p hp) (hAd p hp)
  obtain ⟨m, hm'⟩ := (TopologicalSpace.denseRange_denseSeq E).exists_dist_lt p.2
    (half_pos (Nat.one_div_pos_of_nat (α := ℝ) (n := k)))
  refine mem_iUnion.2 ⟨Nat.pair k m, ?_⟩
  rw [Nat.unpair_pair]
  exact ⟨⟨hp, hk⟩, hm'⟩

/-- The number of solutions in a measurable set of points with invertible derivative is
measurable. -/
theorem measurable_count_regular [StandardBorelSpace Ω] (hU : IsOpen U)
    (hm : Measurable fun p : Ω × E => Q p.1 p.2) (hc : ∀ ω, ContinuousOn (Q ω) U)
    {A : Set (Ω × E)} (hA : MeasurableSet A) (hAU : ∀ p ∈ A, p.2 ∈ U)
    (hAd : ∀ p ∈ A, (fderiv ℝ (Q p.1) p.2).det ≠ 0) :
    Measurable fun p : Ω × E => count (Q p.1) {y | (p.1, y) ∈ A} p.2 := by
  obtain ⟨C, hC, hd, hCA, hinj⟩ := exists_partition hU hm hc hA hAU hAd
  have hT : Measurable fun p : Ω × E => (p.1, Q p.1 p.2) := measurable_fst.prodMk hm
  have h : ∀ p : Ω × E, (count (Q p.1) {y | (p.1, y) ∈ A} p.2 : ℝ≥0∞) =
      ∑' n, ((fun p : Ω × E => (p.1, Q p.1 p.2)) '' C n).indicator 1 p := by
    rintro ⟨ω, z⟩
    have hset : {y | (ω, y) ∈ A} = ⋃ n, {y | (ω, y) ∈ C n} := by
      ext y
      rw [← hCA]
      simp only [mem_setOf_eq, mem_iUnion]
    have hcount := encard_eq_tsum (Q := Q ω) (C := fun n => {y | (ω, y) ∈ C n})
      (fun n m hnm => (hd hnm).preimage (Prod.mk ω))
      (fun n y hy x hx hyx => (Prod.mk.inj (hinj n hy hx (Prod.ext rfl hyx))).2) z
    rw [← hset] at hcount
    refine hcount.trans (tsum_congr fun n => ?_)
    have hiff : z ∈ Q ω '' {y | (ω, y) ∈ C n} ↔
        (ω, z) ∈ (fun p : Ω × E => (p.1, Q p.1 p.2)) '' C n := by
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨(ω, y), hy, rfl⟩
      · rintro ⟨⟨ω', y⟩, hy, hyz⟩
        obtain ⟨hω, hQ⟩ : ω' = ω ∧ Q ω' y = z := Prod.mk.inj hyz
        subst hω
        exact ⟨y, hy, hQ⟩
    by_cases hz : z ∈ Q ω '' {y | (ω, y) ∈ C n}
    · rw [indicator_of_mem hz, indicator_of_mem (hiff.1 hz), Pi.one_apply, Pi.one_apply]
    · rw [indicator_of_notMem hz, indicator_of_notMem (mt hiff.2 hz)]
  have h' : Measurable fun p : Ω × E => (count (Q p.1) {y | (p.1, y) ∈ A} p.2 : ℝ≥0∞) := by
    simp only [h]
    exact Measurable.tsum fun n =>
      measurable_one.indicator ((hC n).image_of_measurable_injOn hT (hinj n))
  refine ENat.measurable_iff.2 fun n => ?_
  have hset : (fun p : Ω × E => count (Q p.1) {y | (p.1, y) ∈ A} p.2) ⁻¹' {(n : ℕ∞)} =
      (fun p : Ω × E => (count (Q p.1) {y | (p.1, y) ∈ A} p.2 : ℝ≥0∞)) ⁻¹' {((n : ℕ∞) : ℝ≥0∞)} := by
    ext p
    simp only [mem_preimage, mem_singleton_iff, ENat.toENNReal_inj]
  rw [hset]
  exact h' (measurableSet_singleton _)

end QuaternionicCayleyMERigidity.Lib.Taut.Area
