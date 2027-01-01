/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Mix

/-!
# Drawing the points in a region anew

On the space of configurations: drawing the points in a region anew keeps the law. From this:
independence of events of disjoint regions, local events around sets of small probability, and the
covariance of a function with the centred indicator of a change in a region.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Metric ProbabilityTheory
open scoped ENNReal

namespace ProximityRoutesKPZ
namespace P71

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {ω : Ω → Set ℂ}

/-- The law of a Poisson process on the configurations is a Poisson process. -/
lemma isPoisson_canon (h : IsPoissonProcess P ω) :
    IsPoissonProcess (P.map (Law.conf h)) fun V : Law.Config => V.1 := by
  refine ⟨fun V R => V.2 R, fun A hA hAb => Law.randomPoints.count A hA hAb,
    fun n A hA hAb hd k => ?_⟩
  have m : MeasurableSet {V : Law.Config | ∀ j, (V.1 ∩ A j).ncard = k j} := by
    rw [setOf_forall]
    exact MeasurableSet.iInter fun j =>
      Law.randomPoints.count _ (hA j) (hAb j) (measurableSet_singleton (k j))
  rw [Measure.map_apply (Law.measurable_conf h) m]
  exact h.law n A hA hAb hd k

/-- The points of `p.1` in `U` and the points of `p.2` outside. -/
noncomputable def swap (U : Set ℂ) (p : Law.Config × Law.Config) : Law.Config :=
  ⟨Law.mix U p.1.1 p.2.1, fun R => by
    refine ((p.1.2 R).union (p.2.2 R)).subset ?_
    rintro v ⟨⟨h1, -⟩ | ⟨h1, -⟩, h2⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩⟩

/-- `F` depends only on the points in `B`. -/
noncomputable def Dep {α : Type*} (B : Set ℂ) (F : Law.Config → α) : Prop :=
  ∀ V W : Law.Config, V.1 ∩ B = W.1 ∩ B → F V = F W

lemma Dep.mono {α : Type*} {B C : Set ℂ} {F : Law.Config → α} (h : Dep B F) (hBC : B ⊆ C) :
    Dep C F := fun V W e => h V W (by
  have := congrArg (· ∩ B) e
  simpa only [inter_assoc, inter_eq_right.2 hBC] using this)

lemma Dep.swap_in {α : Type*} {B U : Set ℂ} {F : Law.Config → α} (h : Dep B F) (hB : B ⊆ U)
    (a b : Law.Config) : F (swap U (a, b)) = F a :=
  h.mono hB _ _ (Law.mix_inter_of_subset subset_rfl)

lemma Dep.swap_out {α : Type*} {B U : Set ℂ} {F : Law.Config → α} (h : Dep B F)
    (hB : Disjoint B U) (a b : Law.Config) : F (swap U (a, b)) = F b :=
  h _ _ (Law.mix_inter_of_disjoint hB)

variable {Q : Measure Law.Config} [IsProbabilityMeasure Q]

lemma preserving (hQ : IsPoissonProcess Q fun V : Law.Config => V.1) {U : Set ℂ}
    (hU : MeasurableSet U) : MeasurePreserving (swap U) (Q.prod Q) Q := by
  have hm := Law.isPoisson_mix hQ hU
  refine ⟨Law.measurable_conf hm, ?_⟩
  have e := Law.map_conf_eq hm hQ
  have i : Law.conf hQ = id := rfl
  rw [i, Measure.map_id] at e
  exact e

lemma integral_split (hQ : IsPoissonProcess Q fun V : Law.Config => V.1) {U : Set ℂ}
    (hU : MeasurableSet U) {F : Law.Config → ℝ} (hF : Integrable F Q) :
    ∫ V, F V ∂Q = ∫ a, ∫ b, F (swap U (b, a)) ∂Q ∂Q := by
  have mp := preserving hQ hU
  have hi : Integrable (fun p => F (swap U p)) (Q.prod Q) := mp.integrable_comp_of_integrable hF
  have e : ∫ V, F V ∂Q = ∫ p, F (swap U p) ∂(Q.prod Q) := by
    conv_lhs => rw [← mp.map_eq]
    exact integral_map mp.measurable.aemeasurable (by rw [mp.map_eq]; exact hF.1)
  rw [e]
  exact integral_prod_symm _ hi

/-- Events of disjoint regions are independent. -/
lemma measure_inter_dep (hQ : IsPoissonProcess Q fun V : Law.Config => V.1) {B : Set ℂ}
    (hB : MeasurableSet B) {s t : Set Law.Config} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (ds : Dep B (· ∈ s)) (dt : Dep Bᶜ (· ∈ t)) : Q (s ∩ t) = Q s * Q t := by
  have mp := preserving hQ hB
  have e : swap B ⁻¹' (s ∩ t) = s ×ˢ t := by
    ext ⟨a, b⟩
    have h1 : (swap B (a, b) ∈ s) = (a ∈ s) := ds.swap_in subset_rfl a b
    have h2 : (swap B (a, b) ∈ t) = (b ∈ t) := dt.swap_out disjoint_compl_left a b
    change swap B (a, b) ∈ s ∧ swap B (a, b) ∈ t ↔ a ∈ s ∧ b ∈ t
    rw [h1, h2]
  rw [← mp.measure_preimage (hs.inter ht).nullMeasurableSet, e, Measure.prod_prod]

lemma measure_biInter_dep (hQ : IsPoissonProcess Q fun V : Law.Config => V.1) {ι : Type*}
    (B : ι → Set ℂ) (hB : ∀ i, MeasurableSet (B i)) (s : ι → Set Law.Config)
    (hs : ∀ i, MeasurableSet (s i)) (ds : ∀ i, Dep (B i) (· ∈ s i)) (T : Finset ι)
    (hT : (T : Set ι).Pairwise fun i j => Disjoint (B i) (B j)) :
    Q (⋂ i ∈ T, s i) = ∏ i ∈ T, Q (s i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a T ha ih =>
    rw [Finset.coe_insert, Set.pairwise_insert_of_notMem (by simpa using ha)] at hT
    rw [Finset.set_biInter_insert, Finset.prod_insert ha, ← ih hT.1]
    refine measure_inter_dep hQ (hB a) (hs a)
      (Finset.measurableSet_biInter _ fun i _ => hs i) (ds a) fun V W e => ?_
    refine propext ?_
    simp only [mem_iInter]
    refine forall₂_congr fun i hi => ?_
    have sub : B i ⊆ (B a)ᶜ := fun x hx hx' => disjoint_left.1 (hT.2 i hi).1 hx' hx
    exact Iff.of_eq ((ds i).mono sub V W e)

/-- A local set inside a measurable set lies in a local measurable set which is not larger. -/
lemma exists_local (hQ : IsPoissonProcess Q fun V : Law.Config => V.1) {B : Set ℂ}
    (hB : MeasurableSet B) {s E : Set Law.Config} (ds : Dep B (· ∈ s)) (hsE : s ⊆ E)
    (hE : MeasurableSet E) :
    ∃ t : Set Law.Config, MeasurableSet t ∧ Dep B (· ∈ t) ∧ s ⊆ t ∧ Q t ≤ Q E := by
  have mp := preserving hQ hB
  have Em : MeasurableSet (swap B ⁻¹' E) := mp.measurable hE
  set φ : Law.Config → ℝ≥0∞ := fun a => Q (Prod.mk a ⁻¹' (swap B ⁻¹' E)) with hφ
  have φm : Measurable φ := measurable_measure_prodMk_left Em
  refine ⟨{a | 1 ≤ φ a}, φm measurableSet_Ici, fun V W e => ?_, fun a ha => ?_, ?_⟩
  · have : Prod.mk V ⁻¹' (swap B ⁻¹' E) = Prod.mk W ⁻¹' (swap B ⁻¹' E) := by
      ext b
      have : swap B (V, b) = swap B (W, b) := by
        refine Subtype.ext ?_
        change V.1 ∩ B ∪ b.1 \ B = W.1 ∩ B ∪ b.1 \ B
        rw [e]
      simp only [mem_preimage, this]
    change (1 ≤ φ V) = (1 ≤ φ W)
    rw [hφ]
    simp only [this]
  · have : Prod.mk a ⁻¹' (swap B ⁻¹' E) = univ := by
      refine eq_univ_of_forall fun b => hsE ?_
      have e : (swap B (a, b) ∈ s) = (a ∈ s) := ds.swap_in subset_rfl a b
      change swap B (a, b) ∈ s
      rw [e]
      exact ha
    change 1 ≤ φ a
    rw [hφ]
    simp only [this, measure_univ, le_refl]
  · have h1 := mul_meas_ge_le_lintegral (μ := Q) φm 1
    rw [one_mul] at h1
    refine h1.trans (le_of_eq ?_)
    rw [← mp.measure_preimage hE.nullMeasurableSet, Measure.prod_apply Em]

/-- The share of the fillings of `U` which put the configuration in `G`. -/
noncomputable def share (Q : Measure Law.Config) (U : Set ℂ) (G : Set Law.Config)
    (a : Law.Config) : ℝ :=
  ∫ b, G.indicator (fun _ => (1 : ℝ)) (swap U (b, a)) ∂Q

/-- The centred indicator of `G`, given the points outside `U`. -/
noncomputable def resid (Q : Measure Law.Config) (U : Set ℂ) (G : Set Law.Config)
    (a : Law.Config) : ℝ :=
  G.indicator (fun _ => (1 : ℝ)) a - share Q U G a

variable {U : Set ℂ} {G : Set Law.Config}

lemma ind_le (G : Set Law.Config) (a : Law.Config) :
    0 ≤ G.indicator (fun _ => (1 : ℝ)) a ∧ G.indicator (fun _ => (1 : ℝ)) a ≤ 1 :=
  ⟨indicator_nonneg (fun _ _ => zero_le_one) _,
    indicator_le_self' (fun _ _ => zero_le_one) a⟩

lemma measurable_share (hQ : IsPoissonProcess Q fun V : Law.Config => V.1) (hU : MeasurableSet U)
    (hG : MeasurableSet G) : Measurable (share Q U G) := by
  have m : Measurable fun p : Law.Config × Law.Config =>
      G.indicator (fun _ => (1 : ℝ)) (swap U (p.2, p.1)) :=
    ((measurable_const.indicator hG).comp (preserving hQ hU).measurable).comp measurable_swap
  exact (m.stronglyMeasurable.integral_prod_right' (ν := Q)).measurable

lemma integrable_ind_swap (hQ : IsPoissonProcess Q fun V : Law.Config => V.1)
    (hU : MeasurableSet U) (hG : MeasurableSet G) (a : Law.Config) :
    Integrable (fun b => G.indicator (fun _ => (1 : ℝ)) (swap U (b, a))) Q := by
  refine Integrable.of_bound (C := 1) ?_ (ae_of_all _ fun b => ?_)
  · exact (((measurable_const.indicator hG).comp (preserving hQ hU).measurable).comp
      measurable_prodMk_right).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (ind_le _ _).1]
    exact (ind_le _ _).2

lemma share_mem (hQ : IsPoissonProcess Q fun V : Law.Config => V.1) (hU : MeasurableSet U)
    (hG : MeasurableSet G) (a : Law.Config) : 0 ≤ share Q U G a ∧ share Q U G a ≤ 1 := by
  refine ⟨integral_nonneg fun b => (ind_le _ _).1, ?_⟩
  refine (integral_mono (integrable_ind_swap hQ hU hG a) (integrable_const 1)
    fun b => (ind_le _ _).2).trans_eq ?_
  simp

lemma abs_resid (hQ : IsPoissonProcess Q fun V : Law.Config => V.1) (hU : MeasurableSet U)
    (hG : MeasurableSet G) (a : Law.Config) : |resid Q U G a| ≤ 1 := by
  have h1 := ind_le G a
  have h2 := share_mem hQ hU hG a
  rw [resid, abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

lemma measurable_resid (hQ : IsPoissonProcess Q fun V : Law.Config => V.1) (hU : MeasurableSet U)
    (hG : MeasurableSet G) : Measurable (resid Q U G) :=
  (measurable_const.indicator hG).sub (measurable_share hQ hU hG)

/-- **The covariance with the centred indicator** is the mean change. -/
lemma integral_mul_resid (hQ : IsPoissonProcess Q fun V : Law.Config => V.1)
    (hU : MeasurableSet U) (hG : MeasurableSet G) {T : Law.Config → ℝ} (hT : Integrable T Q) :
    Integrable (fun a => ∫ b, G.indicator (fun _ => (1 : ℝ)) (swap U (b, a))
        * (T (swap U (b, a)) - T a) ∂Q) Q ∧
      ∫ a, T a * resid Q U G a ∂Q
        = ∫ a, ∫ b, G.indicator (fun _ => (1 : ℝ)) (swap U (b, a))
            * (T (swap U (b, a)) - T a) ∂Q ∂Q := by
  set χ : Law.Config → ℝ := G.indicator (fun _ => (1 : ℝ)) with hχ
  have χm : Measurable χ := measurable_const.indicator hG
  have χb : ∀ a, ‖χ a‖ ≤ 1 := fun a => by
    rw [Real.norm_of_nonneg (ind_le _ _).1]
    exact (ind_le _ _).2
  have mp := preserving hQ hU
  have i1 : Integrable (fun a => T a * χ a) Q :=
    hT.mul_bdd χm.aestronglyMeasurable (ae_of_all _ χb)
  have i2 : Integrable (fun a => T a * share Q U G a) Q := by
    refine hT.mul_bdd (c := 1) (measurable_share hQ hU hG).aestronglyMeasurable
      (ae_of_all _ fun a => ?_)
    rw [Real.norm_of_nonneg (share_mem hQ hU hG a).1]
    exact (share_mem hQ hU hG a).2
  have j1 : Integrable (fun p => T (swap U p) * χ (swap U p)) (Q.prod Q) :=
    mp.integrable_comp_of_integrable i1
  have j2 : Integrable (fun p : Law.Config × Law.Config => T p.2 * χ (swap U p)) (Q.prod Q) :=
    (hT.comp_snd Q).mul_bdd (χm.comp mp.measurable).aestronglyMeasurable
      (ae_of_all _ fun p => χb _)
  have e : ∀ p : Law.Config × Law.Config, χ (swap U p) * (T (swap U p) - T p.2)
      = T (swap U p) * χ (swap U p) - T p.2 * χ (swap U p) := fun p => by ring
  have j : Integrable (fun p : Law.Config × Law.Config =>
      χ (swap U p) * (T (swap U p) - T p.2)) (Q.prod Q) :=
    (j1.sub j2).congr (ae_of_all _ fun p => (e p).symm)
  refine ⟨j.integral_prod_right, ?_⟩
  have l : ∫ a, T a * resid Q U G a ∂Q = ∫ a, T a * χ a ∂Q - ∫ a, T a * share Q U G a ∂Q := by
    rw [← integral_sub i1 i2]
    refine integral_congr_ae (ae_of_all _ fun a => ?_)
    unfold resid
    exact mul_sub _ _ _
  have l1 : ∫ a, T a * χ a ∂Q = ∫ p, T (swap U p) * χ (swap U p) ∂(Q.prod Q) := by
    rw [integral_split hQ hU i1, integral_prod_symm _ j1]
  have l2 : ∫ a, T a * share Q U G a ∂Q = ∫ p, T p.2 * χ (swap U p) ∂(Q.prod Q) := by
    rw [integral_prod_symm _ j2]
    refine integral_congr_ae (ae_of_all _ fun a => ?_)
    change T a * ∫ b, χ (swap U (b, a)) ∂Q = ∫ b, T a * χ (swap U (b, a)) ∂Q
    rw [integral_const_mul]
  rw [l, l1, l2, ← integral_sub j1 j2, integral_prod_symm _ (by exact j1.sub j2)]
  refine integral_congr_ae (ae_of_all _ fun a => ?_)
  refine integral_congr_ae (ae_of_all _ fun b => ?_)
  exact (e (b, a)).symm

lemma integral_resid (hQ : IsPoissonProcess Q fun V : Law.Config => V.1) (hU : MeasurableSet U)
    (hG : MeasurableSet G) : ∫ a, resid Q U G a ∂Q = 0 := by
  have h := (integral_mul_resid hQ hU hG (integrable_const (1 : ℝ))).2
  simpa using h

/-- Centred indicators of far regions are orthogonal. -/
lemma integral_resid_mul (hQ : IsPoissonProcess Q fun V : Law.Config => V.1)
    (hU : MeasurableSet U) (hG : MeasurableSet G) {f : Law.Config → ℝ} (hf : Integrable f Q)
    {B : Set ℂ} (df : Dep B f) (hB : Disjoint B U) : ∫ a, f a * resid Q U G a ∂Q = 0 := by
  rw [(integral_mul_resid hQ hU hG hf).2]
  have : ∀ a b : Law.Config, f (swap U (b, a)) - f a = 0 := fun a b => by
    rw [df.swap_out hB, sub_self]
  simp [this]

lemma dep_resid {B : Set ℂ} (dG : Dep B (· ∈ G)) (hUB : U ⊆ B) : Dep B (resid Q U G) := by
  have ind : ∀ V W : Law.Config, V.1 ∩ B = W.1 ∩ B →
      G.indicator (fun _ => (1 : ℝ)) V = G.indicator (fun _ => (1 : ℝ)) W := by
    intro V W e
    have : (V ∈ G) = (W ∈ G) := dG V W e
    classical
    simp only [indicator_apply, this]
  intro V W e
  have hs : share Q U G V = share Q U G W := by
    refine integral_congr_ae (ae_of_all _ fun b => ind _ _ ?_)
    change (b.1 ∩ U ∪ V.1 \ U) ∩ B = (b.1 ∩ U ∪ W.1 \ U) ∩ B
    have k : (V.1 \ U) ∩ B = (W.1 \ U) ∩ B := by
      rw [sdiff_eq, sdiff_eq, inter_right_comm, e, inter_right_comm]
    rw [union_inter_distrib_right, union_inter_distrib_right, k]
  rw [resid, resid, hs, ind V W e]

/-- Cauchy-Schwarz for a covariance. -/
lemma sq_integral_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {X F : α → ℝ} (hX : MemLp X 2 μ) (hF : MemLp F 2 μ) (h0 : ∫ a, F a ∂μ = 0) :
    (∫ a, X a * F a ∂μ) ^ 2 ≤ variance X μ * ∫ a, F a ^ 2 ∂μ := by
  set m := ∫ a, X a ∂μ with hm
  have hY : MemLp (fun a => X a - m) 2 μ := hX.sub (memLp_const m)
  have iF : Integrable F μ := hF.integrable one_le_two
  have iYF : Integrable (fun a => (X a - m) * F a) μ := hY.integrable_mul hF
  have iY2 : Integrable (fun a => (X a - m) ^ 2) μ := hY.integrable_sq
  have iF2 : Integrable (fun a => F a ^ 2) μ := hF.integrable_sq
  have hv : variance X μ = ∫ a, (X a - m) ^ 2 ∂μ :=
    variance_eq_integral hX.aestronglyMeasurable.aemeasurable
  have e : ∫ a, X a * F a ∂μ = ∫ a, (X a - m) * F a ∂μ := by
    have : ∫ a, X a * F a ∂μ = ∫ a, ((X a - m) * F a + m * F a) ∂μ :=
      integral_congr_ae (ae_of_all _ fun a => by ring)
    rw [this, integral_add iYF (iF.const_mul m), integral_const_mul, h0, mul_zero, add_zero]
  have q : ∀ t : ℝ, 0 ≤ (∫ a, (X a - m) ^ 2 ∂μ) * (t * t)
      + (-(2 * ∫ a, (X a - m) * F a ∂μ)) * t + ∫ a, F a ^ 2 ∂μ := by
    intro t
    have h1 : 0 ≤ ∫ a, (t * (X a - m) - F a) ^ 2 ∂μ := integral_nonneg fun a => sq_nonneg _
    have h2 : ∫ a, (t * (X a - m) - F a) ^ 2 ∂μ
        = ∫ a, (t * t * (X a - m) ^ 2 + (-(2 * t)) * ((X a - m) * F a) + F a ^ 2) ∂μ :=
      integral_congr_ae (ae_of_all _ fun a => by ring)
    have i1 : Integrable (fun a => t * t * (X a - m) ^ 2) μ := iY2.const_mul _
    have i2 : Integrable (fun a => (-(2 * t)) * ((X a - m) * F a)) μ := iYF.const_mul _
    have i12 : Integrable (fun a => t * t * (X a - m) ^ 2 + (-(2 * t)) * ((X a - m) * F a)) μ :=
      i1.add i2
    rw [h2, integral_add i12 iF2, integral_add i1 i2, integral_const_mul,
      integral_const_mul] at h1
    linarith
  have d := discrim_le_zero q
  rw [discrim] at d
  rw [e, hv]
  nlinarith

end P71
end ProximityRoutesKPZ
