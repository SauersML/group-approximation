/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Mix
public import ProximityRoutesKPZ.Independence
public import ProximityRoutesKPZ.Shift
public import ProximityRoutesKPZ.CutMeas

/-!
# Costs from two bands

The cost from a source computed after the points away from a horizontal band have been drawn anew.
For two disjoint bands these costs are uncorrelated, and each has the law of the cost itself.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Metric ProbabilityTheory
open ProximityRoutesKPZ.Cut

namespace ProximityRoutesKPZ
namespace Ch3

universe u

variable {E : Set ℂ → ℂ → ℂ → Prop} {n μ K : ℝ}

/-- The cost after mixing is measurable as soon as the numbers of points of the first sample
inside `U` are. -/
lemma measurable_level_mix {Ω₁ Ω₂ : Type u} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {ω₁ : Ω₁ → Set ℂ} {ω₂ : Ω₂ → Set ℂ} {U : Set ℂ} (hU : MeasurableSet U)
    (fin : ∀ (a : Ω₁) (R : ℝ), (ω₁ a ∩ closedBall 0 R).Finite)
    (count : ∀ A : Set ℂ, MeasurableSet A → Bornology.IsBounded A → A ⊆ U →
      Measurable fun a => (ω₁ a ∩ A).ncard)
    (h₂ : Meas.RandomPoints ω₂) (hE : IsNetworkRule E) (hv : Valid ⟨E, ∅, n, μ, K⟩) {x : ℂ}
    (hx : 0 ≤ x.re ∧ x.re ≤ n) :
    Measurable fun p : Ω₁ × Ω₂ =>
      level ⟨E, Law.mix U (ω₁ p.1) (ω₂ p.2), n, μ, K⟩ (rightFace n) x 0 := by
  have rp : Meas.RandomPoints fun p : Ω₁ × Ω₂ => Law.mix U (ω₁ p.1) (ω₂ p.2) := by
    have f1 : ∀ (p : Ω₁ × Ω₂) (R : ℝ),
        (Law.mix U (ω₁ p.1) (ω₂ p.2) ∩ closedBall 0 R).Finite := by
      intro p R
      refine ((fin p.1 R).union (h₂.locFin p.2 R)).subset ?_
      rintro v ⟨⟨h1, -⟩ | ⟨h1, -⟩, h2⟩
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h2⟩
    refine ⟨f1, fun A hA hAb => ?_⟩
    have e : (fun p : Ω₁ × Ω₂ => (Law.mix U (ω₁ p.1) (ω₂ p.2) ∩ A).ncard)
        = fun p => (ω₁ p.1 ∩ (A ∩ U)).ncard + (ω₂ p.2 ∩ (A \ U)).ncard := by
      funext p
      have e : Law.mix U (ω₁ p.1) (ω₂ p.2) ∩ A = ω₁ p.1 ∩ (A ∩ U) ∪ ω₂ p.2 ∩ (A \ U) := by
        ext v
        simp only [Law.mix, mem_inter_iff, mem_union, mem_sdiff]
        tauto
      rw [e]
      obtain ⟨R, hR⟩ := hAb.subset_closedBall 0
      refine ncard_union_eq (disjoint_left.2 fun v h1 h2 => h2.2.2 h1.2.2) ?_ ?_
      · exact (fin p.1 R).subset (inter_subset_inter_right _ (inter_subset_left.trans hR))
      · exact (h₂.locFin p.2 R).subset
          (inter_subset_inter_right _ (sdiff_subset.trans hR))
    rw [e]
    exact ((count _ (hA.inter hU) (hAb.subset inter_subset_left) inter_subset_right).comp
      measurable_fst).add ((h₂.count _ (hA.diff hU) (hAb.subset sdiff_subset)).comp
        measurable_snd)
  exact measurable_level (ω := fun p : Ω₁ × Ω₂ => Law.mix U (ω₁ p.1) (ω₂ p.2)) rp hE hv
    (isClosed_rightFace n) measurable_id measurable_const measurable_const fun _ => hx

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ω : Ω → Set ℂ}

/-- The measurable form of the cost is the cost, almost surely. -/
lemma ae_level (h : IsPoissonProcess P ω) (hE : IsNetworkRule E) (hv : Valid ⟨E, ∅, n, μ, K⟩)
    {x : ℂ} (hx : x.re = 0) :
    ∀ᵐ a ∂P, level ⟨E, ω a, n, μ, K⟩ (rightFace n) x 0 = toRight ⟨E, ω a, n, μ, K⟩ x := by
  filter_upwards [ae_connected h hE hv] with a conn
  have valid : Valid ⟨E, ω a, n, μ, K⟩ := ⟨hv.one_le_μ, hv.one_le_K, hv.n_nonneg⟩
  have xs : 0 ≤ x.re ∧ x.re ≤ n := ⟨hx.ge, hx.le.trans hv.n_nonneg⟩
  exact level_right valid fun y ys ye => conn x y ⟨xs, Or.inr (Or.inl hx)⟩
    ⟨ys, Or.inr (Or.inr ye)⟩

lemma aemeasurable_toRight (h : IsPoissonProcess P ω) (hE : IsNetworkRule E)
    (hv : Valid ⟨E, ∅, n, μ, K⟩) {x : ℂ} (hx : x.re = 0) :
    AEMeasurable (fun a => toRight ⟨E, ω a, n, μ, K⟩ x) P := by
  have m : Measurable fun a => level ⟨E, ω a, n, μ, K⟩ (rightFace n) x 0 :=
    measurable_level ⟨h.locallyFinite, h.measurable_count⟩ hE hv (isClosed_rightFace n)
      measurable_id measurable_const measurable_const
      fun _ => ⟨hx.ge, hx.le.trans hv.n_nonneg⟩
  exact m.aemeasurable.congr (ae_level h hE hv hx)

/-- The cost from a point of the left face has the same law for all Poisson processes and all
such points. -/
lemma lintegral_toRight_law {Ω' : Type u} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {ω' : Ω' → Set ℂ} (h : IsPoissonProcess P ω)
    (h' : IsPoissonProcess P' ω') (hE : IsNetworkRule E) (hv : Valid ⟨E, ∅, n, μ, K⟩) {x : ℂ}
    (hx : x.re = 0) (F : ℝ → ENNReal) (hF : Measurable F) :
    ∫⁻ a, F (toRight ⟨E, ω' a, n, μ, K⟩ x) ∂P'
      = ∫⁻ a, F (toRight ⟨E, ω a, n, μ, K⟩ 0) ∂P := by
  have shift := lintegral_toRight_shift h' hE hv (o := 0) (v := x) Complex.zero_re hx F hF
  rw [zero_add] at shift
  rw [shift]
  set G : Law.Config → ℝ := fun V => level ⟨E, V.1, n, μ, K⟩ (rightFace n) 0 0 with hG
  have Gm : Measurable G :=
    measurable_level (ω := fun V : Law.Config => V.1) Law.randomPoints hE hv
      (isClosed_rightFace n) measurable_id measurable_const measurable_const
      fun _ => ⟨le_rfl, hv.n_nonneg⟩
  have m : Measurable fun V => F (G V) := hF.comp Gm
  have e1 : ∫⁻ a, F (toRight ⟨E, ω' a, n, μ, K⟩ 0) ∂P' = ∫⁻ a, F (G (Law.conf h' a)) ∂P' := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_level h' hE hv Complex.zero_re] with a ha
    exact congrArg F ha.symm
  have e2 : ∫⁻ a, F (toRight ⟨E, ω a, n, μ, K⟩ 0) ∂P = ∫⁻ a, F (G (Law.conf h a)) ∂P := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_level h hE hv Complex.zero_re] with a ha
    exact congrArg F ha.symm
  rw [e1, e2, ← lintegral_map m (Law.measurable_conf h'), ← lintegral_map m
    (Law.measurable_conf h), Law.map_conf_eq h' h]

/-- The σ-algebra of the numbers of points in the bounded parts of `U`. -/
noncomputable def inSigma (ω : Ω → Set ℂ) (U : Set ℂ) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun a (A : Inside U) => (ω a ∩ A.1).ncard) inferInstance

lemma inSigma_le (h : IsPoissonProcess P ω) (U : Set ℂ) :
    inSigma ω U ≤ (inferInstance : MeasurableSpace Ω) := by
  refine measurable_iff_comap_le.1 (Measurable.of_eval fun A => ?_)
  exact h.measurable_count _ A.2.1 A.2.2.1

lemma measurable_count_inSigma (U A : Set ℂ) (hA : MeasurableSet A)
    (hAb : Bornology.IsBounded A) (hAU : A ⊆ U) :
    Measurable[inSigma ω U] fun a => (ω a ∩ A).ncard := by
  letI : MeasurableSpace Ω := inSigma ω U
  have h : Measurable fun a (B : Inside U) => (ω a ∩ B.1).ncard := comap_measurable _
  exact (measurable_pi_apply (⟨A, hA, hAb, hAU⟩ : Inside U)).comp h

lemma indep_inSigma (h : IsPoissonProcess P ω) {U V : Set ℂ} (hd : Disjoint U V) :
    Indep (inSigma ω U) (inSigma ω V) P := by
  have key := (IndepFun_iff_Indep _ _ _).1 (h.indepFun_counts U)
  refine indep_of_indep_of_le_right key ?_
  have m : @Measurable Ω (Inside V → ℕ) (inSigma ω Uᶜ) _
      (fun a (A : Inside V) => (ω a ∩ A.1).ncard) := by
    letI : MeasurableSpace Ω := inSigma ω Uᶜ
    refine Measurable.of_eval fun A => ?_
    have sub : A.1 ⊆ Uᶜ := fun z hz hzU => disjoint_left.1 hd hzU (A.2.2.2 hz)
    exact measurable_count_inSigma Uᶜ A.1 A.2.1 A.2.2.1 sub
  exact m.comap_le

lemma measurable_pair (U : Set ℂ) (c : Ω) :
    @Measurable Ω (Ω × Ω) (inSigma ω U) (@Prod.instMeasurableSpace Ω Ω (inSigma ω U) _)
      (fun a => (a, c)) := by
  refine measurable_iff_comap_le.2 ?_
  change MeasurableSpace.comap (fun a : Ω => (a, c))
    (MeasurableSpace.comap Prod.fst (inSigma ω U)
      ⊔ MeasurableSpace.comap Prod.snd (inferInstance : MeasurableSpace Ω)) ≤ inSigma ω U
  rw [MeasurableSpace.comap_sup, MeasurableSpace.comap_comp, MeasurableSpace.comap_comp]
  exact sup_le (le_of_eq MeasurableSpace.comap_id)
    (le_of_eq_of_le (MeasurableSpace.comap_const c) bot_le)

/-- **Functions of two disjoint bands, with separate fresh samples, are uncorrelated.** -/
lemma integral_mul_disjoint (h : IsPoissonProcess P ω) {U V : Set ℂ} (hd : Disjoint U V)
    {f g : Ω × Ω → ℝ}
    (mf : @Measurable (Ω × Ω) ℝ (@Prod.instMeasurableSpace Ω Ω (inSigma ω U) _) _ f)
    (mg : @Measurable (Ω × Ω) ℝ (@Prod.instMeasurableSpace Ω Ω (inSigma ω V) _) _ g)
    (mf' : Measurable f) (mg' : Measurable g)
    (int : Integrable (fun t : Ω × (Ω × Ω) => f (t.1, t.2.1) * g (t.1, t.2.2))
      (P.prod (P.prod P)))
    (if' : Integrable f (P.prod P)) (ig' : Integrable g (P.prod P)) :
    ∫ t : Ω × (Ω × Ω), f (t.1, t.2.1) * g (t.1, t.2.2) ∂(P.prod (P.prod P))
      = (∫ p, f p ∂(P.prod P)) * ∫ p, g p ∂(P.prod P) := by
  have sec : ∀ c : Ω × Ω, ∫ a, f (a, c.1) * g (a, c.2) ∂P
      = (∫ a, f (a, c.1) ∂P) * ∫ a, g (a, c.2) ∂P := by
    intro c
    have s1 : @Measurable Ω ℝ (inSigma ω U) _ fun a => f (a, c.1) :=
      mf.comp (measurable_pair U c.1)
    have s2 : @Measurable Ω ℝ (inSigma ω V) _ fun a => g (a, c.2) :=
      mg.comp (measurable_pair V c.2)
    have ind : IndepFun (fun a => f (a, c.1)) (fun a => g (a, c.2)) P := by
      rw [IndepFun_iff_Indep]
      exact indep_of_indep_of_le_right (indep_of_indep_of_le_left (indep_inSigma h hd)
        (measurable_iff_comap_le.1 s1)) (measurable_iff_comap_le.1 s2)
    exact ind.integral_fun_mul_eq_mul_integral
      (mf'.comp measurable_prodMk_right).aestronglyMeasurable
      (mg'.comp measurable_prodMk_right).aestronglyMeasurable
  rw [integral_prod_symm _ int]
  simp only [sec]
  rw [integral_prod_mul (fun c => ∫ a, f (a, c) ∂P) (fun c => ∫ a, g (a, c) ∂P),
    integral_prod_symm f if', integral_prod_symm g ig']

end Ch3
end ProximityRoutesKPZ
