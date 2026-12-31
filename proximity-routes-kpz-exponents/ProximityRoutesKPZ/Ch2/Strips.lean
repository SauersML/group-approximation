/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Mix
public import ProximityRoutesKPZ.Campbell
public import ProximityRoutesKPZ.Ch2.Deviation
public import ProximityRoutesKPZ.Ch2.EfronStein

/-!
# Chapter 2: independent strips

If the plane is cut into finitely many pieces and each piece is filled from its own independent
sample, the result is again a Poisson process. So the inequality of Efron and Stein bounds the
variance of the cost by the effect of drawing one piece anew.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal

namespace ProximityRoutesKPZ
namespace Ch2

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {ω : Ω → Set ℂ} {N : ℕ}

/-- The piece `i` of the plane is filled from the sample `x i`. -/
def strips (ω : Ω → Set ℂ) (U : Fin N → Set ℂ) (x : Fin N → Ω) : Set ℂ := ⋃ i, ω (x i) ∩ U i

lemma ncard_strips (h : IsPoissonProcess P ω) {U : Fin N → Set ℂ}
    (hd : Pairwise (Function.onFun Disjoint U)) (x : Fin N → Ω) {A : Set ℂ}
    (hA : Bornology.IsBounded A) :
    (strips ω U x ∩ A).ncard = ∑ i, (ω (x i) ∩ (A ∩ U i)).ncard := by
  have e : strips ω U x ∩ A = ⋃ i, ω (x i) ∩ (A ∩ U i) := by
    unfold strips
    rw [iUnion_inter]
    refine iUnion_congr fun i => ?_
    ext v
    simp only [mem_inter_iff]
    tauto
  rw [e, ncard_iUnion_of_finite (fun i => h.finite_inter _ (hA.subset inter_subset_left))
    (fun i j hij => (hd hij).mono (fun v hv => hv.2.2) fun v hv => hv.2.2), finsum_eq_sum_of_fintype]

/-- **Independent pieces give a Poisson process.** -/
theorem isPoisson_strips [IsProbabilityMeasure P] (h : IsPoissonProcess P ω) {U : Fin N → Set ℂ}
    (hU : ∀ i, MeasurableSet (U i)) (hd : Pairwise (Function.onFun Disjoint U))
    (hcover : ⋃ i, U i = univ) :
    IsPoissonProcess (Measure.pi fun _ : Fin N => P) (strips ω U) := by
  have count : ∀ A : Set ℂ, MeasurableSet A → Bornology.IsBounded A →
      Measurable fun x : Fin N → Ω => (strips ω U x ∩ A).ncard := by
    intro A hA hAb
    have e : (fun x : Fin N → Ω => (strips ω U x ∩ A).ncard)
        = fun x => ∑ i, (ω (x i) ∩ (A ∩ U i)).ncard := funext fun x => ncard_strips h hd x hAb
    rw [e]
    exact Finset.measurable_sum _ fun i _ => (h.measurable_count _ (hA.inter (hU i))
      (hAb.subset inter_subset_left)).comp (measurable_pi_apply i)
  refine ⟨fun x R => ?_, count, fun n A hA hAb hdA k => ?_⟩
  · have e : strips ω U x ∩ Metric.closedBall 0 R
        ⊆ ⋃ i, ω (x i) ∩ Metric.closedBall 0 R := by
      rintro v ⟨hv, hR⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 hv
      exact mem_iUnion.2 ⟨i, hi.1, hR⟩
    exact (finite_iUnion fun i => h.locallyFinite (x i) R).subset e
  rw [← h.law n A hA hAb hdA k]
  set B : Fin N × Fin n → Set ℂ := fun p => A p.2 ∩ U p.1 with hB
  have hBm : ∀ p, MeasurableSet (B p) := fun p => (hA _).inter (hU _)
  have hBb : ∀ p, Bornology.IsBounded (B p) := fun p => (hAb _).subset inter_subset_left
  have hBd : Pairwise (Function.onFun Disjoint B) := by
    intro p q hpq
    by_cases h1 : p.1 = q.1
    · have h2 : p.2 ≠ q.2 := fun e => hpq (Prod.ext h1 e)
      exact (hdA h2).mono inter_subset_left inter_subset_left
    · exact (hd h1).mono inter_subset_right inter_subset_right
  set X : (Fin N → Ω) → Fin N × Fin n → ℕ := fun x p => (ω (x p.1) ∩ B p).ncard with hX
  set Y : Ω → Fin N × Fin n → ℕ := fun a p => (ω a ∩ B p).ncard with hY
  have Xm : Measurable X := Measurable.of_eval fun p =>
    (h.measurable_count _ (hBm p) (hBb p)).comp (measurable_pi_apply p.1)
  have Ym : Measurable Y := Measurable.of_eval fun p => h.measurable_count _ (hBm p) (hBb p)
  have law : (Measure.pi fun _ : Fin N => P).map X = P.map Y := by
    refine Measure.ext_of_singleton fun m => ?_
    have eX : X ⁻¹' {m} = univ.pi fun i => (fun a (j : Fin n) => (ω a ∩ B (i, j)).ncard) ⁻¹'
        {fun j => m (i, j)} := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, mem_univ_pi, funext_iff, hX, Prod.forall]
    have hi : ∀ i, P ((fun a (j : Fin n) => (ω a ∩ B (i, j)).ncard) ⁻¹' {fun j => m (i, j)})
        = ∏ j, poissonMeasure (volume (B (i, j))).toReal.toNNReal {m (i, j)} := by
      intro i
      have h1 := h.map_counts (fun j => B (i, j)) (fun j => hBm _) (fun j => hBb _)
        (fun a b hab => hBd fun e => hab (Prod.ext_iff.1 e).2)
      have hm : Measurable fun a (j : Fin n) => (ω a ∩ B (i, j)).ncard :=
        Measurable.of_eval fun j => h.measurable_count _ (hBm _) (hBb _)
      rw [← Measure.map_apply hm (measurableSet_singleton _), h1, Measure.pi_singleton]
    rw [Measure.map_apply Xm (measurableSet_singleton _), eX, Measure.pi_pi,
      h.map_counts B hBm hBb hBd, Measure.pi_singleton, Fintype.prod_prod_type]
    exact Finset.prod_congr rfl fun i _ => hi i
  set S : Set (Fin N × Fin n → ℕ) := {t | ∀ j, ∑ i, t (i, j) = k j} with hS
  have Sm : MeasurableSet S := (to_countable S).measurableSet
  have e1 : {x : Fin N → Ω | ∀ j, (strips ω U x ∩ A j).ncard = k j} = X ⁻¹' S := by
    ext x
    exact forall_congr' fun j => by rw [ncard_strips h hd x (hAb j)]
  have e2 : {a | ∀ j, (ω a ∩ A j).ncard = k j} = Y ⁻¹' S := by
    ext a
    refine forall_congr' fun j => ?_
    have e : strips ω U (fun _ => a) = ω a := by
      unfold strips
      rw [← inter_iUnion, hcover, inter_univ]
    have := ncard_strips h hd (fun _ : Fin N => a) (hAb j)
    rw [e] at this
    rw [this]
  rw [e1, e2, ← Measure.map_apply Xm Sm, ← Measure.map_apply Ym Sm, law]

/-- The variance is at most the mean square distance to any constant. -/
lemma evariance_le_sq {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {g : α → ℝ} (hg : Measurable g) (c : ℝ) :
    evariance g μ ≤ ∫⁻ a, ENNReal.ofReal ((g a - c) ^ 2) ∂μ := by
  have hm : Measurable fun a => g a - c := hg.sub_const c
  by_cases hi : Integrable (fun a => (g a - c) ^ 2) μ
  · have h2 : MemLp (fun a => g a - c) 2 μ :=
      (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 hi
    have h3 : MemLp g 2 μ := by
      have := h2.add (memLp_const c)
      refine this.ae_eq (ae_of_all _ fun a => ?_)
      simp
    rw [evariance_le_evariance h3, ← ofReal_integral_eq_lintegral_ofReal hi
      (ae_of_all _ fun a => sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← variance_sub_const hg.aestronglyMeasurable c]
    exact variance_le_expectation_sq hm.aestronglyMeasurable
  · have : ∫⁻ a, ENNReal.ofReal ((g a - c) ^ 2) ∂μ = ⊤ := by
      by_contra h
      exact hi ((lintegral_ofReal_ne_top_iff_integrable (hm.pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun a => sq_nonneg _)).1 h)
    rw [this]
    exact le_top

/-- Drawing one variable anew is a symmetric operation. -/
lemma lintegral_update_swap [IsProbabilityMeasure P] (i : Fin N)
    {G : (Fin N → Ω) → (Fin N → Ω) → ℝ≥0∞} (hG : Measurable (uncurry G)) :
    ∫⁻ z, ∫⁻ b, G (update z i b) z ∂P ∂(Measure.pi fun _ : Fin N => P)
      = ∫⁻ z, ∫⁻ b, G z (update z i b) ∂P ∂(Measure.pi fun _ : Fin N => P) := by
  cases N with
  | zero => exact i.elim0
  | succ n =>
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Ω) i with he
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => P) i
    set ν := Measure.pi fun _ : Fin n => P with hν
    have split : ∀ F : (Fin (n + 1) → Ω) → ℝ≥0∞, Measurable F →
        ∫⁻ z, F z ∂(Measure.pi fun _ : Fin (n + 1) => P)
          = ∫⁻ r, ∫⁻ a, F (i.insertNth a r) ∂P ∂ν := by
      intro F hF
      have h1 := (hmp.symm e).lintegral_comp hF
      rw [← h1, lintegral_prod_symm (fun p => F (e.symm p))
        (hF.comp e.symm.measurable).aemeasurable]
      rfl
    have hup : Measurable fun q : (Fin (n + 1) → Ω) × Ω => update q.1 i q.2 := measurable_update'
    have m1 : Measurable fun z => ∫⁻ b, G (update z i b) z ∂P :=
      Measurable.lintegral_prod_right'
        (f := fun q : (Fin (n + 1) → Ω) × Ω => G (update q.1 i q.2) q.1)
        (hG.comp (hup.prodMk measurable_fst))
    have m2 : Measurable fun z => ∫⁻ b, G z (update z i b) ∂P :=
      Measurable.lintegral_prod_right'
        (f := fun q : (Fin (n + 1) → Ω) × Ω => G q.1 (update q.1 i q.2))
        (hG.comp (measurable_fst.prodMk hup))
    rw [split _ m1, split _ m2]
    refine lintegral_congr fun r => ?_
    simp only [Fin.update_insertNth]
    have hins : Measurable fun a : Ω => (i.insertNth a r : Fin (n + 1) → Ω) :=
      e.symm.measurable.comp (measurable_prodMk_right (y := r))
    exact lintegral_lintegral_swap
      (f := fun a b => G (i.insertNth b r) (i.insertNth a r))
      (hG.comp ((hins.comp measurable_snd).prodMk (hins.comp measurable_fst))).aemeasurable

/-- Only the increase counts, twice. -/
lemma lintegral_sq_update [IsProbabilityMeasure P] (i : Fin N) {f : (Fin N → Ω) → ℝ}
    (hf : Measurable f) :
    ∫⁻ z, ∫⁻ b, ENNReal.ofReal ((f (update z i b) - f z) ^ 2) ∂P
        ∂(Measure.pi fun _ : Fin N => P)
      = 2 * ∫⁻ z, ∫⁻ b, ENNReal.ofReal (max (f (update z i b) - f z) 0 ^ 2) ∂P
        ∂(Measure.pi fun _ : Fin N => P) := by
  set G : (Fin N → Ω) → (Fin N → Ω) → ℝ≥0∞ :=
    fun y z => ENNReal.ofReal (max (f y - f z) 0 ^ 2) with hG
  have hGm : Measurable (uncurry G) :=
    ((((hf.comp measurable_fst).sub (hf.comp measurable_snd)).max measurable_const).pow_const
      2).ennreal_ofReal
  have split : ∀ y z, ENNReal.ofReal ((f y - f z) ^ 2) = G y z + G z y := by
    intro y z
    simp only [hG]
    rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
    congr 1
    rcases le_total (f y) (f z) with h | h
    · rw [max_eq_right (sub_nonpos.2 h), max_eq_left (sub_nonneg.2 h)]; ring
    · rw [max_eq_left (sub_nonneg.2 h), max_eq_right (sub_nonpos.2 h)]; ring
  have hup : Measurable fun q : (Fin N → Ω) × Ω => update q.1 i q.2 := measurable_update'
  have m1 : Measurable fun q : (Fin N → Ω) × Ω => G (update q.1 i q.2) q.1 :=
    hGm.comp (hup.prodMk measurable_fst)
  have inner : ∀ z, ∫⁻ b, ENNReal.ofReal ((f (update z i b) - f z) ^ 2) ∂P
      = ∫⁻ b, G (update z i b) z ∂P + ∫⁻ b, G z (update z i b) ∂P := by
    intro z
    simp only [split]
    exact lintegral_add_left (m1.comp measurable_prodMk_left) _
  simp only [inner]
  rw [lintegral_add_left (Measurable.lintegral_prod_right' m1), ← lintegral_update_swap i hGm,
    two_mul]

/-- **The variance of the cost, piece by piece.** -/
theorem variance_le_strips [IsProbabilityMeasure P] (h : IsPoissonProcess P ω)
    {E : Set ℂ → ℂ → ℂ → Prop} (hE : IsNetworkRule E) {U : Fin N → Set ℂ}
    (hU : ∀ i, MeasurableSet (U i)) (hd : Pairwise (Function.onFun Disjoint U))
    (hcover : ⋃ i, U i = univ) (x y : ℂ)
    (h2 : MemLp (fun a => Rate.T E (ω a) x y) 2 P) :
    evariance (fun a => Rate.T E (ω a) x y) P
      ≤ ∑ i, ∫⁻ z, ∫⁻ b, ENNReal.ofReal
          ((Rate.T E (strips ω U (update z i b)) x y - Rate.T E (strips ω U z) x y) ^ 2) ∂P
          ∂(Measure.pi fun _ : Fin N => P) := by
  have hQ := isPoisson_strips h hU hd hcover
  have hF : Measurable fun V : Law.Config => Rate.T E V.1 x y :=
    Meas.measurable_routeDist Law.randomPoints hE x y
  set f : (Fin N → Ω) → ℝ := fun z => Rate.T E (strips ω U z) x y with hf
  have fm : Measurable f := hF.comp (Law.measurable_conf hQ)
  have gm : Measurable fun a => Rate.T E (ω a) x y := hF.comp (Law.measurable_conf h)
  have law : (Measure.pi fun _ : Fin N => P).map f = P.map fun a => Rate.T E (ω a) x y := by
    have := congrArg (Measure.map fun V : Law.Config => Rate.T E V.1 x y) (Law.map_conf_eq hQ h)
    rw [Measure.map_map hF (Law.measurable_conf hQ), Measure.map_map hF (Law.measurable_conf h)]
      at this
    exact this
  have hid : IdentDistrib f (fun a => Rate.T E (ω a) x y) (Measure.pi fun _ : Fin N => P) P :=
    ⟨fm.aemeasurable, gm.aemeasurable, law⟩
  have hev : evariance (fun a => Rate.T E (ω a) x y) P
      = evariance f (Measure.pi fun _ : Fin N => P) := by
    unfold evariance
    rw [← hid.integral_eq]
    exact ((hid.comp (u := fun t => ‖t - ∫ w, f w ∂(Measure.pi fun _ : Fin N => P)‖ₑ ^ 2)
      ((measurable_id.sub_const _).enorm.pow_const 2)).lintegral_eq).symm
  rw [hev]
  refine (efron_stein N (fun _ => Ω) (fun _ => P) f fm (hid.memLp_iff.2 h2)).trans
    (Finset.sum_le_sum fun i _ => lintegral_mono fun z => ?_)
  have um : Measurable fun b => f (update z i b) := fm.comp (measurable_update z)
  refine (evariance_le_sq um (f z)).trans_eq (lintegral_congr fun b => ?_)
  rfl

end Ch2
end ProximityRoutesKPZ
