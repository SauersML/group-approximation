import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# `L ^ p` of a product

Let `ν` be a finite measure on `S` and `m` a σ-finite measure on `X`, and `p < ∞`. The space
`L ^ p` of `S` with values in `L ^ p` of `X` is isometric to `L ^ p` of the product `S × X`
(`exists_product_isometry`). The isometry `Φ` satisfies `Φ F (d, x) = F d x` for almost every `d`
and almost every `x`. This is well known.

We do not say that this holds for almost every point of the product: `F d` is a class of
functions, its representative is chosen for each `d` separately, and `F d x` need not be
measurable in `(d, x)`.

`IsSliced F g` is the relation `g (d, x) = F d x` for almost every `d` and almost every `x`. It
implies that `F` and `g` have the same norm (`IsSliced.norm_eq`), and it is closed under limits
(`IsSliced.of_tendsto`). So each `F` has a partner `g`, since this is so if `F` is the indicator
of a set. The partners are all of `L ^ p` of the product, since they contain the indicators of
rectangles, hence those of all sets of finite measure (`reached_of_measurableSet`).
-/

open Filter MeasureTheory Set Topology
open scoped ENNReal symmDiff

noncomputable section

namespace GroupApproximation.Taut.Lr

/-! ### Norms -/

section Norms

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] {μ : Measure α} {p : ℝ≥0∞}

theorem eLpNorm_rpow_toReal (h0 : p ≠ 0) (ht : p ≠ ∞) (f : α → E) :
    eLpNorm f p μ ^ p.toReal = ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal h0 ht, ← ENNReal.rpow_mul,
    one_div_mul_cancel (ENNReal.toReal_pos h0 ht).ne', ENNReal.rpow_one]

theorem enorm_Lp_rpow (h0 : p ≠ 0) (ht : p ≠ ∞) (f : Lp E p μ) :
    ‖f‖ₑ ^ p.toReal = ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ :=
  (congrArg (fun c => c ^ p.toReal) (Lp.enorm_def f)).trans (eLpNorm_rpow_toReal h0 ht f)

theorem tendsto_enorm_sub_rpow {u : ℕ → E} {a : E} {q : ℝ} (hq : 0 < q)
    (h : Tendsto u atTop (𝓝 a)) : Tendsto (fun n => ‖u n - a‖ₑ ^ q) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => ‖u n - a‖ₑ ^ q) atTop (𝓝 (‖a - a‖ₑ ^ q)) :=
    ((ENNReal.continuous_rpow_const (y := q)).tendsto _).comp (h.sub_const a).enorm
  rwa [sub_self, enorm_zero, ENNReal.zero_rpow_of_pos hq] at h1

end Norms

/-! ### Slices -/

variable {S X H : Type*} [MeasurableSpace S] [MeasurableSpace X] {ν : Measure S} {m : Measure X}
  [SFinite m] [NormedAddCommGroup H] [NormedSpace ℝ H] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- `g` is the function `F` of two variables, slice by slice. -/
abbrev IsSliced (F : Lp (Lp H p m) p ν) (g : Lp H p (ν.prod m)) : Prop :=
  ∀ᵐ d ∂ν, ∀ᵐ x ∂m, g (d, x) = F d x

namespace IsSliced

variable {F F' : Lp (Lp H p m) p ν} {g g' : Lp H p (ν.prod m)}

theorem add (h : IsSliced F g) (h' : IsSliced F' g') : IsSliced (F + F') (g + g') := by
  filter_upwards [h, h', Lp.coeFn_add F F', Measure.ae_ae_of_ae_prod (Lp.coeFn_add g g')]
    with d a b c e
  have c1 : (F + F') d = F d + F' d := c
  rw [c1]
  filter_upwards [a, b, e, Lp.coeFn_add (F d) (F' d)] with x a b e f
  exact e.trans ((congrArg₂ (fun u v => u + v) a b).trans f.symm)

theorem sub (h : IsSliced F g) (h' : IsSliced F' g') : IsSliced (F - F') (g - g') := by
  filter_upwards [h, h', Lp.coeFn_sub F F', Measure.ae_ae_of_ae_prod (Lp.coeFn_sub g g')]
    with d a b c e
  have c1 : (F - F') d = F d - F' d := c
  rw [c1]
  filter_upwards [a, b, e, Lp.coeFn_sub (F d) (F' d)] with x a b e f
  exact e.trans ((congrArg₂ (fun u v => u - v) a b).trans f.symm)

theorem smul (h : IsSliced F g) (t : ℝ) : IsSliced (t • F) (t • g) := by
  filter_upwards [h, Lp.coeFn_smul t F, Measure.ae_ae_of_ae_prod (Lp.coeFn_smul t g)] with d a c e
  have c1 : (t • F) d = t • F d := c
  rw [c1]
  filter_upwards [a, e, Lp.coeFn_smul t (F d)] with x a e f
  exact e.trans ((congrArg (fun u => t • u) a).trans f.symm)

theorem norm_eq (h : IsSliced F g) (h0 : p ≠ 0) (ht : p ≠ ∞) : ‖F‖ = ‖g‖ := by
  have e : ‖F‖ₑ ^ p.toReal = ‖g‖ₑ ^ p.toReal := by
    refine (enorm_Lp_rpow h0 ht F).trans (Eq.trans ?_ (enorm_Lp_rpow h0 ht g).symm)
    refine Eq.trans (lintegral_congr_ae ?_)
      (lintegral_prod _ ((Lp.aestronglyMeasurable g).enorm.pow_const _)).symm
    filter_upwards [h] with d hd
    refine (enorm_Lp_rpow h0 ht (F d)).trans (lintegral_congr_ae ?_)
    filter_upwards [hd] with x hx
    exact congrArg (fun v => ‖v‖ₑ ^ p.toReal) hx.symm
  have e1 : ‖F‖ₑ = ‖g‖ₑ := ENNReal.rpow_left_injective (ENNReal.toReal_pos h0 ht).ne' e
  exact (toReal_enorm F).symm.trans ((congrArg ENNReal.toReal e1).trans (toReal_enorm g))

theorem unique (h : IsSliced F g) (h' : IsSliced F g') (h0 : p ≠ 0) (ht : p ≠ ∞) : g = g' := by
  have h1 := (h.sub h').norm_eq h0 ht
  rw [sub_self, norm_zero] at h1
  exact sub_eq_zero.1 (norm_eq_zero.1 h1.symm)

/-- **The relation is closed.** -/
theorem of_tendsto (h0 : p ≠ 0) (ht : p ≠ ∞) {F' : ℕ → Lp (Lp H p m) p ν}
    {g' : ℕ → Lp H p (ν.prod m)} (h : ∀ n, IsSliced (F' n) (g' n))
    (hF : Tendsto F' atTop (𝓝 F)) (hg : Tendsto g' atTop (𝓝 g)) : IsSliced F g := by
  have hq : 0 < p.toReal := ENNReal.toReal_pos h0 ht
  -- `w n d` bounds the distance of the slices at `d`, and its integral tends to zero
  obtain ⟨w, hw⟩ : ∃ w : ℕ → S → ℝ≥0∞, ∀ n d, w n d =
      ‖(F' n - F) d‖ₑ ^ p.toReal + ∫⁻ x, ‖(g' n - g) (d, x)‖ₑ ^ p.toReal ∂m :=
    ⟨_, fun _ _ => rfl⟩
  have m1 : ∀ n, AEMeasurable (fun d => ‖(F' n - F) d‖ₑ ^ p.toReal) ν := fun n =>
    (Lp.aestronglyMeasurable (F' n - F)).enorm.pow_const _
  have m2 : ∀ n, AEMeasurable (fun y => ‖(g' n - g) y‖ₑ ^ p.toReal) (ν.prod m) := fun n =>
    (Lp.aestronglyMeasurable (g' n - g)).enorm.pow_const _
  have hm : ∀ n, AEMeasurable (w n) ν := fun n => by
    rw [funext (hw n)]
    exact (m1 n).add (m2 n).lintegral_prod_right'
  have hi : ∀ n, ∫⁻ d, w n d ∂ν = ‖F' n - F‖ₑ ^ p.toReal + ‖g' n - g‖ₑ ^ p.toReal := fun n =>
    (lintegral_congr (hw n)).trans ((lintegral_add_left' (m1 n) _).trans
      (congrArg₂ (fun u v => u + v) (enorm_Lp_rpow h0 ht (F' n - F)).symm
        ((enorm_Lp_rpow h0 ht (g' n - g)).trans (lintegral_prod _ (m2 n))).symm))
  have hl : Tendsto (fun n => ∫⁻ d, w n d ∂ν) atTop (𝓝 0) := by
    have k := (tendsto_enorm_sub_rpow hq hF).add (tendsto_enorm_sub_rpow hq hg)
    rw [add_zero] at k
    exact k.congr fun n => (hi n).symm
  have hz : ∫⁻ d, ⨅ n, w n d ∂ν = 0 := nonpos_iff_eq_zero.1
    (ge_of_tendsto' hl fun n => lintegral_mono fun d => iInf_le (fun n => w n d) n)
  have b1 : ∀ᵐ d ∂ν, ⨅ n, w n d = 0 := (lintegral_eq_zero_iff' (AEMeasurable.iInf hm)).1 hz
  have b2 : ∀ᵐ d ∂ν, ∀ n, ∀ᵐ x ∂m, g' n (d, x) = F' n d x := ae_all_iff.2 h
  have b3 : ∀ᵐ d ∂ν, ∀ n, (F' n - F) d = F' n d - F d :=
    ae_all_iff.2 fun n => Lp.coeFn_sub (F' n) F
  have b4 : ∀ᵐ d ∂ν, ∀ n, ∀ᵐ x ∂m, (g' n - g) (d, x) = g' n (d, x) - g (d, x) :=
    ae_all_iff.2 fun n => Measure.ae_ae_of_ae_prod (Lp.coeFn_sub (g' n) g)
  filter_upwards [b1, b2, b3, b4] with d a1 a2 a3 a4
  have hs : ∀ f : Lp H p (ν.prod m), AEStronglyMeasurable (fun x => f (d, x)) m := fun f =>
    ((Lp.stronglyMeasurable f).comp_measurable measurable_prodMk_left).aestronglyMeasurable
  have hu : AEStronglyMeasurable (fun x => g (d, x) - F d x) m :=
    (hs g).sub (Lp.aestronglyMeasurable (F d))
  obtain ⟨c, hc⟩ : ∃ c, c = eLpNorm (fun x => g (d, x) - F d x) p m := ⟨_, rfl⟩
  have hn : ∀ n, (c / 2) ^ p.toReal ≤ w n d := fun n => by
    have k1 : eLpNorm (fun x => (F' n - F) d x) p m ≤ w n d ^ p.toReal⁻¹ := by
      refine (ENNReal.le_rpow_inv_iff hq).2 ?_
      rw [hw]
      exact (congrArg (fun c => c ^ p.toReal) (Lp.enorm_def ((F' n - F) d)).symm).trans_le
        le_self_add
    have k2 : eLpNorm (fun x => (g' n - g) (d, x)) p m ≤ w n d ^ p.toReal⁻¹ := by
      refine (ENNReal.le_rpow_inv_iff hq).2 ?_
      rw [hw, eLpNorm_rpow_toReal h0 ht]
      exact le_add_self
    have e : (fun x => g (d, x) - F d x) =ᵐ[m]
        (fun x => (F' n - F) d x) - fun x => (g' n - g) (d, x) := by
      filter_upwards [a2 n, a4 n, Lp.coeFn_sub (F' n d) (F d)] with x e1 e2 e3
      have e4 : (F' n - F) d x = F' n d x - F d x := by
        rw [a3 n]
        exact e3
      change g (d, x) - F d x = (F' n - F) d x - (g' n - g) (d, x)
      rw [e4, e2, e1, sub_sub_sub_cancel_left]
    have k3 : c ≤ w n d ^ p.toReal⁻¹ + w n d ^ p.toReal⁻¹ := by
      rw [hc, eLpNorm_congr_ae e]
      exact (eLpNorm_sub_le (Lp.aestronglyMeasurable ((F' n - F) d)) (hs (g' n - g))
        Fact.out).trans (add_le_add k1 k2)
    refine (ENNReal.le_rpow_inv_iff hq).1 (ENNReal.div_le_of_le_mul ?_)
    rwa [mul_two]
  have h5 : (c / 2) ^ p.toReal ≤ 0 := (le_iInf hn).trans_eq a1
  have h6 := (ENNReal.rpow_eq_zero_iff_of_pos hq).1 (nonpos_iff_eq_zero.1 h5)
  have h7 : c = 0 := (ENNReal.div_eq_zero_iff.1 h6).resolve_right (by simp)
  rw [hc] at h7
  filter_upwards [(eLpNorm_eq_zero_iff hu h0).1 h7] with x hx
  exact sub_eq_zero.1 hx

end IsSliced

/-! ### Each function with values in `L ^ p` has a partner -/

variable [IsFiniteMeasure ν]

theorem exists_isSliced_indicator {s : Set S} (hs : MeasurableSet s) (hν : ν s ≠ ∞)
    (c : Lp H p m) : ∃ g, IsSliced (indicatorConstLp p hs hν c) g := by
  have h2 : MemLp ((Prod.fst ⁻¹' s).indicator fun y : S × X => c y.2) p (ν.prod m) :=
    ((Lp.memLp c).comp_snd ν).indicator (measurable_fst hs)
  refine ⟨h2.toLp _, ?_⟩
  filter_upwards [Measure.ae_ae_of_ae_prod h2.coeFn_toLp,
    indicatorConstLp_coeFn (p := p) (hs := hs) (hμs := hν) (c := c)] with d a b
  by_cases hd : d ∈ s
  · have b1 : indicatorConstLp p hs hν c d = c := b.trans (indicator_of_mem hd _)
    rw [b1]
    filter_upwards [a] with x a
    have hd' : (d, x) ∈ (Prod.fst ⁻¹' s : Set (S × X)) := hd
    exact a.trans (indicator_of_mem hd' _)
  · have b1 : indicatorConstLp p hs hν c d = 0 := b.trans (indicator_of_notMem hd _)
    rw [b1]
    filter_upwards [a, Lp.coeFn_zero H p m] with x a z
    have hd' : (d, x) ∉ (Prod.fst ⁻¹' s : Set (S × X)) := hd
    exact (a.trans (indicator_of_notMem hd' _)).trans z.symm

variable [CompleteSpace H]

theorem exists_isSliced (h0 : p ≠ 0) (ht : p ≠ ∞) (F : Lp (Lp H p m) p ν) :
    ∃ g, IsSliced F g := by
  refine Lp.induction ht (motive := fun F : Lp (Lp H p m) p ν => ∃ g, IsSliced F g)
    (fun c s hs hν => ?_) ?_ ?_ F
  · rw [Lp.simpleFunc.coe_indicatorConst]
    exact exists_isSliced_indicator hs hν.ne c
  · rintro f f' _ _ - ⟨g, hg⟩ ⟨g', hg'⟩
    exact ⟨g + g', hg.add hg'⟩
  · refine IsSeqClosed.isClosed fun F' F hF' hF => ?_
    have hF1 : ∀ n, ∃ g, IsSliced (F' n) g := hF'
    choose g' hg' using hF1
    have hd : ∀ i j, dist (g' i) (g' j) = dist (F' i) (F' j) := fun i j => by
      rw [dist_eq_norm, dist_eq_norm]
      exact (((hg' i).sub (hg' j)).norm_eq h0 ht).symm
    have h1 : CauchySeq g' := Metric.cauchySeq_iff.2 fun ε hε => by
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hF.cauchySeq ε hε
      refine ⟨N, fun i hi j hj => ?_⟩
      rw [hd]
      exact hN i hi j hj
    obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete h1
    exact ⟨g, IsSliced.of_tendsto h0 ht hg' hF hg⟩

theorem exists_product_linearIsometry (h0 : p ≠ 0) (ht : p ≠ ∞) :
    ∃ Φ : Lp (Lp H p m) p ν →ₗᵢ[ℝ] Lp H p (ν.prod m), ∀ F, IsSliced F (Φ F) := by
  choose T hT using fun F : Lp (Lp H p m) p ν => exists_isSliced h0 ht F
  exact ⟨{ toFun := T
           map_add' := fun F F' => (hT (F + F')).unique ((hT F).add (hT F')) h0 ht
           map_smul' := fun t F => (hT (t • F)).unique ((hT F).smul t) h0 ht
           norm_map' := fun F => ((hT F).norm_eq h0 ht).symm }, hT⟩

/-! ### Each function on the product is a partner -/

/-- The indicator of `A`, times `v`, is in the image of `Φ`. -/
def Reached (Φ : Lp (Lp H p m) p ν →ₗᵢ[ℝ] Lp H p (ν.prod m)) (v : H) (A : Set (S × X)) : Prop :=
  ∃ F, Φ F =ᵐ[ν.prod m] A.indicator fun _ => v

variable {Φ : Lp (Lp H p m) p ν →ₗᵢ[ℝ] Lp H p (ν.prod m)} {v : H}

theorem reached_iUnion (ht : p ≠ ∞) {A : ℕ → Set (S × X)} (hA : ∀ n, MeasurableSet (A n))
    (hmono : Monotone A) (hfin : (ν.prod m) (⋃ n, A n) ≠ ∞) (h : ∀ n, Reached Φ v (A n)) :
    Reached Φ v (⋃ n, A n) := by
  have hfn : ∀ n, (ν.prod m) (A n) ≠ ∞ := fun n =>
    ne_top_of_le_ne_top hfin (measure_mono (subset_iUnion A n))
  have hU : MeasurableSet (⋃ n, A n) := MeasurableSet.iUnion hA
  have h1 : Tendsto (fun n => (ν.prod m) (A n ∆ ⋃ k, A k)) atTop (𝓝 0) := by
    have e : ∀ n, A n ∆ (⋃ k, A k) = (⋃ k, A k) \ A n := fun n => by
      rw [Set.symmDiff_def, Set.sdiff_eq_empty.2 (subset_iUnion A n), empty_union]
    have h2 : Tendsto (fun n => (ν.prod m) ((⋃ k, A k) \ A n)) atTop
        (𝓝 ((ν.prod m) (⋂ n, (⋃ k, A k) \ A n))) :=
      tendsto_measure_iInter_atTop (fun n => (hU.diff (hA n)).nullMeasurableSet)
        (fun i j hij => sdiff_subset_sdiff_right (hmono hij))
        ⟨0, ne_top_of_le_ne_top hfin (measure_mono sdiff_subset)⟩
    have h3 : ⋂ n, (⋃ k, A k) \ A n = ∅ := by rw [← sdiff_iUnion, Set.sdiff_self]
    rw [h3, measure_empty] at h2
    simp only [e]
    exact h2
  have h4 := tendsto_indicatorConstLp_set (p := p) (c := v) (hs := hU) (hμs := hfin) (ht := hA)
    (hμt := hfn) ht h1
  have h5 : ∀ n, indicatorConstLp p (hA n) (hfn n) v ∈ range Φ := fun n => by
    obtain ⟨F, hF⟩ := h n
    exact ⟨F, Lp.ext (hF.trans indicatorConstLp_coeFn.symm)⟩
  obtain ⟨F, hF⟩ := Φ.isometry.isClosedEmbedding.isClosed_range.mem_of_tendsto h4
    (Eventually.of_forall h5)
  refine ⟨F, ?_⟩
  rw [hF]
  exact indicatorConstLp_coeFn

theorem reached_prod (h0 : p ≠ 0) (ht : p ≠ ∞) (hΦ : ∀ F, IsSliced F (Φ F)) {s : Set S}
    (hs : MeasurableSet s) {t : Set X} (hm : MeasurableSet t) (hmt : m t ≠ ∞) :
    Reached Φ v (s ×ˢ t) := by
  have hf : (ν.prod m) (s ×ˢ t) ≠ ∞ := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top (measure_ne_top ν s) hmt
  have hsl : IsSliced (indicatorConstLp p hs (measure_ne_top ν s) (indicatorConstLp p hm hmt v))
      (indicatorConstLp p (hs.prod hm) hf v) := by
    filter_upwards [Measure.ae_ae_of_ae_prod
        (indicatorConstLp_coeFn (p := p) (hs := hs.prod hm) (hμs := hf) (c := v)),
      indicatorConstLp_coeFn (p := p) (hs := hs) (hμs := measure_ne_top ν s)
        (c := indicatorConstLp p hm hmt v)] with d a b
    by_cases hd : d ∈ s
    · have b1 : indicatorConstLp p hs (measure_ne_top ν s) (indicatorConstLp p hm hmt v) d =
          indicatorConstLp p hm hmt v := b.trans (indicator_of_mem hd _)
      rw [b1]
      filter_upwards [a, indicatorConstLp_coeFn (p := p) (hs := hm) (hμs := hmt) (c := v)]
        with x a c
      refine a.trans (Eq.trans ?_ c.symm)
      by_cases hx : x ∈ t
      · have hy : (d, x) ∈ s ×ˢ t := ⟨hd, hx⟩
        exact (indicator_of_mem hy fun _ => v).trans (indicator_of_mem hx fun _ => v).symm
      · have hy : (d, x) ∉ s ×ˢ t := fun h => hx h.2
        exact (indicator_of_notMem hy fun _ => v).trans (indicator_of_notMem hx fun _ => v).symm
    · have b1 : indicatorConstLp p hs (measure_ne_top ν s) (indicatorConstLp p hm hmt v) d = 0 :=
        b.trans (indicator_of_notMem hd _)
      rw [b1]
      filter_upwards [a, Lp.coeFn_zero H p m] with x a z
      have hy : (d, x) ∉ s ×ˢ t := fun h => hd h.1
      exact (a.trans (indicator_of_notMem hy _)).trans z.symm
  refine ⟨indicatorConstLp p hs (measure_ne_top ν s) (indicatorConstLp p hm hmt v), ?_⟩
  rw [(hΦ _).unique hsl h0 ht]
  exact indicatorConstLp_coeFn

theorem indicator_compl_inter_eq {α : Type*} (E T : Set α) (v : H) (y : α) :
    (Eᶜ ∩ T).indicator (fun _ => v) y =
      T.indicator (fun _ => v) y - (E ∩ T).indicator (fun _ => v) y := by
  by_cases h1 : y ∈ T <;> by_cases h2 : y ∈ E <;> simp [Set.indicator, h1, h2]

/-- All measurable sets over a set of finite measure. -/
theorem reached_inter (h0 : p ≠ 0) (ht : p ≠ ∞) (hΦ : ∀ F, IsSliced F (Φ F)) {t : Set X}
    (hm : MeasurableSet t) (hmt : m t ≠ ∞) {E : Set (S × X)} (hE : MeasurableSet E) :
    Reached Φ v (E ∩ univ ×ˢ t) := by
  obtain ⟨T, hT⟩ : ∃ T : Set (S × X), T = univ ×ˢ t := ⟨_, rfl⟩
  have hTm : MeasurableSet T := by
    rw [hT]
    exact MeasurableSet.univ.prod hm
  have hTf : (ν.prod m) T ≠ ∞ := by
    rw [hT, Measure.prod_prod]
    exact ENNReal.mul_ne_top (measure_ne_top ν _) hmt
  have hTr : Reached Φ v T := by
    rw [hT]
    exact reached_prod h0 ht hΦ MeasurableSet.univ hm hmt
  rw [← hT]
  refine MeasurableSpace.induction_on_inter (C := fun E _ => Reached Φ v (E ∩ T))
    generateFrom_prod.symm isPiSystem_prod ?_ ?_ ?_ ?_ E hE
  · change Reached Φ v (∅ ∩ T)
    rw [empty_inter]
    refine ⟨0, ?_⟩
    rw [map_zero, indicator_empty]
    exact Lp.coeFn_zero H p (ν.prod m)
  · rintro _ ⟨s, hs, t', ht', rfl⟩
    have e : s ×ˢ t' ∩ T = s ×ˢ (t' ∩ t) := by
      rw [hT, prod_inter_prod, inter_univ]
    change Reached Φ v (s ×ˢ t' ∩ T)
    rw [e]
    exact reached_prod h0 ht hΦ hs (MeasurableSet.inter ht' hm)
      (ne_top_of_le_ne_top hmt (measure_mono inter_subset_right))
  · rintro E _ ⟨F, hF⟩
    obtain ⟨F₁, hF₁⟩ := hTr
    refine ⟨F₁ - F, ?_⟩
    rw [map_sub]
    filter_upwards [Lp.coeFn_sub (Φ F₁) (Φ F), hF₁, hF] with y a b c
    refine a.trans ((congrArg₂ (fun u w => u - w) b c).trans ?_)
    exact (indicator_compl_inter_eq E T v y).symm
  · intro f hfd hfm hf
    obtain ⟨B, hB⟩ : ∃ B : ℕ → Set (S × X), ∀ n y, y ∈ B n ↔ ∃ i, i < n ∧ y ∈ f i :=
      ⟨fun n => {y | ∃ i, i < n ∧ y ∈ f i}, fun _ _ => Iff.rfl⟩
    have hB0 : B 0 = ∅ := eq_empty_of_forall_notMem fun y hy => by
      obtain ⟨i, hi, -⟩ := (hB 0 y).1 hy
      exact Nat.not_lt_zero i hi
    have hBs : ∀ n, B (n + 1) = B n ∪ f n := fun n => by
      ext y
      rw [mem_union, hB, hB]
      constructor
      · rintro ⟨i, hi, hy⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
        · exact Or.inl ⟨i, h, hy⟩
        · exact Or.inr hy
      · rintro (⟨i, hi, hy⟩ | hy)
        · exact ⟨i, hi.trans n.lt_succ_self, hy⟩
        · exact ⟨n, n.lt_succ_self, hy⟩
    have hBm : ∀ n, MeasurableSet (B n) := fun n => by
      induction n with
      | zero =>
        rw [hB0]
        exact MeasurableSet.empty
      | succ n ih =>
        rw [hBs]
        exact ih.union (hfm n)
    have hBr : ∀ n, Reached Φ v (B n ∩ T) := fun n => by
      induction n with
      | zero =>
        rw [hB0, empty_inter]
        refine ⟨0, ?_⟩
        rw [map_zero, indicator_empty]
        exact Lp.coeFn_zero H p (ν.prod m)
      | succ n ih =>
        obtain ⟨F, hF⟩ := ih
        obtain ⟨F₁, hF₁⟩ := hf n
        have hd : Disjoint (B n ∩ T) (f n ∩ T) := disjoint_left.2 fun y hy hy' => by
          obtain ⟨i, hi, hyi⟩ := (hB n y).1 hy.1
          have h1 : Disjoint (f i) (f n) := hfd hi.ne
          exact disjoint_left.1 h1 hyi hy'.1
        refine ⟨F + F₁, ?_⟩
        rw [hBs, union_inter_distrib_right, indicator_union_of_disjoint hd, map_add]
        filter_upwards [Lp.coeFn_add (Φ F) (Φ F₁), hF, hF₁] with y a b c
        exact a.trans (congrArg₂ (fun u w => u + w) b c)
    have hU : (⋃ i, f i) ∩ T = ⋃ n, B n ∩ T := by
      rw [← iUnion_inter]
      congr 1
      ext y
      rw [mem_iUnion, mem_iUnion]
      constructor
      · rintro ⟨i, hy⟩
        exact ⟨i + 1, (hB _ y).2 ⟨i, i.lt_succ_self, hy⟩⟩
      · rintro ⟨n, hy⟩
        obtain ⟨i, -, hyi⟩ := (hB n y).1 hy
        exact ⟨i, hyi⟩
    change Reached Φ v ((⋃ i, f i) ∩ T)
    rw [hU]
    refine reached_iUnion ht (fun n => (hBm n).inter hTm) (fun i j hij y hy => ⟨?_, hy.2⟩) ?_ hBr
    · obtain ⟨k, hk, hyk⟩ := (hB i y).1 hy.1
      exact (hB j y).2 ⟨k, hk.trans_le hij, hyk⟩
    · rw [← hU]
      exact ne_top_of_le_ne_top hTf (measure_mono inter_subset_right)

/-- All sets of finite measure. -/
theorem reached_of_measurableSet [SigmaFinite m] (h0 : p ≠ 0) (ht : p ≠ ∞)
    (hΦ : ∀ F, IsSliced F (Φ F)) {E : Set (S × X)} (hE : MeasurableSet E)
    (hf : (ν.prod m) E ≠ ∞) : Reached Φ v E := by
  obtain ⟨A, hA⟩ : ∃ A : ℕ → Set (S × X), ∀ n, A n = E ∩ univ ×ˢ spanningSets m n :=
    ⟨_, fun _ => rfl⟩
  have e : ⋃ n, A n = E := by
    simp only [hA]
    rw [← inter_iUnion, ← prod_iUnion, iUnion_spanningSets, univ_prod_univ, inter_univ]
  have h : Reached Φ v (⋃ n, A n) := by
    refine reached_iUnion ht (fun n => ?_) (fun i j hij => ?_) (by rwa [e]) fun n => ?_
    · rw [hA]
      exact hE.inter (MeasurableSet.univ.prod (measurableSet_spanningSets m n))
    · rw [hA, hA]
      exact inter_subset_inter_right E (prod_mono_right (monotone_spanningSets m hij))
    · rw [hA]
      exact reached_inter h0 ht hΦ (measurableSet_spanningSets m n)
        (measure_spanningSets_lt_top m n).ne hE
  rwa [e] at h

/-- **`L ^ p` of a product.** The functions in `L ^ p` of `S` with values in `L ^ p` of `X` are the
functions in `L ^ p` of `S × X`. -/
theorem exists_product_isometry [SigmaFinite m] (ht : p ≠ ∞) :
    ∃ Φ : Lp (Lp H p m) p ν ≃ₗᵢ[ℝ] Lp H p (ν.prod m),
      ∀ F, ∀ᵐ d ∂ν, ∀ᵐ x ∂m, Φ F (d, x) = F d x := by
  have h0 : p ≠ 0 := (one_pos.trans_le (Fact.out : 1 ≤ p)).ne'
  obtain ⟨Φ, hΦ⟩ := exists_product_linearIsometry (ν := ν) (m := m) (H := H) h0 ht
  have hs : Function.Surjective Φ := fun g => by
    refine Lp.induction ht (motive := fun g : Lp H p (ν.prod m) => g ∈ range Φ)
      (fun v E hE hf => ?_) ?_ Φ.isometry.isClosedEmbedding.isClosed_range g
    · rw [Lp.simpleFunc.coe_indicatorConst]
      obtain ⟨F, hF⟩ := reached_of_measurableSet (v := v) h0 ht hΦ hE hf.ne
      exact ⟨F, Lp.ext (hF.trans indicatorConstLp_coeFn.symm)⟩
    · rintro f f' _ _ - ⟨F, hF⟩ ⟨F', hF'⟩
      refine ⟨F + F', ?_⟩
      rw [map_add, hF, hF']
  refine ⟨LinearIsometryEquiv.ofSurjective Φ hs, fun F => ?_⟩
  rw [LinearIsometryEquiv.coe_ofSurjective]
  exact hΦ F

end GroupApproximation.Taut.Lr
