/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import RankOneMERigidity.Whitney.Estimates

/-!
# Estimates for families of forms in square mean

The homotopy of a family of forms is square integrable on the translates of a compact set as soon
as the family is, uniformly on the translates of a larger compact set.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

@[expose] public section

open ContinuousAlternatingMap MeasureTheory Finset
open scoped ContDiff Topology Pointwise ENNReal NNReal

namespace RankOneMERigidity.Lib.Whitney

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem continuous_curry {q : ℕ} (w : E) :
    Continuous fun a : E [⋀^Fin (q + 1)]→L[ℝ] ℂ => a.curryLeft w := by
  refine AddMonoidHomClass.continuous_of_bound
    (AddMonoidHom.mk' (fun a : E [⋀^Fin (q + 1)]→L[ℝ] ℂ => a.curryLeft w) fun a b => by
      ext v; rfl) ‖w‖ fun a => ?_
  refine (a.curryLeft.le_opNorm w).trans_eq ?_
  rw [norm_curryLeft]
  exact mul_comm _ _

theorem continuous_compCLM {n : ℕ} (A : E →L[ℝ] E) :
    Continuous fun a : E [⋀^Fin n]→L[ℝ] ℂ => a.compContinuousLinearMap A := by
  refine AddMonoidHomClass.continuous_of_bound
    (AddMonoidHom.mk' (fun a : E [⋀^Fin n]→L[ℝ] ℂ => a.compContinuousLinearMap A) fun a b => by
      ext v; rfl) (‖A‖ ^ n) fun a => ?_
  refine (norm_compContinuousLinearMap_le _ _).trans_eq ?_
  rw [Fintype.card_fin, mul_comm]

theorem sq_lintegral_le {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {f : α → ℝ≥0∞} (hf : AEMeasurable f μ) : (∫⁻ x, f x ∂μ) ^ 2 ≤ ∫⁻ x, f x ^ 2 ∂μ := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ (p := 2) (q := 2)
    Real.HolderConjugate.two_two hf (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, measure_univ] at h
  refine (pow_le_pow_left' h 2).trans_eq ?_
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- A transformation of forms which is bounded in square mean, for families. -/
structure MTame (s : ℕ) (T : Graded E → Graded E) : Prop where
  smooth : ∀ b, Smooth b → Smooth (T b)
  meas : ∀ {ι : Type} [MeasurableSpace ι] (b : ι → Graded E), (∀ i, Smooth (b i)) →
    (∀ n y, StronglyMeasurable fun i => b i n y) → ∀ n y, StronglyMeasurable fun i => T (b i) n y
  bound : ∀ (n : ℕ) (A : Set E), IsCompact A → ∃ B : Set E, IsCompact B ∧ ∃ C : ℝ≥0,
    ∀ {ι : Type} [MeasurableSpace ι] (ν : Measure ι) [SFinite ν] (b : ι → Graded E),
      (∀ i, Smooth (b i)) → (∀ n y, StronglyMeasurable fun i => b i n y) → ∀ M : ℝ≥0∞,
      (∀ w ∈ B, ∫⁻ i, ‖b i (n + s) w‖ₑ ^ 2 ∂ν ≤ M) →
      ∀ z ∈ A, ∫⁻ i, ‖T (b i) n z‖ₑ ^ 2 ∂ν ≤ C * M

theorem mtame_id : MTame 0 (id : Graded E → Graded E) :=
  ⟨fun _ h => h, fun _ _ h => h, fun _ A hA => ⟨A, hA, 1, fun _ _ _ _ _ M h z hz => by
    rw [ENNReal.coe_one, one_mul]
    exact h z hz⟩⟩

theorem MTame.comp {s t : ℕ} {T U : Graded E → Graded E} (hT : MTame s T) (hU : MTame t U) :
    MTame (s + t) (T ∘ U) := by
  refine ⟨fun b hb => hT.smooth _ (hU.smooth b hb), fun b hb hm => hT.meas _
    (fun i => hU.smooth _ (hb i)) (hU.meas b hb hm), fun n A hA => ?_⟩
  obtain ⟨B, hB, C, h⟩ := hT.bound n A hA
  obtain ⟨B', hB', C', h'⟩ := hU.bound (n + s) B hB
  refine ⟨B', hB', C * C', fun ν _ b hb hm M hM z hz => ?_⟩
  rw [ENNReal.coe_mul, mul_assoc]
  refine h ν (fun i => U (b i)) (fun i => hU.smooth _ (hb i)) (hU.meas b hb hm) (C' * M)
    (fun w hw => h' ν b hb hm M (fun y hy => ?_) w hw) z hz
  rw [Nat.add_assoc]
  exact hM y hy

theorem mtame_K (g : Diffeo E) : MTame 1 (K g) := by
  have val : ∀ (b : Graded E) (n : ℕ) (z : E), K g b n z =
      (cone0 (pullF g.toFun (b (n + 1))) (g.inv z)).compContinuousLinearMap
        (fderiv ℝ g.inv z) := fun _ _ _ => rfl
  refine ⟨fun b hb => hb.K g, fun {ι} _ b hb hm n z => ?_, fun n A hA => ?_⟩
  · simp only [val]
    refine (continuous_compCLM _).comp_stronglyMeasurable ?_
    unfold cone0
    simp only [intervalIntegral.integral_of_le zero_le_one]
    set w := g.inv z
    have h : StronglyMeasurable (Function.uncurry fun (t : ℝ) (i : ι) =>
        t ^ n • (pullF g.toFun (b i (n + 1)) (t • w)).curryLeft w) := by
      refine stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
        (fun i => ?_) fun t => ?_
      · have h1 : Continuous (pullF g.toFun (b i (n + 1))) :=
          (contDiff_pullF g.smooth (hb i (n + 1))).continuous
        exact (continuous_pow n).smul
          ((continuous_curry w).comp (h1.comp (continuous_id.smul continuous_const)))
      · exact ((continuous_curry w).comp_stronglyMeasurable
          ((continuous_compCLM (n := n + 1) (fderiv ℝ g.toFun (t • w))).comp_stronglyMeasurable
          (hm (n + 1) (g.toFun (t • w))))).const_smul (t ^ n : ℝ)
    exact h.integral_prod_left'
  · set A₁ : Set E := g.inv '' A with hA₁
    have hA₁c : IsCompact A₁ := hA.image g.smooth_inv.continuous
    set A₂ : Set E := (fun p : ℝ × E => p.1 • p.2) '' (Set.Icc (0 : ℝ) 1 ×ˢ A₁) with hA₂
    have hA₂c : IsCompact A₂ := (isCompact_Icc.prod hA₁c).image continuous_smul
    obtain ⟨R, hR⟩ := hA₁c.exists_bound_of_continuousOn continuousOn_id
    obtain ⟨c₁, hc₁, h₁⟩ := exists_bound_fderiv g.smooth_inv hA
    obtain ⟨c₂, hc₂, h₂⟩ := exists_bound_fderiv g.smooth hA₂c
    set c : ℝ := max R 0 * c₂ ^ (n + 1) * c₁ ^ n with hc
    refine ⟨g.toFun '' A₂, hA₂c.image g.smooth.continuous, (Real.toNNReal c) ^ 2,
      fun {ι} _ ν _ b hb hm M hM z hz => ?_⟩
    set w := g.inv z with hw
    have hwA : w ∈ A₁ := Set.mem_image_of_mem _ hz
    have hstar : ∀ t ∈ Set.Icc (0 : ℝ) 1, t • w ∈ A₂ := fun t ht =>
      ⟨(t, w), ⟨ht, hwA⟩, rfl⟩
    set ρ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1) with hρ
    haveI : IsProbabilityMeasure ρ := ⟨by
      rw [hρ, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one]⟩
    set f : ℝ → ι → ℝ≥0∞ := fun t i => ‖b i (n + 1) (g.toFun (t • w))‖ₑ with hf
    have fm : Measurable (Function.uncurry f) := by
      have h : StronglyMeasurable (Function.uncurry fun (t : ℝ) (i : ι) =>
          b i (n + 1) (g.toFun (t • w))) :=
        stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
          (fun i => (hb i (n + 1)).continuous.comp
            (g.smooth.continuous.comp (continuous_id.smul continuous_const)))
          fun t => hm _ _
      exact h.enorm
    have pt : ∀ i, ‖K g (b i) n z‖ₑ ≤ ENNReal.ofReal c * ∫⁻ t, f t i ∂ρ := by
      intro i
      have hcone : ‖cone0 (pullF g.toFun (b i (n + 1))) w‖ₑ ≤
          ENNReal.ofReal (max R 0 * c₂ ^ (n + 1)) * ∫⁻ t, f t i ∂ρ := by
        unfold cone0
        rw [intervalIntegral.integral_of_le zero_le_one]
        refine (enorm_integral_le_lintegral_enorm _).trans ?_
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_mono' measurableSet_Ioc fun t ht => ?_
        have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
        simp only [hf]
        rw [← ofReal_norm, ← ofReal_norm (b i (n + 1) (g.toFun (t • w))), ← ENNReal.ofReal_mul (mul_nonneg
          (le_max_right _ _) (pow_nonneg hc₂ _))]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [norm_smul, Real.norm_eq_abs, abs_pow, abs_of_nonneg ht.1.le]
        refine (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ ht.1.le ht.2)).trans ?_
        refine ((pullF g.toFun (b i (n + 1)) (t • w)).curryLeft.le_opNorm w).trans ?_
        rw [norm_curryLeft]
        have h3 : ‖pullF g.toFun (b i (n + 1)) (t • w)‖ ≤
            ‖b i (n + 1) (g.toFun (t • w))‖ * c₂ ^ (n + 1) :=
          (norm_pullF_le _ _ _).trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) (h₂ _ (hstar t ht')) _) (norm_nonneg _))
        refine (mul_le_mul h3 ((show ‖w‖ ≤ R from hR w hwA).trans (le_max_left R 0)) (norm_nonneg _)
          (mul_nonneg (norm_nonneg _) (pow_nonneg hc₂ _))).trans_eq ?_
        ring
      have h4 : ‖K g (b i) n z‖ₑ ≤
          ‖cone0 (pullF g.toFun (b i (n + 1))) w‖ₑ * ENNReal.ofReal (c₁ ^ n) := by
        rw [val, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ((norm_compContinuousLinearMap_le _ _).trans ?_)
        rw [Fintype.card_fin]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (h₁ z hz) _)
          (norm_nonneg _)
      refine h4.trans ((mul_le_mul_left hcone _).trans_eq ?_)
      rw [hc, ENNReal.ofReal_mul (p := max R 0 * c₂ ^ (n + 1))
        (mul_nonneg (le_max_right _ _) (pow_nonneg hc₂ _))]
      ring
    have sq : ∀ i, ‖K g (b i) n z‖ₑ ^ 2 ≤ ENNReal.ofReal c ^ 2 * ∫⁻ t, f t i ^ 2 ∂ρ := by
      intro i
      refine (pow_le_pow_left' (pt i) 2).trans ?_
      rw [mul_pow]
      exact mul_le_mul_right (sq_lintegral_le ρ
        (fm.comp (measurable_id.prodMk measurable_const)).aemeasurable) _
    refine (lintegral_mono sq).trans ?_
    have top : ENNReal.ofReal c ^ 2 ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
    rw [lintegral_const_mul' _ _ top]
    have e : ((Real.toNNReal c ^ 2 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal c ^ 2 := by
      rw [ENNReal.coe_pow]
      rfl
    rw [e]
    refine mul_le_mul_right ?_ _
    have f2 : Measurable (Function.uncurry fun (i : ι) (t : ℝ) => f t i ^ 2) :=
      (fm.comp measurable_swap).pow_const 2
    rw [lintegral_lintegral_swap f2.aemeasurable]
    calc ∫⁻ t, ∫⁻ i, f t i ^ 2 ∂ν ∂ρ ≤ ∫⁻ _ : ℝ, M ∂ρ := by
          refine setLIntegral_mono' measurableSet_Ioc fun t ht => ?_
          exact hM _ (Set.mem_image_of_mem _ (hstar t ⟨ht.1.le, ht.2⟩))
      _ = M := by rw [lintegral_const, measure_univ, mul_one]

variable {ι : Type*} (g : ι → Diffeo E)

theorem mtame_P (l : List ι) : MTame l.length (P g l) := by
  induction l with
  | nil => exact mtame_id
  | cons i l ih =>
    have h := (mtame_K (g i)).comp ih
    rw [List.length_cons, Nat.add_comm]
    exact h

namespace Frame

variable {Γ : Type} [Group Γ] [MulAction Γ E] [Countable Γ] {c : Cover Γ E} (F : Frame c)

theorem stronglyMeasurable_countable {β γ α : Type*} [Countable β] [MeasurableSpace β]
    [MeasurableSingletonClass β] [MeasurableSpace γ] [TopologicalSpace α]
    [TopologicalSpace.PseudoMetrizableSpace α] {f : β → γ → α}
    (h : ∀ b, StronglyMeasurable (f b)) : StronglyMeasurable fun p : β × γ => f p.1 p.2 := by
  letI : TopologicalSpace β := ⊥
  haveI : DiscreteTopology β := ⟨rfl⟩
  exact stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
    (fun _ => continuous_of_discreteTopology) h

/-- **The integrals of a family over the translates of a simplex in square mean.** -/
theorem exists_integrals_mean (k : ℕ) (x : Fin (k + 2) → Γ) :
    ∃ B : Set E, IsCompact B ∧ ∃ C : ℝ≥0, ∀ {ι : Type} [MeasurableSpace ι] (ν : Measure ι)
      [SFinite ν] (a : ι → Graded E), (∀ i, Smooth (a i)) →
      (∀ n y, StronglyMeasurable fun i => a i n y) → ∀ M : ℝ≥0∞,
      (∀ w ∈ B, ∫⁻ i, ∑' g : Γ, ‖F.nz (a i) (k + 1) (g • w)‖ₑ ^ 2 ∂ν ≤ M) →
      ∫⁻ i, ∑' g : Γ, ‖c.integrals (a i) (k + 1) (fun l => g * x l)‖ₑ ^ 2 ∂ν ≤ C * M := by
  classical
  have tame : MTame (k + 1) (P c.diffeo (List.ofFn (Fin.tail x))) := by
    have h := mtame_P c.diffeo (List.ofFn (Fin.tail x))
    rwa [List.length_ofFn] at h
  set z : E := x 0 • (0 : E) with hz
  obtain ⟨B, hB, C, hC⟩ := tame.bound 0 {z} isCompact_singleton
  obtain ⟨d, hd⟩ := hB.exists_bound_of_continuousOn F.cont.continuousOn
  set d₁ := max d 0 with hd₁
  have d₁0 : 0 ≤ d₁ := le_max_right _ _
  refine ⟨B, hB, C * Real.toNNReal (d₁ ^ (k + 1)) ^ 2,
    fun {ι} _ ν _ a ha hm M hM => ?_⟩
  letI : MeasurableSpace Γ := ⊤
  set b : Γ × ι → Graded E := fun p => pullG (fun w : E => p.1 • w) (a p.2) with hb
  have bs : ∀ p, Smooth (b p) := fun p => smooth_pullG (c.smooth p.1) (ha p.2)
  have bm : ∀ n y, StronglyMeasurable fun p => b p n y := by
    intro n y
    refine stronglyMeasurable_countable (f := fun (g : Γ) (i : ι) =>
      pullG (fun w : E => g • w) (a i) n y) fun g => ?_
    exact (continuous_compCLM _).comp_stronglyMeasurable (hm _ _)
  set ν' : Measure (Γ × ι) := Measure.count.prod ν with hν'
  have split : ∀ f : Γ × ι → ℝ≥0∞, Measurable f →
      ∫⁻ p, f p ∂ν' = ∫⁻ i, ∑' g : Γ, f (g, i) ∂ν := by
    intro f hf
    rw [hν', lintegral_prod_symm f hf.aemeasurable]
    exact lintegral_congr fun i => lintegral_count _
  have inB : ∀ w ∈ B, ∫⁻ p, ‖b p (0 + (k + 1)) w‖ₑ ^ 2 ∂ν' ≤
      ENNReal.ofReal (d₁ ^ (k + 1)) ^ 2 * M := by
    intro w hw
    have e : 0 + (k + 1) = k + 1 := Nat.zero_add _
    rw [e]
    have le : ∀ p : Γ × ι, ‖b p (k + 1) w‖ₑ ^ 2 ≤
        ENNReal.ofReal (d₁ ^ (k + 1)) ^ 2 * ‖F.nz (a p.2) (k + 1) (p.1 • w)‖ₑ ^ 2 := by
      intro p
      rw [← mul_pow]
      refine pow_le_pow_left' ?_ 2
      rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (pow_nonneg d₁0 _)]
      refine ENNReal.ofReal_le_ofReal ((F.norm_le_nz _ _ _).trans ?_)
      rw [mul_comm (d₁ ^ (k + 1))]
      exact mul_le_mul (F.norm_nz_pull_le p.1 (a p.2) _ w)
        (pow_le_pow_left₀ (norm_nonneg _) ((hd w hw).trans (le_max_left _ _)) _)
        (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)
    refine (lintegral_mono le).trans ?_
    rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
    refine mul_le_mul_right ?_ _
    have nm : Measurable fun p : Γ × ι => ‖F.nz (a p.2) (k + 1) (p.1 • w)‖ₑ ^ 2 := by
      refine (StronglyMeasurable.enorm ?_).pow_const 2
      refine stronglyMeasurable_countable
        (f := fun (g : Γ) (i : ι) => F.nz (a i) (k + 1) (g • w)) fun g => ?_
      exact (continuous_compCLM _).comp_stronglyMeasurable (hm _ _)
    rw [split _ nm]
    exact hM w hw
  have pt : ∀ (g : Γ) (i : ι), ‖c.integrals (a i) (k + 1) (fun l => g * x l)‖ₑ ≤
      ‖P c.diffeo (List.ofFn (Fin.tail x)) (b (g, i)) 0 z‖ₑ := by
    intro g i
    have et : Fin.tail (fun l => g * x l) = fun l => g * Fin.tail x l := rfl
    have e : c.integrals (a i) (k + 1) (fun l => g * x l) =
        P c.diffeo (List.ofFn (Fin.tail x)) (b (g, i)) 0 z 0 := by
      unfold Cover.integrals
      rw [et, cones_smul]
      change (c.cones (b (g, i)) (k + 1) (Fin.tail x) 0 (g⁻¹ • ((g * x 0) • (0 : E))))
        (fun j => fderiv ℝ (fun w : E => g⁻¹ • w) ((g * x 0) • (0 : E)) ((0 : Fin 0 → E) j)) = _
      rw [mul_smul, inv_smul_smul]
      exact congrArg _ (Subsingleton.elim _ _)
    rw [e, ← ofReal_norm, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal
      (((P c.diffeo (List.ofFn (Fin.tail x)) (b (g, i)) 0 z).le_opNorm 0).trans_eq ?_)
    rw [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  have um : Measurable fun p : Γ × ι =>
      ‖P c.diffeo (List.ofFn (Fin.tail x)) (b p) 0 z‖ₑ ^ 2 :=
    (tame.meas b bs bm _ _).enorm.pow_const 2
  refine (lintegral_mono fun i => ENNReal.tsum_le_tsum fun g =>
    pow_le_pow_left' (pt g i) 2).trans ?_
  rw [← split _ um]
  refine (hC ν' b bs bm _ inB z rfl).trans_eq ?_
  rw [ENNReal.coe_mul, ENNReal.coe_pow, mul_assoc]
  rfl

/-- **The homotopy of a family in square mean.** -/
theorem exists_homo_mean (k : ℕ) {D : Set E} (hD : IsCompact D) :
    ∃ B : Set E, IsCompact B ∧ ∃ C : ℝ≥0, ∀ {ι : Type} [MeasurableSpace ι] (ν : Measure ι)
      [SFinite ν] (a : ι → Graded E), (∀ i, Smooth (a i)) →
      (∀ n y, StronglyMeasurable fun i => a i n y) → ∀ M : ℝ≥0∞,
      (∀ w ∈ B, ∫⁻ i, ∑' g : Γ, ‖F.nz (a i) (k + 1) (g • w)‖ₑ ^ 2 ∂ν ≤ M) →
      ∀ z ∈ D, ∫⁻ i, ∑' g : Γ, ‖F.nz (c.homo (k + 1) (a i)) k (g • z)‖ₑ ^ 2 ∂ν ≤ C * M := by
  classical
  have hA : IsCompact (Metric.cthickening 1 D) := hD.cthickening
  obtain ⟨C₀, hC₀, hdφ⟩ := F.exists_dφ_bound
  -- the indices: a number of vertices and vertices near `D`
  let J := Σ m : Fin (k + 1), (Fin (m.1 + 1) → c.near _ hA)
  have hk : ∀ j : J, k - j.1.1 + j.1.1 = k := fun j => by
    have := j.1.2
    omega
  have tame : ∀ j : J, MTame (j.1.1 + 1) (P c.diffeo (List.ofFn fun i => (j.2 i).1)) := by
    intro j
    have h := mtame_P c.diffeo (List.ofFn fun i => (j.2 i).1)
    rwa [List.length_ofFn] at h
  choose B hB C hC using fun j : J => (tame j).bound (k - j.1.1) D hD
  have hd₁ : ∀ j : J, ∃ d : ℝ, 0 ≤ d ∧ ∀ w ∈ B j, ‖(F.L w : E →L[ℝ] E)‖ ≤ d := fun j => by
    obtain ⟨d, hd⟩ := (hB j).exists_bound_of_continuousOn F.cont.continuousOn
    exact ⟨max d 0, le_max_right _ _, fun w hw => by
      have h := hd w hw
      exact h.trans (le_max_left _ _)⟩
  choose d₁ d₁0 hd₁ using hd₁
  obtain ⟨d₂, hd₂⟩ := hD.exists_bound_of_continuousOn F.cont_symm.continuousOn
  set d := max d₂ 0 with hd
  have d0 : 0 ≤ d := le_max_right _ _
  -- constants of the single terms
  set co : J → ℝ := fun j => |sgn j.1.1| *
    ((((k - j.1.1 + j.1.1).factorial : ℝ) * C₀ ^ j.1.1) * d ^ (k - j.1.1)) with hco
  have co0 : ∀ j, 0 ≤ co j := fun j => by positivity
  set cst : ℝ≥0 := ∑ j : J, (Fintype.card J : ℝ≥0) * Real.toNNReal (co j) ^ 2 *
    (C j * Real.toNNReal (d₁ j ^ (k + 1)) ^ 2) with hcst
  refine ⟨⋃ j, B j, isCompact_iUnion hB, cst, fun {ι} _ ν _ a ha hm M hM z hz => ?_⟩
  letI : MeasurableSpace Γ := ⊤
  set b : Γ × ι → Graded E := fun p => pullG (fun w : E => p.1 • w) (a p.2) with hb
  have bs : ∀ p, Smooth (b p) := fun p => smooth_pullG (c.smooth p.1) (ha p.2)
  have bm : ∀ n y, StronglyMeasurable fun p => b p n y := by
    intro n y
    refine stronglyMeasurable_countable (f := fun (g : Γ) (i : ι) =>
      pullG (fun w : E => g • w) (a i) n y) fun g => ?_
    exact (continuous_compCLM _).comp_stronglyMeasurable (hm _ _)
  set ν' : Measure (Γ × ι) := Measure.count.prod ν with hν'
  have split : ∀ f : Γ × ι → ℝ≥0∞, Measurable f →
      ∫⁻ p, f p ∂ν' = ∫⁻ i, ∑' g : Γ, f (g, i) ∂ν := by
    intro f hf
    rw [hν', lintegral_prod_symm f hf.aemeasurable]
    exact lintegral_congr fun i => lintegral_count _
  -- the pointwise bound
  set u : J → Γ × ι → ℝ≥0∞ := fun j p =>
    ‖P c.diffeo (List.ofFn fun i => (j.2 i).1) (b p) (k - j.1.1) z‖ₑ with hu
  have um : ∀ j, Measurable (u j) := fun j => ((tame j).meas b bs bm _ _).enorm
  have real : ∀ (g : Γ) (i : ι), ‖F.nz (c.homo (k + 1) (a i)) k (g • z)‖ ≤
      ∑ j : J, co j * ‖P c.diffeo (List.ofFn fun l => (j.2 l).1) (b (g, i)) (k - j.1.1) z‖ := by
    intro g i
    have e : F.nz (c.homo (k + 1) (a i)) k (g • z) =
        ∑ m : Fin (k + 1), sgn m.1 • F.nz (c.glob m.1 (c.cones (a i) (m.1 + 1))) k (g • z) := by
      rw [Fin.sum_univ_eq_sum_range
        (fun m => sgn m • F.nz (c.glob m (c.cones (a i) (m + 1))) k (g • z))]
      unfold nz Cover.homo
      ext v
      simp only [compContinuousLinearMap_apply, ContinuousAlternatingMap.sum_apply,
        ContinuousAlternatingMap.smul_apply]
    rw [e, Fintype.sum_sigma]
    refine (norm_sum_le _ _).trans (sum_le_sum fun m _ => ?_)
    obtain ⟨n, hn⟩ : ∃ n, k = n + m.1 := ⟨k - m.1, by have := m.2; omega⟩
    have hkm : k - m.1 = n := by omega
    have e2 : F.nz (c.glob m.1 (c.cones (a i) (m.1 + 1))) (n + m.1) (g • z) =
        ∑ x : Fin (m.1 + 1) → c.near _ hA, F.nz (c.term (fun l => g * (x l).1)
          (c.cones (a i) (m.1 + 1) fun l => g * (x l).1)) (n + m.1) (g • z) := by
      unfold nz
      rw [c.glob_smul (c.smooth_cones (ha i) _) hA g (n + m.1) hz]
      ext v
      simp only [compContinuousLinearMap_apply, ContinuousAlternatingMap.sum_apply]
    have one : ∀ x : Fin (m.1 + 1) → c.near _ hA, ‖F.nz (c.term (fun l => g * (x l).1)
        (c.cones (a i) (m.1 + 1) fun l => g * (x l).1)) (n + m.1) (g • z)‖ ≤
        (((n + m.1).factorial : ℝ) * C₀ ^ m.1) * (d ^ n *
          ‖P c.diffeo (List.ofFn fun l => (x l).1) (b (g, i)) n z‖) := by
      intro x
      refine (F.norm_nz_term_le hC₀ (g • z) (fun l => hdφ l _) _ _ n).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      set R := c.cones (pullG (fun w : E => g • w) (a i)) (m.1 + 1) (fun l => (x l).1) with hR
      have h1 : ‖F.nz (c.cones (a i) (m.1 + 1) fun l => g * (x l).1) n (g • z)‖ ≤
          ‖F.nz R n z‖ := by
        rw [cones_smul]
        have h := F.norm_nz_pull_le g⁻¹ R n (g • z)
        rwa [inv_smul_smul] at h
      refine h1.trans ((F.norm_nz_le R n z).trans ?_)
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ?_ _) (norm_nonneg _)
      exact (hd₂ z hz).trans (le_max_left _ _)
    have key : ∀ k', k' = n + m.1 →
        ‖sgn m.1 • F.nz (c.glob m.1 (c.cones (a i) (m.1 + 1))) k' (g • z)‖ ≤
          ∑ x : Fin (m.1 + 1) → c.near _ hA, |sgn m.1| *
            ((((n + m.1).factorial : ℝ) * C₀ ^ m.1) * d ^ n) *
              ‖P c.diffeo (List.ofFn fun l => (x l).1) (b (g, i)) n z‖ := by
      rintro k' rfl
      rw [norm_smul, Real.norm_eq_abs, e2]
      refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun x _ => one x))
        (abs_nonneg _)).trans_eq ?_
      rw [mul_sum]
      exact sum_congr rfl fun x _ => by ring
    refine (key k hn).trans_eq (sum_congr rfl fun x _ => ?_)
    have e3 : ∀ n', n' = n → |sgn m.1| * ((((n + m.1).factorial : ℝ) * C₀ ^ m.1) * d ^ n) *
        ‖P c.diffeo (List.ofFn fun l => (x l).1) (b (g, i)) n z‖ =
        |sgn m.1| * ((((n' + m.1).factorial : ℝ) * C₀ ^ m.1) * d ^ n') *
          ‖P c.diffeo (List.ofFn fun l => (x l).1) (b (g, i)) n' z‖ := by
      rintro n' rfl
      rfl
    exact e3 (k - m.1) hkm
  have sq : ∀ (g : Γ) (i : ι), ‖F.nz (c.homo (k + 1) (a i)) k (g • z)‖ₑ ^ 2 ≤
      ∑ j : J, ((Fintype.card J : ℝ≥0) * Real.toNNReal (co j) ^ 2 : ℝ≥0) * u j (g, i) ^ 2 := by
    intro g i
    have h := (pow_le_pow_left₀ (norm_nonneg _) (real g i) 2).trans
      (sq_sum_le_card_mul_sum_sq (s := univ))
    rw [card_univ, mul_sum] at h
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    refine (ENNReal.ofReal_le_ofReal h).trans_eq ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun j _ => by positivity]
    refine sum_congr rfl fun j _ => ?_
    simp only [hu]
    rw [← ofReal_norm, mul_pow, ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_mul (pow_nonneg (co0 j) _), ENNReal.ofReal_pow (co0 j),
      ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_natCast, ENNReal.coe_mul,
      ENNReal.coe_natCast, ENNReal.coe_pow]
    rw [mul_assoc]
    rfl
  have term : ∀ j : J, ∫⁻ p, u j p ^ 2 ∂ν' ≤
      (C j * Real.toNNReal (d₁ j ^ (k + 1)) ^ 2 : ℝ≥0) * M := by
    intro j
    have inB : ∀ w ∈ B j, ∫⁻ p, ‖b p (k - j.1.1 + (j.1.1 + 1)) w‖ₑ ^ 2 ∂ν' ≤
        ENNReal.ofReal (d₁ j ^ (k + 1)) ^ 2 * M := by
      intro w hw
      have e : k - j.1.1 + (j.1.1 + 1) = k + 1 := by
        have := hk j
        omega
      rw [e]
      have le : ∀ p : Γ × ι, ‖b p (k + 1) w‖ₑ ^ 2 ≤
          ENNReal.ofReal (d₁ j ^ (k + 1)) ^ 2 * ‖F.nz (a p.2) (k + 1) (p.1 • w)‖ₑ ^ 2 := by
        intro p
        rw [← mul_pow]
        refine pow_le_pow_left' ?_ 2
        rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (pow_nonneg (d₁0 j) _)]
        refine ENNReal.ofReal_le_ofReal ((F.norm_le_nz _ _ _).trans ?_)
        rw [mul_comm (d₁ j ^ (k + 1))]
        exact mul_le_mul (F.norm_nz_pull_le p.1 (a p.2) _ w)
          (pow_le_pow_left₀ (norm_nonneg _) (hd₁ j w hw) _) (pow_nonneg (norm_nonneg _) _)
          (norm_nonneg _)
      refine (lintegral_mono le).trans ?_
      rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
      refine mul_le_mul_right ?_ _
      have nm : Measurable fun p : Γ × ι => ‖F.nz (a p.2) (k + 1) (p.1 • w)‖ₑ ^ 2 := by
        refine (StronglyMeasurable.enorm ?_).pow_const 2
        refine stronglyMeasurable_countable
          (f := fun (g : Γ) (i : ι) => F.nz (a i) (k + 1) (g • w)) fun g => ?_
        exact (continuous_compCLM _).comp_stronglyMeasurable (hm _ _)
      rw [split _ nm]
      exact hM w (Set.mem_iUnion.2 ⟨j, hw⟩)
    refine (hC j ν' b bs bm _ inB z hz).trans_eq ?_
    rw [ENNReal.coe_mul, ENNReal.coe_pow, mul_assoc]
    rfl
  have homo : Measurable fun p : Γ × ι => ∑ j : J,
      ((Fintype.card J : ℝ≥0) * Real.toNNReal (co j) ^ 2 : ℝ≥0) * u j p ^ 2 :=
    Finset.measurable_fun_sum _ fun j _ => ((um j).pow_const 2).const_mul _
  refine (lintegral_mono fun i => ENNReal.tsum_le_tsum fun g => sq g i).trans ?_
  rw [← split _ homo, lintegral_finsetSum _ fun j _ => ((um j).pow_const 2).const_mul _,
    hcst, ENNReal.coe_finsetSum, sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [lintegral_const_mul _ ((um j).pow_const 2)]
  refine (mul_le_mul_right (term j) _).trans_eq ?_
  rw [← mul_assoc, ← ENNReal.coe_mul]

end Frame

end RankOneMERigidity.Lib.Whitney
