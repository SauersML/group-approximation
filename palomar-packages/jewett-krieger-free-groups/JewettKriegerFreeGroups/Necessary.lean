/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import JewettKriegerFreeGroups.Averages

/-!
# A necessary condition for a uniquely ergodic model, for all groups

* `HasUniquelyErgodicCompactModel.reappears`: if a measure-preserving action of any group on a
  probability space has a uniquely ergodic model, also only on a compact Hausdorff space, then it
  reappears in its almost invariant parts.
* `ReappearsInAlmostInvariantParts.eventually_exists`: the same conclusion for every event that
  depends on finitely many translates of a colouring.
* `ReappearsInAlmostInvariantParts.eventually_exists_set`: the same conclusion for a set; this form
  is convenient for applications.

**Idea of the first theorem.** Let `α` be a colouring of `X = Y` with `k` colours. Choose
continuous functions `f_i` with values in `[0, 1]` close to the indicators of the colours in `L¹`.
Let `D(y)` be the distance of the vector `(f_i(y))` to the nearest unit vector, a continuous
function with small integral, and let `κ(y)` be the number of that unit vector. The frequency of a
pattern of `κ` in `A_n` is up to the average of finitely many translates of `D` the average of a
continuous function, a product of translates of the `f_i`. Averages of continuous functions over
`A_n` converge to their integrals.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Filter Topology ProbabilityTheory
open scoped Pointwise symmDiff

namespace JewettKriegerFreeGroups

universe u v w

/-! ### Elementary inequalities -/

/-- An indicator has values in `[0, 1]`. -/
theorem ite_mem_unit (p : Prop) [Decidable p] :
    0 ≤ (if p then (1 : ℝ) else 0) ∧ (if p then (1 : ℝ) else 0) ≤ 1 := by
  split_ifs <;> simp

/-- Cutting off at `0` and `1` does not increase the distance to a number in `[0, 1]`. -/
theorem abs_clip_sub_le (a : ℝ) {b : ℝ} (h0 : 0 ≤ b) (h1 : b ≤ 1) :
    |max 0 (min 1 a) - b| ≤ |a - b| := by
  rcases le_total a 0 with h | h
  · rw [min_eq_right (h.trans zero_le_one), max_eq_left h, abs_sub_comm 0 b, abs_sub_comm a b,
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ b - 0), abs_of_nonneg (by linarith : 0 ≤ b - a)]
    linarith
  · rcases le_total a 1 with h' | h'
    · rw [min_eq_right h', max_eq_right h]
    · rw [min_eq_left h', max_eq_right zero_le_one, abs_of_nonneg (by linarith : 0 ≤ 1 - b),
        abs_of_nonneg (by linarith : 0 ≤ a - b)]
      linarith

/-- Products of numbers in `[0, 1]` differ by at most the sum of the differences. -/
theorem abs_prod_sub_prod_le {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) (hb : ∀ i, 0 ≤ b i ∧ b i ≤ 1) :
    |∏ i ∈ s, a i - ∏ i ∈ s, b i| ≤ ∑ i ∈ s, |a i - b i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj]
    have hA0 : 0 ≤ ∏ i ∈ s, a i := Finset.prod_nonneg fun i _ => (ha i).1
    have hA1 : ∏ i ∈ s, a i ≤ 1 := Finset.prod_le_one₀ (fun i _ => (ha i).1) fun i _ => (ha i).2
    calc |a j * ∏ i ∈ s, a i - b j * ∏ i ∈ s, b i|
        = |(a j - b j) * ∏ i ∈ s, a i + b j * (∏ i ∈ s, a i - ∏ i ∈ s, b i)| := by
          congr 1; ring
      _ ≤ |(a j - b j) * ∏ i ∈ s, a i| + |b j * (∏ i ∈ s, a i - ∏ i ∈ s, b i)| := abs_add_le _ _
      _ = |a j - b j| * ∏ i ∈ s, a i + b j * |∏ i ∈ s, a i - ∏ i ∈ s, b i| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hA0, abs_of_nonneg (hb j).1]
      _ ≤ |a j - b j| * 1 + 1 * ∑ i ∈ s, |a i - b i| :=
          add_le_add (mul_le_mul_of_nonneg_left hA1 (abs_nonneg _))
            (mul_le_mul (hb j).2 ih (abs_nonneg _) zero_le_one)
      _ = |a j - b j| + ∑ i ∈ s, |a i - b i| := by rw [mul_one, one_mul]

/-- The distance of two measurable functions with values in `[0, 1]` is integrable. -/
theorem integrable_abs_sub {X : Type w} [MeasurableSpace X] (m : Measure X) [IsFiniteMeasure m]
    {a b : X → ℝ} (ha : Measurable a) (hb : Measurable b) (ha' : ∀ x, 0 ≤ a x ∧ a x ≤ 1)
    (hb' : ∀ x, 0 ≤ b x ∧ b x ≤ 1) : Integrable (fun x => |a x - b x|) m := by
  refine Integrable.of_bound (ha.sub hb).abs.aestronglyMeasurable 1 (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_abs, abs_le]
  have h1 := ha' x
  have h2 := hb' x
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-! ### Continuous functions near a colouring, and rounding -/

section Rounding

variable {Y : Type v} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- The distance of the vector `(f_i(y))` from the unit vector with number `j`. -/
noncomputable def unitDist {k : ℕ} (f : Fin k → C(Y, ℝ)) (j : Fin k) (y : Y) : ℝ :=
  ∑ i, |f i y - if j = i then 1 else 0|

/-- **Rounding.** There are a continuous function `D`, the distance to the nearest unit vector,
and a measurable colouring `κ`, the number of a nearest unit vector. -/
theorem exists_rounding {k : ℕ} (hk : 0 < k) (f : Fin k → C(Y, ℝ)) :
    ∃ (D : C(Y, ℝ)) (κ : Y → Fin k), Measurable κ ∧
      (∀ y i, |f i y - if κ y = i then 1 else 0| ≤ D y) ∧ ∀ y j, D y ≤ unitDist f j y := by
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  have hc : ∀ j, Continuous (unitDist f j) := fun j =>
    show Continuous fun y => ∑ i, |f i y - if j = i then 1 else 0| from
      continuous_finsetSum _ fun i _ => ((f i).continuous.sub continuous_const).abs
  let D : C(Y, ℝ) := ⟨fun y => Finset.univ.inf' hne fun j => unitDist f j y,
    Continuous.finset_inf'_apply hne fun j _ => hc j⟩
  have hle : ∀ y j, D y ≤ unitDist f j y := fun y j =>
    Finset.inf'_le (fun j => unitDist f j y) (Finset.mem_univ j)
  have hex : ∀ y, ∃ n, ∃ h : n < k, unitDist f ⟨n, h⟩ y ≤ D y := by
    intro y
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_inf' hne fun j => unitDist f j y
    exact ⟨j, j.2, hj.ge⟩
  have hm : ∀ n, MeasurableSet {y | ∃ h : n < k, unitDist f ⟨n, h⟩ y ≤ D y} := by
    intro n
    by_cases h : n < k
    · have h1 : {y | ∃ h : n < k, unitDist f ⟨n, h⟩ y ≤ D y} = {y | unitDist f ⟨n, h⟩ y ≤ D y} := by
        ext y
        exact ⟨fun ⟨_, h'⟩ => h', fun h' => ⟨h, h'⟩⟩
      rw [h1]
      exact measurableSet_le (hc _).measurable D.continuous.measurable
    · have h1 : {y | ∃ h : n < k, unitDist f ⟨n, h⟩ y ≤ D y} = ∅ :=
        Set.eq_empty_of_forall_notMem fun _ ⟨h', _⟩ => h h'
      rw [h1]
      exact MeasurableSet.empty
  obtain ⟨c, hc1, hc2⟩ : ∃ c : Y → ℕ, Measurable c ∧
      ∀ y, ∃ h : c y < k, unitDist f ⟨c y, h⟩ y ≤ D y := by
    classical
    exact ⟨fun y => Nat.find (hex y), measurable_find hex hm, fun y => Nat.find_spec (hex y)⟩
  refine ⟨D, fun y => ⟨c y, (hc2 y).fst⟩, measurable_to_countable' fun j => ?_, fun y i => ?_, hle⟩
  · have h : (fun y => (⟨c y, (hc2 y).fst⟩ : Fin k)) ⁻¹' {j} = c ⁻¹' {(j : ℕ)} := by
      ext y
      simp [Fin.ext_iff]
    rw [h]
    exact hc1 (measurableSet_singleton _)
  · exact (Finset.single_le_sum
      (f := fun l => |f l y - if (⟨c y, (hc2 y).fst⟩ : Fin k) = l then (1 : ℝ) else 0|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans (hc2 y).snd

/-- The indicator of a colour is measurable. -/
theorem measurable_colour {X : Type w} [MeasurableSpace X] {k : ℕ} {β : X → Fin k}
    (hβ : Measurable β) (i : Fin k) : Measurable fun x => if β x = i then (1 : ℝ) else 0 :=
  Measurable.ite (hβ (measurableSet_singleton i)) measurable_const measurable_const

/-- **Continuous functions near a colouring.** -/
theorem exists_continuous_near [CompactSpace Y] [T2Space Y] {k : ℕ} (ν : Measure Y)
    [IsFiniteMeasure ν] [ν.Regular] {β : Y → Fin k} (hβ : Measurable β) {δ : ℝ} (hδ : 0 < δ) :
    ∃ f : Fin k → C(Y, ℝ), (∀ i y, 0 ≤ f i y ∧ f i y ≤ 1) ∧
      ∀ i, ∫ y, |f i y - if β y = i then 1 else 0| ∂ν ≤ δ := by
  have h : ∀ i : Fin k, ∃ F : C(Y, ℝ), (∀ y, 0 ≤ F y ∧ F y ≤ 1) ∧
      ∫ y, |F y - if β y = i then 1 else 0| ∂ν ≤ δ := by
    intro i
    have hint : Integrable (fun y => if β y = i then (1 : ℝ) else 0) ν := by
      refine Integrable.of_bound (measurable_colour hβ i).aestronglyMeasurable 1
        (ae_of_all _ fun y => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (ite_mem_unit _).1]
      exact (ite_mem_unit _).2
    obtain ⟨g, -, hg, hgc, hgi⟩ := hint.exists_hasCompactSupport_integral_sub_le hδ
    refine ⟨⟨fun y => max 0 (min 1 (g y)), continuous_const.max (continuous_const.min hgc)⟩,
      fun _ => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, ?_⟩
    refine le_trans (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
      (hint.sub hgi).norm (ae_of_all _ fun y => ?_)) hg
    have h1 := abs_clip_sub_le (g y) (ite_mem_unit (β y = i)).1 (ite_mem_unit (β y = i)).2
    rw [abs_sub_comm (g y)] at h1
    exact h1
  choose f hf1 hf2 using h
  exact ⟨f, hf1, hf2⟩

end Rounding

/-! ### Patterns -/

section Pattern

variable {G : Type u} [Group G] {X : Type w} [MeasurableSpace X] [MulAction G X]
  [MeasurableConstSMul G X]

/-- The set of points with a given pattern on `F` is measurable. -/
theorem measurableSet_pattern {k : ℕ} {γ : X → Fin k} (hγ : Measurable γ) (F : Finset G)
    (w : G → Fin k) : MeasurableSet {x : X | ∀ g ∈ F, γ (g⁻¹ • x) = w g} := by
  have h : {x : X | ∀ g ∈ F, γ (g⁻¹ • x) = w g} =
      ⋂ g ∈ F, (fun x : X => γ (g⁻¹ • x)) ⁻¹' {w g} := by
    ext x
    simp
  rw [h]
  exact Finset.measurableSet_biInter F fun g _ =>
    (hγ.comp (measurable_const_smul g⁻¹)) (measurableSet_singleton _)

/-- The measure of the set of points with a given pattern is the integral of a product of
indicators. -/
theorem measureReal_pattern (m : Measure X) {k : ℕ} {γ : X → Fin k} (hγ : Measurable γ)
    (F : Finset G) (w : G → Fin k) :
    m.real {x : X | ∀ g ∈ F, γ (g⁻¹ • x) = w g} =
      ∫ x, ∏ g ∈ F, (if γ (g⁻¹ • x) = w g then (1 : ℝ) else 0) ∂m := by
  rw [← integral_indicator_one (measurableSet_pattern hγ F w)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  by_cases h : ∀ g ∈ F, γ (g⁻¹ • x) = w g
  · have hx : x ∈ {x : X | ∀ g ∈ F, γ (g⁻¹ • x) = w g} := h
    rw [Set.indicator_of_mem hx]
    exact (Finset.prod_eq_one fun g hg => ite_eq_left (h g hg)).symm
  · have h' : ∃ g ∈ F, γ (g⁻¹ • x) ≠ w g := by
      by_contra hcon
      exact h fun g hg => Classical.byContradiction fun hne => hcon ⟨g, hg, hne⟩
    obtain ⟨g, hg, hne⟩ := h'
    have hx : x ∉ {x : X | ∀ g ∈ F, γ (g⁻¹ • x) = w g} := h
    rw [Set.indicator_of_notMem hx]
    exact (Finset.prod_eq_zero hg (ite_eq_right hne)).symm

/-- A product of measurable functions with values in `[0, 1]` is integrable. -/
theorem integrable_prod_unit (m : Measure X) [IsFiniteMeasure m] {ι : Type*} (F : Finset ι)
    {a : ι → X → ℝ} (ha : ∀ i, Measurable (a i)) (ha' : ∀ i x, 0 ≤ a i x ∧ a i x ≤ 1) :
    Integrable (fun x => ∏ i ∈ F, a i x) m := by
  refine Integrable.of_bound
    (Finset.measurable_prod F fun i _ => ha i).aestronglyMeasurable 1 (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun i _ => (ha' i x).1)]
  exact Finset.prod_le_one₀ (fun i _ => (ha' i x).1) fun i _ => (ha' i x).2

/-- Frequencies in `A` are probabilities for the normalised restriction of the measure to `A`. -/
theorem cond_real_eq (μ : Measure X) {A : Set X} (hA : MeasurableSet A) (S : Set X) :
    (μ[|A]).real S = μ.real (A ∩ S) / μ.real A := by
  rw [measureReal_def, cond_apply hA, ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_inv_mul,
    measureReal_def, measureReal_def]

end Pattern

/-! ### The theorem -/

section Main

variable {G : Type u} [Group G] {X : Type w} [MeasurableSpace X] [MulAction G X]
  [MeasurableConstSMul G X] {μ : Measure X} [IsProbabilityMeasure μ] [SMulInvariantMeasure G X μ]

/-- **The necessary condition**, for an action that is isomorphic modulo null sets to a continuous
action on a compact Hausdorff space with only one invariant regular probability measure. -/
theorem reappears_of_isomorphic {Y : Type v} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [MeasurableSpace Y] [BorelSpace Y] [MulAction G Y] [ContinuousConstSMul G Y] {ν : Measure Y}
    [ν.Regular] [IsProbabilityMeasure ν] [SMulInvariantMeasure G Y ν]
    (hν : ∀ ν' : Measure Y, ν'.Regular → IsProbabilityMeasure ν' → SMulInvariantMeasure G Y ν' →
      ν' = ν) (hiso : Isomorphic G μ ν) : ReappearsInAlmostInvariantParts G μ := by
  classical
  obtain ⟨φ, ψ, hφ, hψ, hψφ, -, heq⟩ := hiso
  intro A hA k α hα F ε hε
  have hk : 0 < k := by
    obtain ⟨x⟩ : Nonempty X := nonempty_of_isProbabilityMeasure μ
    exact (α x).pos
  have hN : (0 : ℝ) ≤ F.card := Nat.cast_nonneg _
  obtain ⟨δ, hδ, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ ((F.card : ℝ) * (k * δ) + F.card * δ + 2 * δ) < ε := by
    have hpos : (0 : ℝ) < F.card * k + F.card + 3 := by positivity
    have h1 : ε / (F.card * k + F.card + 3) * (F.card * k + F.card + 3) = ε :=
      div_mul_cancel₀ ε hpos.ne'
    refine ⟨ε / (F.card * k + F.card + 3), div_pos hε hpos, ?_⟩
    have h2 : 0 < ε / (F.card * k + F.card + 3) := div_pos hε hpos
    generalize ε / (F.card * k + F.card + 3) = t at h1 h2 ⊢
    calc (F.card : ℝ) * (k * t) + F.card * t + 2 * t = t * (F.card * k + F.card + 3) - t := by ring
      _ = ε - t := by rw [h1]
      _ < ε := sub_lt_self _ h2
  have hφm := hφ.measurable
  have hβ : Measurable fun y => α (ψ y) := hα.comp hψ.measurable
  obtain ⟨f, hf01, hfδ⟩ := exists_continuous_near ν hβ hδ
  obtain ⟨D, κ, hκ, hκD, hDle⟩ := exists_rounding hk f
  have hfm : ∀ i, Measurable (f i) := fun i => (f i).continuous.measurable
  -- the equivariance of `φ` for the finitely many elements of `F`
  have hφF : ∀ᵐ x ∂μ, ∀ g ∈ F, φ (g⁻¹ • x) = g⁻¹ • φ x :=
    (Filter.eventually_all_finset F).mpr fun g _ => heq g⁻¹
  -- the integral of `D` is small
  have hqν : ∀ i, Integrable (fun y => |f i y - if α (ψ y) = i then 1 else 0|) ν := fun i =>
    integrable_abs_sub ν (hfm i) (measurable_colour hβ i) (hf01 i) fun _ => ite_mem_unit _
  have hD : ∫ y, D y ∂ν ≤ k * δ := by
    calc ∫ y, D y ∂ν ≤ ∫ y, ∑ i, |f i y - if α (ψ y) = i then 1 else 0| ∂ν :=
          integral_mono (integrable_continuousMap ν D) (integrable_finsetSum _ fun i _ => hqν i)
            fun y => hDle y (α (ψ y))
      _ = ∑ i, ∫ y, |f i y - if α (ψ y) = i then 1 else 0| ∂ν :=
          integral_finsetSum _ fun i _ => hqν i
      _ ≤ ∑ _i : Fin k, δ := Finset.sum_le_sum fun i _ => hfδ i
      _ = k * δ := by simp
  -- the same bound for the colouring `α` on `X`
  have hqμ : ∀ i, Integrable (fun x => |f i (φ x) - if α x = i then 1 else 0|) μ := fun i =>
    integrable_abs_sub μ ((hfm i).comp hφm) (measurable_colour hα i) (fun x => hf01 i (φ x))
      fun _ => ite_mem_unit _
  have hq : ∀ i, ∫ x, |f i (φ x) - if α x = i then 1 else 0| ∂μ ≤ δ := by
    intro i
    refine le_of_eq_of_le ?_ (hfδ i)
    have hm : Measurable fun y : Y => |f i y - if α (ψ y) = i then (1 : ℝ) else 0| :=
      ((hfm i).sub (measurable_colour hβ i)).abs
    rw [← hφ.map_eq, integral_map hφm.aemeasurable hm.aestronglyMeasurable]
    refine integral_congr_ae ?_
    filter_upwards [hψφ] with x hx
    rw [hx]
  -- products of translates
  let P : (G → Fin k) → C(Y, ℝ) := fun w => ∏ g ∈ F, shift g⁻¹ (f (w g))
  have hP : ∀ w y, P w y = ∏ g ∈ F, f (w g) (g⁻¹ • y) := fun w y =>
    prod_apply F (fun g => shift g⁻¹ (f (w g))) y
  let E : C(Y, ℝ) := ∑ g ∈ F, shift g⁻¹ D
  have hE : ∀ y, E y = ∑ g ∈ F, D (g⁻¹ • y) := fun y =>
    sum_apply F (fun g => shift g⁻¹ D) y
  have hEint : ∫ y, E y ∂ν ≤ F.card * (k * δ) := by
    calc ∫ y, E y ∂ν = ∫ y, ∑ g ∈ F, D (g⁻¹ • y) ∂ν := by simp only [hE]
      _ = ∑ g ∈ F, ∫ y, D (g⁻¹ • y) ∂ν :=
          integral_finsetSum _ fun g _ => integrable_continuousMap ν (shift g⁻¹ D)
      _ = ∑ _g ∈ F, ∫ y, D y ∂ν := Finset.sum_congr rfl fun g _ =>
          (measurePreserving_smul g⁻¹ ν).integral_comp (measurableEmbedding_const_smul g⁻¹) D
      _ = F.card * ∫ y, D y ∂ν := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ F.card * (k * δ) := mul_le_mul_of_nonneg_left hD hN
  -- first comparison: in the whole space, the product against the pattern of `α`
  have hlim : ∀ w, |∫ y, P w y ∂ν - μ.real {x | ∀ g ∈ F, α (g⁻¹ • x) = w g}| ≤ F.card * δ := by
    intro w
    have h1 : ∫ y, P w y ∂ν = ∫ x, ∏ g ∈ F, f (w g) (φ (g⁻¹ • x)) ∂μ := by
      rw [← hφ.map_eq, integral_map hφm.aemeasurable (P w).continuous.aestronglyMeasurable]
      refine integral_congr_ae ?_
      filter_upwards [hφF] with x hx
      rw [hP]
      exact Finset.prod_congr rfl fun g hg => by rw [hx g hg]
    have i1 : Integrable (fun x => ∏ g ∈ F, f (w g) (φ (g⁻¹ • x))) μ :=
      integrable_prod_unit μ F (fun g => (hfm _).comp (hφm.comp (measurable_const_smul g⁻¹)))
        fun _ _ => hf01 _ _
    have i2 : Integrable (fun x => ∏ g ∈ F, (if α (g⁻¹ • x) = w g then (1 : ℝ) else 0)) μ :=
      integrable_prod_unit μ F
        (fun g => (measurable_colour hα (w g)).comp (measurable_const_smul g⁻¹))
        fun _ _ => ite_mem_unit _
    have i3 : ∀ g ∈ F,
        Integrable (fun x => |f (w g) (φ (g⁻¹ • x)) - if α (g⁻¹ • x) = w g then 1 else 0|) μ :=
      fun g _ => (measurePreserving_smul g⁻¹ μ).integrable_comp_of_integrable (hqμ (w g))
    rw [h1, measureReal_pattern μ hα, ← integral_sub i1 i2, ← Real.norm_eq_abs]
    calc ‖∫ x, (∏ g ∈ F, f (w g) (φ (g⁻¹ • x))
            - ∏ g ∈ F, (if α (g⁻¹ • x) = w g then (1 : ℝ) else 0)) ∂μ‖
        ≤ ∫ x, ∑ g ∈ F, |f (w g) (φ (g⁻¹ • x)) - if α (g⁻¹ • x) = w g then 1 else 0| ∂μ :=
          norm_integral_le_of_norm_le (integrable_finsetSum _ i3) (ae_of_all _ fun x =>
            abs_prod_sub_prod_le F (fun g => f (w g) (φ (g⁻¹ • x)))
              (fun g => if α (g⁻¹ • x) = w g then 1 else 0) (fun _ => hf01 _ _)
              fun _ => ite_mem_unit _)
      _ = ∑ g ∈ F, ∫ x, |f (w g) (φ (g⁻¹ • x)) - if α (g⁻¹ • x) = w g then 1 else 0| ∂μ :=
          integral_finsetSum _ i3
      _ ≤ ∑ _g ∈ F, δ := Finset.sum_le_sum fun g _ =>
          ((measurePreserving_smul g⁻¹ μ).integral_comp (measurableEmbedding_const_smul g⁻¹)
            fun x => |f (w g) (φ x) - if α x = w g then 1 else 0|).trans_le (hq (w g))
      _ = F.card * δ := by rw [Finset.sum_const, nsmul_eq_mul]
  -- second comparison: in `A n`, the pattern of `κ ∘ φ` against the product
  have hfin : ∀ n, IsProbabilityMeasure (μ[|A n]) := fun n => cond_isProbabilityMeasure (hA.2.1 n)
  have hloc : ∀ n w, |(μ[|A n]).real {x | ∀ g ∈ F, κ (φ (g⁻¹ • x)) = w g}
      - ∫ x, P w (φ x) ∂μ[|A n]| ≤ ∫ x, E (φ x) ∂μ[|A n] := by
    intro n w
    have hac : μ[|A n] ≪ μ := cond_absolutelyContinuous
    have hκφ : Measurable fun x => κ (φ x) := hκ.comp hφm
    have i1 : Integrable (fun x => ∏ g ∈ F, (if κ (φ (g⁻¹ • x)) = w g then (1 : ℝ) else 0))
        (μ[|A n]) :=
      integrable_prod_unit _ F
        (fun g => (measurable_colour hκφ (w g)).comp (measurable_const_smul g⁻¹))
        fun _ _ => ite_mem_unit _
    have i2 : ∀ H : C(Y, ℝ), Integrable (fun x => H (φ x)) (μ[|A n]) := fun H =>
      Integrable.of_bound (H.continuous.measurable.comp hφm).aestronglyMeasurable ‖H‖
        (ae_of_all _ fun x => H.norm_coe_le_norm (φ x))
    rw [measureReal_pattern (μ[|A n]) hκφ, ← integral_sub i1 (i2 (P w)), ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (i2 E) ?_
    filter_upwards [hac.ae_le hφF] with x hx
    rw [hP, hE, Real.norm_eq_abs]
    refine (abs_prod_sub_prod_le F (fun g => if κ (φ (g⁻¹ • x)) = w g then 1 else 0)
      (fun g => f (w g) (g⁻¹ • φ x)) (fun _ => ite_mem_unit _) fun _ => hf01 _ _).trans ?_
    refine Finset.sum_le_sum fun g hg => ?_
    change |(if κ (φ (g⁻¹ • x)) = w g then (1 : ℝ) else 0) - f (w g) (g⁻¹ • φ x)|
      ≤ D (g⁻¹ • φ x)
    rw [hx g hg, abs_sub_comm]
    exact hκD _ _
  -- the averages converge, for the finitely many patterns at once
  have hT : ∀ H : C(Y, ℝ), Tendsto (fun n => ∫ x, H (φ x) ∂μ[|A n]) atTop (𝓝 (∫ y, H y ∂ν)) :=
    fun H => tendsto_integral_cond hν hφm heq hA H
  let pad : ({g // g ∈ F} → Fin k) → G → Fin k := fun w' g =>
    if h : g ∈ F then w' ⟨g, h⟩ else ⟨0, hk⟩
  have ev1 : ∀ᶠ n in atTop, ∀ w' : {g // g ∈ F} → Fin k,
      |∫ x, P (pad w') (φ x) ∂μ[|A n] - ∫ y, P (pad w') y ∂ν| < δ :=
    Filter.eventually_all.mpr fun w' => by
      have h := Metric.tendsto_nhds.mp (hT (P (pad w'))) δ hδ
      simpa only [Real.dist_eq] using h
  have ev2 : ∀ᶠ n in atTop, ∫ x, E (φ x) ∂μ[|A n] < F.card * (k * δ) + δ :=
    (hT E).eventually_lt_const (by linarith)
  filter_upwards [ev1, ev2] with n h1 h2
  refine ⟨fun x => κ (φ x), hκ.comp hφm, fun w => ?_⟩
  have hw : ∀ g ∈ F, pad (fun g => w g) g = w g := fun _ hg => by simp [pad, hg]
  have hset : ∀ γ : X → Fin k, {x | ∀ g ∈ F, γ (g⁻¹ • x) = w g} =
      {x | ∀ g ∈ F, γ (g⁻¹ • x) = pad (fun g => w g) g} := by
    intro γ
    ext x
    exact forall₂_congr fun g hg => by rw [hw g hg]
  have t1 := abs_le.mp (hloc n (pad fun g => w g))
  have t2 := abs_lt.mp (h1 fun g => w g)
  have t3 := abs_le.mp (hlim (pad fun g => w g))
  have e0 : {x | x ∈ A n ∧ ∀ g ∈ F, κ (φ (g⁻¹ • x)) = w g} =
      A n ∩ {x | ∀ g ∈ F, κ (φ (g⁻¹ • x)) = w g} := Set.ext fun _ => Iff.rfl
  have e1 : μ.real {x | x ∈ A n ∧ ∀ g ∈ F, κ (φ (g⁻¹ • x)) = w g} / μ.real (A n) =
      (μ[|A n]).real {x | ∀ g ∈ F, κ (φ (g⁻¹ • x)) = w g} := by
    rw [e0]
    exact (cond_real_eq μ (hA.1 n) _).symm
  have e2 : {x | ∀ g ∈ F, κ (φ (g⁻¹ • x)) = w g} =
      {x | ∀ g ∈ F, κ (φ (g⁻¹ • x)) = pad (fun g => w g) g} := hset fun x => κ (φ x)
  change |μ.real {x | x ∈ A n ∧ ∀ g ∈ F, κ (φ (g⁻¹ • x)) = w g} / μ.real (A n)
    - μ.real {x | ∀ g ∈ F, α (g⁻¹ • x) = w g}| < ε
  rw [e1, e2, hset α, abs_lt]
  replace h2 : ∫ x, E (φ x) ∂μ[|A n] < F.card * (k * δ) + δ := h2
  constructor <;> linarith [t1.1, t1.2, t2.1, t2.2, t3.1, t3.2]

/-- **The necessary condition.** If a measure-preserving action of a group on a probability space
has a uniquely ergodic topological model, on a compact metrizable or only compact Hausdorff space,
then it reappears in its almost invariant parts. -/
theorem HasUniquelyErgodicCompactModel.reappears
    (h : HasUniquelyErgodicCompactModel.{u, v, w} G μ) : ReappearsInAlmostInvariantParts G μ := by
  obtain ⟨Y, _, _, _, _, _, _, _, ν, _, _, _, hν, hiso⟩ := h
  exact reappears_of_isomorphic hν hiso

/-- The pattern of a colouring at the point `x`. -/
def patternAt {k : ℕ} (F : Finset G) (γ : X → Fin k) (x : X) : {g // g ∈ F} → Fin k :=
  fun g => γ ((g : G)⁻¹ • x)

/-- The probability of an event that depends on the pattern is a sum over patterns. -/
theorem measureReal_event (m : Measure X) [IsFiniteMeasure m] {k : ℕ} {γ : X → Fin k}
    (hγ : Measurable γ) (F : Finset G) (W : Finset ({g // g ∈ F} → Fin k)) :
    m.real {x | patternAt F γ x ∈ W} = ∑ w ∈ W, m.real {x | patternAt F γ x = w} := by
  have hm : Measurable (patternAt (X := X) F γ) :=
    Measurable.of_eval fun _ => hγ.comp (measurable_const_smul _)
  have hd : Set.PairwiseDisjoint (↑W : Set ({g // g ∈ F} → Fin k))
      fun w => {x | patternAt F γ x = w} := by
    intro w _ w' _ hne
    refine Set.disjoint_left.mpr fun x hx hx' => hne ?_
    have h1 : patternAt F γ x = w := hx
    have h2 : patternAt F γ x = w' := hx'
    exact h1.symm.trans h2
  have h : m.real (⋃ w ∈ W, {x | patternAt F γ x = w})
      = ∑ w ∈ W, m.real {x | patternAt F γ x = w} :=
    measureReal_biUnion_finset hd fun w _ => hm (measurableSet_singleton w)
  have e : {x | patternAt F γ x ∈ W} = ⋃ w ∈ W, {x | patternAt F γ x = w} := by
    ext x
    simp
  rw [e]
  exact h

omit [SMulInvariantMeasure G X μ] in
/-- The condition for events: for every `ε > 0` there is for all large `n` a colouring `γ` such
that every event that depends on the pattern on `F` has in `A_n`, for `γ`, up to `ε` the same
probability as in the whole space, for `α`. -/
theorem ReappearsInAlmostInvariantParts.eventually_exists
    (h : ReappearsInAlmostInvariantParts G μ) {A : ℕ → Set X} (hA : AsymptoticallyInvariant G μ A)
    {k : ℕ} {α : X → Fin k} (hα : Measurable α) (F : Finset G) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ γ : X → Fin k, Measurable γ ∧ ∀ W : Finset ({g // g ∈ F} → Fin k),
      |(μ[|A n]).real {x | patternAt F γ x ∈ W} - μ.real {x | patternAt F α x ∈ W}| ≤ ε := by
  classical
  have hk : 0 < k := by
    obtain ⟨x⟩ : Nonempty X := nonempty_of_isProbabilityMeasure μ
    exact (α x).pos
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 < M ∧ (Fintype.card ({g // g ∈ F} → Fin k) : ℝ) ≤ M :=
    ⟨Fintype.card ({g // g ∈ F} → Fin k) + 1, Nat.cast_add_one_pos _,
      le_add_of_nonneg_right zero_le_one⟩
  filter_upwards [h A hA k α hα F (ε / M) (div_pos hε hM0)] with n hn
  obtain ⟨γ, hγ, hw⟩ := hn
  refine ⟨γ, hγ, fun W => ?_⟩
  have hprob : IsProbabilityMeasure (μ[|A n]) := cond_isProbabilityMeasure (hA.2.1 n)
  have hone : ∀ w' : {g // g ∈ F} → Fin k, |(μ[|A n]).real {x | patternAt F γ x = w'}
      - μ.real {x | patternAt F α x = w'}| ≤ ε / M := by
    intro w'
    have hset : ∀ η : X → Fin k, {x | patternAt F η x = w'} =
        {x | ∀ g ∈ F, η (g⁻¹ • x) = if h : g ∈ F then w' ⟨g, h⟩ else ⟨0, hk⟩} := by
      intro η
      ext x
      constructor
      · intro hx g hg
        rw [dite_eq_left hg]
        exact congrFun hx ⟨g, hg⟩
      · intro hx
        funext g
        have h1 := hx g g.2
        rw [dite_eq_left g.2] at h1
        exact h1
    have h2 := hw fun g => if h : g ∈ F then w' ⟨g, h⟩ else ⟨0, hk⟩
    rw [hset γ, hset α, cond_real_eq μ (hA.1 n)]
    exact h2.le
  rw [measureReal_event (μ[|A n]) hγ F W, measureReal_event μ hα F W, ← Finset.sum_sub_distrib]
  calc |∑ w ∈ W, ((μ[|A n]).real {x | patternAt F γ x = w} - μ.real {x | patternAt F α x = w})|
      ≤ ∑ w ∈ W, |(μ[|A n]).real {x | patternAt F γ x = w} - μ.real {x | patternAt F α x = w}| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _w ∈ W, ε / M := Finset.sum_le_sum fun w _ => hone w
    _ = W.card * (ε / M) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ M * (ε / M) := by
        refine mul_le_mul_of_nonneg_right ?_ (div_pos hε hM0).le
        have h3 : (W.card : ℝ) ≤ Fintype.card ({g // g ∈ F} → Fin k) := by
          exact_mod_cast Finset.card_le_univ W
        exact h3.trans hM
    _ = ε := mul_div_cancel₀ ε hM0.ne'

/-- Two colours are different if and only if exactly one of them is `1`. -/
theorem ne_iff_fin_two : ∀ a b : Fin 2,
    a ≠ b ↔ (b = 1 ∧ ¬a = 1) ∨ (a = 1 ∧ ¬b = 1) := by decide

omit [SMulInvariantMeasure G X μ] in
/-- The condition for sets: for every measurable set `B`, finitely many elements `g i` of the group
and every `ε > 0` there is for all large `n` a set `C` that has in `A_n` up to `ε` the same measure
as `B` in the whole space, and is up to `ε` changed as much as `B` by every `g i`. -/
theorem ReappearsInAlmostInvariantParts.eventually_exists_set
    (h : ReappearsInAlmostInvariantParts G μ) {A : ℕ → Set X} (hA : AsymptoticallyInvariant G μ A)
    {B : Set X} (hB : MeasurableSet B) {ι : Type} [Fintype ι] (g : ι → G) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ C : Set X, MeasurableSet C ∧ |(μ[|A n]).real C - μ.real B| ≤ ε ∧
      ∀ i, |(μ[|A n]).real (((fun x : X => g i • x) ⁻¹' C) ∆ C)
        - μ.real (((fun x : X => g i • x) ⁻¹' B) ∆ B)| ≤ ε := by
  classical
  let α : X → Fin 2 := fun x => if x ∈ B then 1 else 0
  have hα : Measurable α := Measurable.ite hB measurable_const measurable_const
  let F : Finset G := insert 1 (Finset.univ.image fun i => (g i)⁻¹)
  have h1 : (1 : G) ∈ F := Finset.mem_insert_self _ _
  have hi : ∀ i, (g i)⁻¹ ∈ F := fun i =>
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem (fun i => (g i)⁻¹) (Finset.mem_univ i))
  let W₁ : Finset ({g // g ∈ F} → Fin 2) := Finset.univ.filter fun w => w ⟨1, h1⟩ = 1
  let W : ι → Finset ({g // g ∈ F} → Fin 2) := fun i =>
    Finset.univ.filter fun w => w ⟨1, h1⟩ ≠ w ⟨(g i)⁻¹, hi i⟩
  have h4 : ∀ (γ : X → Fin 2) (x : X), patternAt F γ x ⟨1, h1⟩ = γ x := by
    intro γ x
    change γ ((1 : G)⁻¹ • x) = γ x
    rw [inv_one, one_smul]
  have e1 : ∀ γ : X → Fin 2, {x | patternAt F γ x ∈ W₁} = γ ⁻¹' {1} := by
    intro γ
    ext x
    have h3 : patternAt F γ x ∈ W₁ ↔ patternAt F γ x ⟨1, h1⟩ = 1 := Finset.mem_filter_univ _
    rw [h4] at h3
    exact h3
  have e2 : ∀ (γ : X → Fin 2) (i : ι), {x | patternAt F γ x ∈ W i} =
      ((fun x : X => g i • x) ⁻¹' (γ ⁻¹' {1})) ∆ (γ ⁻¹' {1}) := by
    intro γ i
    ext x
    have h3 : patternAt F γ x ∈ W i ↔
        patternAt F γ x ⟨1, h1⟩ ≠ patternAt F γ x ⟨(g i)⁻¹, hi i⟩ := Finset.mem_filter_univ _
    have h5 : patternAt F γ x ⟨(g i)⁻¹, hi i⟩ = γ (g i • x) := by
      change γ (((g i)⁻¹)⁻¹ • x) = γ (g i • x)
      rw [inv_inv]
    rw [h4, h5] at h3
    exact h3.trans (ne_iff_fin_two _ _)
  have hα1 : α ⁻¹' {1} = B := by
    ext x
    change (if x ∈ B then (1 : Fin 2) else 0) = 1 ↔ x ∈ B
    by_cases h' : x ∈ B <;> simp [h']
  filter_upwards [h.eventually_exists hA hα F hε] with n hn
  obtain ⟨γ, hγ, hW⟩ := hn
  refine ⟨γ ⁻¹' {1}, hγ (measurableSet_singleton 1), ?_, fun i => ?_⟩
  · have h2 := hW W₁
    rw [e1 γ, e1 α, hα1] at h2
    exact h2
  · have h2 := hW (W i)
    rw [e2 γ i, e2 α i, hα1] at h2
    exact h2

end Main

end JewettKriegerFreeGroups
