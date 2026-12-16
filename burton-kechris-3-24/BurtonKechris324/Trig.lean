/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Adapted from `GroupApproximation/CoInduction/Trig.lean` in the repository
SauersML/group-approximation (commit 00b98d18d).
-/
module

public import BurtonKechris324.Statement
public import BurtonKechris324.Walsh

/-!
# From weak containment to coefficients

Let `ψ` be a Walsh system on `(Y, ν)`. A set is *trigonometric* (`IsTrig`) if its indicator is a
finite sum of characters. Such sets form an algebra. If they generate the measurable sets, then each
measurable set is close to a trigonometric one (`exists_trig`).

`exists_coefficients`: let an action on `(X, μ)` be weakly contained in an action on `(Y, ν)` that
permutes the characters. Take three sets of measure `1/2` in `X` that intersect pairwise in sets of
measure `1/4`, such that the third one contains the intersection of the first two. They are
imitated in `Y` by trigonometric sets. This gives three functions with the values `1` and `-1` on
`Y`, and all that is needed about their coefficients.
-/

@[expose] public section

set_option autoImplicit false

namespace BurtonKechris324

open MeasureTheory
open scoped symmDiff

section Trig

variable {K Y : Type*} [AddCommGroup K] [MeasurableSpace Y] {ν : Measure Y} {ψ : K → Y → ℝ}

/-- The indicator of `S` is a finite sum of characters. -/
def IsTrig (ψ : K → Y → ℝ) (S : Set Y) : Prop :=
  ∃ c : K →₀ ℝ, ∀ y, S.indicator (1 : Y → ℝ) y = ev ψ c y

omit [MeasurableSpace Y] in
theorem indicator_cases (S : Set Y) (y : Y) :
    S.indicator (1 : Y → ℝ) y = 0 ∨ S.indicator (1 : Y → ℝ) y = 1 := by
  by_cases h : y ∈ S
  · exact Or.inr (Set.indicator_of_mem h _)
  · exact Or.inl (Set.indicator_of_notMem h _)

/-- The product of two finite sums is a finite sum. -/
theorem exists_mul (h : IsWalsh ν ψ) (c d : K →₀ ℝ) :
    ∃ e : K →₀ ℝ, ∀ y, ev ψ e y = ev ψ c y * ev ψ d y := by
  refine ⟨∑ k ∈ c.support, ∑ l ∈ d.support, Finsupp.single (k + l) (c k * d l), fun y => ?_⟩
  have h1 : ev ψ (∑ k ∈ c.support, ∑ l ∈ d.support, Finsupp.single (k + l) (c k * d l)) y
      = ∑ k ∈ c.support, ∑ l ∈ d.support, ev ψ (Finsupp.single (k + l) (c k * d l)) y := by
    unfold ev
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ => map_sum _ _ _
  rw [h1, ev_apply ψ c, ev_apply ψ d, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [ev_single, h.map_add]
  ring

theorem IsTrig.inter (h : IsWalsh ν ψ) {S T : Set Y} (hS : IsTrig ψ S) (hT : IsTrig ψ T) :
    IsTrig ψ (S ∩ T) := by
  obtain ⟨c, hc⟩ := hS
  obtain ⟨d, hd⟩ := hT
  obtain ⟨e, he⟩ := exists_mul h c d
  refine ⟨e, fun y => ?_⟩
  rw [he, ← hc, ← hd]
  exact congrFun Set.inter_indicator_one y

theorem IsTrig.compl (h : IsWalsh ν ψ) {S : Set Y} (hS : IsTrig ψ S) : IsTrig ψ Sᶜ := by
  obtain ⟨c, hc⟩ := hS
  refine ⟨Finsupp.single 0 1 - c, fun y => ?_⟩
  rw [ev_sub, ev_single, h.map_zero, ← hc, mul_one]
  by_cases hy : y ∈ S
  · rw [Set.indicator_of_mem hy, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hy)]
    exact (sub_self (1 : ℝ)).symm
  · rw [Set.indicator_of_notMem hy, Set.indicator_of_mem (Set.mem_compl hy)]
    exact (sub_zero (1 : ℝ)).symm

theorem isSetAlgebra_trig (h : IsWalsh ν ψ) : IsSetAlgebra {S : Set Y | IsTrig ψ S} where
  empty_mem := by
    refine ⟨0, fun y => ?_⟩
    rw [Set.indicator_empty]
    exact (map_zero (Finsupp.linearCombination ℝ fun k => ψ k y)).symm
  compl_mem S hS := IsTrig.compl h hS
  union_mem S T hS hT := by
    have h1 : S ∪ T = (Sᶜ ∩ Tᶜ)ᶜ := by rw [Set.compl_inter, compl_compl, compl_compl]
    rw [h1]
    exact IsTrig.compl h (IsTrig.inter h (IsTrig.compl h hS) (IsTrig.compl h hT))

theorem IsTrig.measurableSet (h : IsWalsh ν ψ) {S : Set Y} (hS : IsTrig ψ S) :
    MeasurableSet S := by
  obtain ⟨c, hc⟩ := hS
  have h1 : S = ev ψ c ⁻¹' {1} := by
    ext y
    change y ∈ S ↔ ev ψ c y = 1
    rw [← hc]
    by_cases hy : y ∈ S
    · rw [Set.indicator_of_mem hy]
      exact ⟨fun _ => rfl, fun _ => hy⟩
    · rw [Set.indicator_of_notMem hy]
      exact ⟨fun h2 => absurd h2 hy, fun h2 => absurd h2 zero_ne_one⟩
  rw [h1]
  exact (h.nice_ev c).1 (MeasurableSet.singleton 1)

/-- The indicator of the set where a character has the value `1`. -/
theorem indicator_character (h : IsWalsh ν ψ) (k : K) (y : Y) :
    {y | ψ k y = 1}.indicator (1 : Y → ℝ) y
      = ev ψ (Finsupp.single 0 (1 / 2) + Finsupp.single k (1 / 2)) y := by
  rw [ev_add, ev_single, ev_single, h.map_zero]
  rcases mul_self_eq_one_iff.mp (h.mul_self k y) with h1 | h1
  · rw [Set.indicator_of_mem (show y ∈ {y | ψ k y = 1} from h1), h1]
    change (1 : ℝ) = 1 / 2 * 1 + 1 / 2 * 1
    norm_num
  · have h2 : y ∉ {y | ψ k y = 1} := by
      intro h3
      have h4 : (-1 : ℝ) = 1 := h1.symm.trans h3
      norm_num at h4
    rw [Set.indicator_of_notMem h2, h1]
    norm_num

/-- The set where a character has the value `1` is trigonometric. -/
theorem isTrig_character (h : IsWalsh ν ψ) (k : K) : IsTrig ψ {y | ψ k y = 1} :=
  ⟨_, indicator_character h k⟩

/-- If the trigonometric sets generate the measurable sets, then they are dense. -/
theorem exists_trig [IsProbabilityMeasure ν] (h : IsWalsh ν ψ)
    (hgen : ‹MeasurableSpace Y› = MeasurableSpace.generateFrom {S | IsTrig ψ S}) {B : Set Y}
    (hB : MeasurableSet B) {δ : ℝ} (hδ : 0 < δ) : ∃ B', IsTrig ψ B' ∧ ν.real (B ∆ B') < δ := by
  have h1 := Measure.MeasureDense.of_generateFrom_isSetAlgebra_finite (μ := ν)
    (isSetAlgebra_trig h) hgen
  obtain ⟨B', hB', hlt⟩ := h1.approx B hB (measure_ne_top _ _) δ hδ
  exact ⟨B', hB', ENNReal.toReal_lt_of_lt_ofReal hlt⟩

/-- The coefficient at `0` is the measure of the set. -/
theorem coeff_zero [IsProbabilityMeasure ν] (h : IsWalsh ν ψ) {S : Set Y} (hS : MeasurableSet S)
    {c : K →₀ ℝ} (hc : ∀ y, S.indicator (1 : Y → ℝ) y = ev ψ c y) : c 0 = ν.real S := by
  rw [← h.integral_ev c, ← integral_indicator_one hS]
  exact (integral_congr_ae (ae_of_all _ hc)).symm

theorem coeff_zero_inter [IsProbabilityMeasure ν] (h : IsWalsh ν ψ) {S T : Set Y}
    (hS : MeasurableSet S) (hT : MeasurableSet T) {c d e : K →₀ ℝ}
    (hc : ∀ y, S.indicator (1 : Y → ℝ) y = ev ψ c y)
    (hd : ∀ y, T.indicator (1 : Y → ℝ) y = ev ψ d y)
    (he : ∀ y, ev ψ e y = ev ψ c y * ev ψ d y) : e 0 = ν.real (S ∩ T) := by
  refine coeff_zero h (hS.inter hT) fun y => ?_
  rw [he, ← hc, ← hd]
  exact congrFun Set.inter_indicator_one y

theorem measurableSet_character (h : IsWalsh ν ψ) (k : K) : MeasurableSet {y | ψ k y = 1} :=
  h.measurable k (MeasurableSet.singleton 1)

/-- A character that is not constant has the value `1` on a set of measure `1/2`. -/
theorem real_character [IsProbabilityMeasure ν] (h : IsWalsh ν ψ) {k : K} (hk : k ≠ 0) :
    ν.real {y | ψ k y = 1} = 1 / 2 := by
  classical
  rw [← coeff_zero h (measurableSet_character h k) (indicator_character h k),
    add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hk.symm, add_zero]

/-- Two different characters are independent. -/
theorem real_character_inter [IsProbabilityMeasure ν] (h : IsWalsh ν ψ) {k l : K} (hk : k ≠ 0)
    (hl : l ≠ 0) (hkl : k + l ≠ 0) : ν.real ({y | ψ k y = 1} ∩ {y | ψ l y = 1}) = 1 / 4 := by
  classical
  have h1 : ∀ y, ({y | ψ k y = 1} ∩ {y | ψ l y = 1}).indicator (1 : Y → ℝ) y
      = ev ψ (Finsupp.single 0 (1 / 4) + Finsupp.single k (1 / 4) + Finsupp.single l (1 / 4)
        + Finsupp.single (k + l) (1 / 4)) y := by
    intro y
    have h2 : ({y | ψ k y = 1} ∩ {y | ψ l y = 1}).indicator (1 : Y → ℝ) y
        = {y | ψ k y = 1}.indicator (1 : Y → ℝ) y * {y | ψ l y = 1}.indicator (1 : Y → ℝ) y :=
      congrFun Set.inter_indicator_one y
    rw [h2, indicator_character h, indicator_character h]
    simp only [ev_add, ev_single, h.map_zero, h.map_add]
    ring
  rw [← coeff_zero h ((measurableSet_character h k).inter (measurableSet_character h l)) h1,
    add_apply, add_apply,
    add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hk.symm,
    Finsupp.single_eq_of_ne hl.symm, Finsupp.single_eq_of_ne hkl.symm]
  norm_num

end Trig

/-! ### Imitating sets -/

section Imitate

variable {Δ X Y K : Type} [Group Δ] [AddCommGroup K] [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure ν] {ψ : K → Y → ℝ} {α : Δ → X → X}
  {β : Δ → Y → Y}

/-- In the definition of weak containment, the sets `B i` can be chosen trigonometric. -/
theorem exists_trig_sets (h : IsWalsh ν ψ)
    (hgen : ‹MeasurableSpace Y› = MeasurableSpace.generateFrom {S | IsTrig ψ S})
    (hβ : ∀ γ, MeasurePreserving (β γ) ν ν) (hβ1 : ∀ γ y, β γ⁻¹ (β γ y) = y)
    (hβ2 : ∀ γ y, β γ (β γ⁻¹ y) = y) (hW : WeaklyContained α μ β ν) {n : ℕ} (A : Fin n → Set X)
    (hA : ∀ i, MeasurableSet (A i)) (F : Finset Δ) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : Fin n → Set Y, (∀ i, IsTrig ψ (B i)) ∧ ∀ γ ∈ F, ∀ i j,
      |μ.real (α γ '' A i ∩ A j) - ν.real (β γ '' B i ∩ B j)| < ε := by
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨B, hB, hclose⟩ := hW n A hA F (ε / 3) hε3
  choose B' hB' hlt using fun i => exists_trig h hgen (hB i) hε3
  refine ⟨B', hB', fun γ hγ i j => ?_⟩
  have himage : ∀ S, β γ '' S = β γ⁻¹ ⁻¹' S := fun S =>
    congrFun (Set.image_eq_preimage_of_inverse (hβ1 γ) (hβ2 γ)) S
  have hBm : ∀ i, MeasurableSet (B' i) := fun i => IsTrig.measurableSet h (hB' i)
  have h1 := hclose γ hγ i j
  have h2 : |ν.real (β γ '' B i ∩ B j) - ν.real (β γ '' B' i ∩ B' j)| ≤ ε / 3 + ε / 3 := by
    rw [himage, himage]
    have hsub : (β γ⁻¹ ⁻¹' B i ∩ B j) ∆ (β γ⁻¹ ⁻¹' B' i ∩ B' j)
        ⊆ β γ⁻¹ ⁻¹' (B i ∆ B' i) ∪ (B j ∆ B' j) := by
      intro z hz
      simp only [Set.mem_union, Set.mem_symmDiff, Set.mem_preimage, Set.mem_inter_iff] at hz ⊢
      tauto
    have hm := (hβ γ⁻¹).measurable
    calc |ν.real (β γ⁻¹ ⁻¹' B i ∩ B j) - ν.real (β γ⁻¹ ⁻¹' B' i ∩ B' j)|
        ≤ ν.real ((β γ⁻¹ ⁻¹' B i ∩ B j) ∆ (β γ⁻¹ ⁻¹' B' i ∩ B' j)) :=
          abs_measureReal_sub_le_measureReal_symmDiff
            (((hB i).preimage hm).inter (hB j)).nullMeasurableSet
            (((hBm i).preimage hm).inter (hBm j)).nullMeasurableSet
      _ ≤ ν.real (β γ⁻¹ ⁻¹' (B i ∆ B' i) ∪ (B j ∆ B' j)) := measureReal_mono hsub
      _ ≤ ν.real (β γ⁻¹ ⁻¹' (B i ∆ B' i)) + ν.real (B j ∆ B' j) := measureReal_union_le _ _
      _ ≤ ε / 3 + ε / 3 := by
          rw [(hβ γ⁻¹).measureReal_preimage ((hB i).symmDiff (hBm i)).nullMeasurableSet]
          exact add_le_add (hlt i).le (hlt j).le
  have h3 := abs_sub_le (μ.real (α γ '' A i ∩ A j)) (ν.real (β γ '' B i ∩ B j))
    (ν.real (β γ '' B' i ∩ B' j))
  linarith

omit [AddCommGroup K] [MeasurableSpace Y] in
/-- A permutation of the characters that comes from a map of the space. -/
theorem ev_equivMapDomain (T : Equiv.Perm K) {b : Y → Y} (hb : ∀ k y, ψ k (b y) = ψ (T k) y)
    (c : K →₀ ℝ) (y : Y) : ev ψ (Finsupp.equivMapDomain T c) y = ev ψ c (b y) := by
  unfold ev
  rw [Finsupp.linearCombination_equivMapDomain]
  have h1 : (fun k => ψ k y) ∘ T = fun k => ψ k (b y) := funext fun k => (hb k y).symm
  rw [h1]

/-- Functions on `Y` with the values `1` and `-1` that imitate sets in `X`. -/
theorem exists_coefficients (h : IsWalsh ν ψ)
    (hgen : ‹MeasurableSpace Y› = MeasurableSpace.generateFrom {S | IsTrig ψ S})
    (hβ : ∀ γ, MeasurePreserving (β γ) ν ν) (hβ1 : ∀ γ y, β γ⁻¹ (β γ y) = y)
    (hβ2 : ∀ γ y, β γ (β γ⁻¹ y) = y) (hβ0 : ∀ y, β 1 y = y) (hα0 : ∀ x, α 1 x = x)
    (T : Δ → Equiv.Perm K) (hT : ∀ γ k y, ψ k (β γ⁻¹ y) = ψ (T γ k) y)
    (hW : WeaklyContained α μ β ν) (A : Fin 4 → Set X) (hA : ∀ i, MeasurableSet (A i))
    (h0 : μ.real (A 0) = 1 / 2) (h1 : μ.real (A 1) = 1 / 2) (h2 : μ.real (A 2) = 1 / 2)
    (h01 : μ.real (A 0 ∩ A 1) = 1 / 4) (h02 : μ.real (A 0 ∩ A 2) = 1 / 4)
    (h12 : μ.real (A 1 ∩ A 2) = 1 / 4) (h3 : A 3 = A 0 ∩ A 1) (hsub : A 0 ∩ A 1 ⊆ A 2)
    (F : Finset Δ) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : Fin 4 → K →₀ ℝ, (∀ i y, ev ψ (c i) y ^ 2 = 1) ∧ |c 0 0| ≤ 2 * ε ∧
      1 - 58 * ε ≤ ∫ y, ev ψ (c 0) y * ev ψ (c 1) y * ev ψ (c 2) y ∂ν ∧
      ∀ γ ∈ F, ∀ j, μ.real (A j) = 1 / 2 → α γ '' A 0 = A j →
        ∑' k, (c 0 ((T γ).symm k) - c j k) ^ 2 ≤ 16 * ε := by
  classical
  obtain ⟨B, hB, hclose⟩ := exists_trig_sets h hgen hβ hβ1 hβ2 hW A hA (insert 1 F) hε
  have hBm : ∀ i, MeasurableSet (B i) := fun i => IsTrig.measurableSet h (hB i)
  have hB2 : ∀ i, ∃ e : K →₀ ℝ, ∀ y, (B i).indicator (1 : Y → ℝ) y = ev ψ e y := hB
  choose d hd using hB2
  have hβone : ∀ S, β 1 '' S = S := fun S => Set.ext fun y =>
    ⟨fun ⟨z, hz, hzy⟩ => by rw [← hzy, hβ0]; exact hz, fun hy => ⟨y, hy, hβ0 y⟩⟩
  have hαone : ∀ S, α 1 '' S = S := fun S => Set.ext fun x =>
    ⟨fun ⟨z, hz, hzx⟩ => by rw [← hzx, hα0]; exact hz, fun hx => ⟨x, hx, hα0 x⟩⟩
  have hpair : ∀ i j, |μ.real (A i ∩ A j) - ν.real (B i ∩ B j)| < ε := by
    intro i j
    have h4 := hclose 1 (Finset.mem_insert_self 1 F) i j
    rw [hαone, hβone] at h4
    exact h4
  have hself : ∀ i, |μ.real (A i) - ν.real (B i)| < ε := by
    intro i
    have h4 := hpair i i
    rw [Set.inter_self, Set.inter_self] at h4
    exact h4
  have d0 : ∀ i, d i 0 = ν.real (B i) := fun i => coeff_zero h (hBm i) (hd i)
  obtain ⟨c, hc⟩ : ∃ c : Fin 4 → K →₀ ℝ, ∀ i, c i = (2 : ℝ) • d i - Finsupp.single 0 1 :=
    ⟨_, fun _ => rfl⟩
  have evc : ∀ i y, ev ψ (c i) y = 2 * (B i).indicator (1 : Y → ℝ) y - 1 := by
    intro i y
    rw [hc, ev_sub, ev_smul, ev_single, h.map_zero, hd, mul_one]
  have hsq : ∀ i y, ev ψ (c i) y ^ 2 = 1 := by
    intro i y
    rw [evc]
    rcases indicator_cases (B i) y with h4 | h4
    · rw [h4]
      norm_num
    · rw [h4]
      norm_num
  refine ⟨c, hsq, ?_, ?_, ?_⟩
  · -- the integral of the first function
    have h4 : c 0 0 = 2 * ν.real (B 0) - 1 := by
      rw [hc, sub_apply, smul_apply, Finsupp.single_eq_same, smul_eq_mul, d0]
    have h5 := abs_lt.mp (hself 0)
    rw [h0] at h5
    rw [h4, abs_le]
    constructor
    · linarith [h5.2]
    · linarith [h5.1]
  · -- the product of the three functions
    obtain ⟨e01, he01⟩ := exists_mul h (d 0) (d 1)
    obtain ⟨e02, he02⟩ := exists_mul h (d 0) (d 2)
    obtain ⟨e12, he12⟩ := exists_mul h (d 1) (d 2)
    obtain ⟨e30, he30⟩ := exists_mul h (d 3) (d 0)
    obtain ⟨e31, he31⟩ := exists_mul h (d 3) (d 1)
    obtain ⟨e32, he32⟩ := exists_mul h (d 3) (d 2)
    have v01 := coeff_zero_inter h (hBm 0) (hBm 1) (hd 0) (hd 1) he01
    have v02 := coeff_zero_inter h (hBm 0) (hBm 2) (hd 0) (hd 2) he02
    have v12 := coeff_zero_inter h (hBm 1) (hBm 2) (hd 1) (hd 2) he12
    have v30 := coeff_zero_inter h (hBm 3) (hBm 0) (hd 3) (hd 0) he30
    have v31 := coeff_zero_inter h (hBm 3) (hBm 1) (hd 3) (hd 1) he31
    have v32 := coeff_zero_inter h (hBm 3) (hBm 2) (hd 3) (hd 2) he32
    obtain ⟨G, hG⟩ : ∃ G : K →₀ ℝ, G = (8 : ℝ) • e32 - (16 : ℝ) • d 3 + (8 : ℝ) • e30
        + (8 : ℝ) • e31 - (4 : ℝ) • e01 - (4 : ℝ) • e02 - (4 : ℝ) • e12 + (2 : ℝ) • d 0
        + (2 : ℝ) • d 1 + (2 : ℝ) • d 2 - Finsupp.single 0 1 := ⟨_, rfl⟩
    have hG0 : G 0 = 8 * ν.real (B 3 ∩ B 2) - 16 * ν.real (B 3) + 8 * ν.real (B 3 ∩ B 0)
        + 8 * ν.real (B 3 ∩ B 1) - 4 * ν.real (B 0 ∩ B 1) - 4 * ν.real (B 0 ∩ B 2)
        - 4 * ν.real (B 1 ∩ B 2) + 2 * ν.real (B 0) + 2 * ν.real (B 1) + 2 * ν.real (B 2) - 1 := by
      rw [hG]
      simp only [sub_apply, add_apply, smul_apply,
        Finsupp.single_eq_same, smul_eq_mul, v01, v02, v12, v30, v31, v32, d0]
    have hGy : ∀ y, ev ψ G y ≤ ev ψ (c 0) y * ev ψ (c 1) y * ev ψ (c 2) y := by
      intro y
      have h4 : ev ψ G y = 8 * (ev ψ (d 3) y * ev ψ (d 2) y) - 16 * ev ψ (d 3) y
          + 8 * (ev ψ (d 3) y * ev ψ (d 0) y) + 8 * (ev ψ (d 3) y * ev ψ (d 1) y)
          - 4 * (ev ψ (d 0) y * ev ψ (d 1) y) - 4 * (ev ψ (d 0) y * ev ψ (d 2) y)
          - 4 * (ev ψ (d 1) y * ev ψ (d 2) y) + 2 * ev ψ (d 0) y + 2 * ev ψ (d 1) y
          + 2 * ev ψ (d 2) y - 1 := by
        rw [hG]
        simp only [ev_add, ev_sub, ev_smul, ev_single, h.map_zero, mul_one, he01, he02, he12, he30,
          he31, he32]
      rw [h4, evc, evc, evc, ← hd, ← hd, ← hd, ← hd]
      rcases indicator_cases (B 0) y with p0 | p0 <;> rcases indicator_cases (B 1) y with p1 | p1
        <;> rcases indicator_cases (B 2) y with p2 | p2
        <;> rcases indicator_cases (B 3) y with p3 | p3 <;> rw [p0, p1, p2, p3] <;> norm_num
    have hle : G 0 ≤ ∫ y, ev ψ (c 0) y * ev ψ (c 1) y * ev ψ (c 2) y ∂ν := by
      rw [← h.integral_ev G]
      exact integral_mono ((h.nice_ev G).integrable ν)
        ((((h.nice_ev (c 0)).mul (h.nice_ev (c 1))).mul (h.nice_ev (c 2))).integrable ν) hGy
    have a3 : μ.real (A 3) = 1 / 4 := by rw [h3, h01]
    have a30 : μ.real (A 3 ∩ A 0) = 1 / 4 := by
      rw [h3, Set.inter_eq_left.mpr Set.inter_subset_left, h01]
    have a31 : μ.real (A 3 ∩ A 1) = 1 / 4 := by
      rw [h3, Set.inter_eq_left.mpr Set.inter_subset_right, h01]
    have a32 : μ.real (A 3 ∩ A 2) = 1 / 4 := by rw [h3, Set.inter_eq_left.mpr hsub, h01]
    have b0 := abs_lt.mp (hself 0)
    have b1 := abs_lt.mp (hself 1)
    have b2 := abs_lt.mp (hself 2)
    have b3 := abs_lt.mp (hself 3)
    have b01 := abs_lt.mp (hpair 0 1)
    have b02 := abs_lt.mp (hpair 0 2)
    have b12 := abs_lt.mp (hpair 1 2)
    have b30 := abs_lt.mp (hpair 3 0)
    have b31 := abs_lt.mp (hpair 3 1)
    have b32 := abs_lt.mp (hpair 3 2)
    rw [h0] at b0
    rw [h1] at b1
    rw [h2] at b2
    rw [a3] at b3
    rw [h01] at b01
    rw [h02] at b02
    rw [h12] at b12
    rw [a30] at b30
    rw [a31] at b31
    rw [a32] at b32
    refine le_trans ?_ hle
    rw [hG0]
    linarith [b0.2, b1.2, b2.2, b3.1, b01.1, b02.1, b12.1, b30.2, b31.2, b32.2]
  · -- invariance
    intro γ hγ j hj hγj
    have himage : β γ '' B 0 = β γ⁻¹ ⁻¹' B 0 :=
      congrFun (Set.image_eq_preimage_of_inverse (hβ1 γ) (hβ2 γ)) (B 0)
    have hm : MeasurableSet (β γ '' B 0) := by
      rw [himage]
      exact (hBm 0).preimage (hβ γ⁻¹).measurable
    obtain ⟨u, hu⟩ : ∃ u, u = Finsupp.equivMapDomain (T γ) (d 0) := ⟨_, rfl⟩
    have hev : ∀ (c : K →₀ ℝ) (y : Y),
        ev ψ (Finsupp.equivMapDomain (T γ) c) y = ev ψ c (β γ⁻¹ y) :=
      ev_equivMapDomain (T γ) (hT γ)
    have hu1 : ∀ y, (β γ '' B 0).indicator (1 : Y → ℝ) y = ev ψ u y := by
      intro y
      rw [hu, hev, ← hd, himage]
      by_cases hy : β γ⁻¹ y ∈ B 0
      · have p1 : (β γ⁻¹ ⁻¹' B 0).indicator (1 : Y → ℝ) y = 1 :=
          Set.indicator_of_mem (show y ∈ β γ⁻¹ ⁻¹' B 0 from hy) _
        have p2 : (B 0).indicator (1 : Y → ℝ) (β γ⁻¹ y) = 1 := Set.indicator_of_mem hy _
        rw [p1, p2]
      · have p1 : (β γ⁻¹ ⁻¹' B 0).indicator (1 : Y → ℝ) y = 0 :=
          Set.indicator_of_notMem (show y ∉ β γ⁻¹ ⁻¹' B 0 from hy) _
        have p2 : (B 0).indicator (1 : Y → ℝ) (β γ⁻¹ y) = 0 := Set.indicator_of_notMem hy _
        rw [p1, p2]
    obtain ⟨w, hw⟩ := exists_mul h u (d j)
    have u0 : u 0 = ν.real (B 0) := by
      rw [coeff_zero h hm hu1, himage]
      exact (hβ γ⁻¹).measureReal_preimage (hBm 0).nullMeasurableSet
    have w0 := coeff_zero_inter h hm (hBm j) hu1 (hd j) hw
    obtain ⟨E, hE⟩ : ∃ E, E = Finsupp.equivMapDomain (T γ) (c 0) - c j := ⟨_, rfl⟩
    obtain ⟨V, hV⟩ : ∃ V, V = (4 : ℝ) • (u + d j - (2 : ℝ) • w) := ⟨_, rfl⟩
    have h4 : ∑' k, (c 0 ((T γ).symm k) - c j k) ^ 2 = mass Set.univ E := by
      refine tsum_congr fun k => ?_
      have h5 : E k = c 0 ((T γ).symm k) - c j k := by
        rw [hE, sub_apply, Finsupp.equivMapDomain_apply]
      rw [← h5]
      exact (Set.indicator_of_mem (Set.mem_univ k) fun k => E k ^ 2).symm
    have h5 : ∀ y, ev ψ E y ^ 2 = ev ψ V y := by
      intro y
      have h6 : ev ψ (c 0) (β γ⁻¹ y) = 2 * ev ψ u y - 1 := by
        rw [evc, hu, hev, ← hd]
      have h7 : ev ψ V y = 4 * (ev ψ u y + ev ψ (d j) y - 2 * (ev ψ u y * ev ψ (d j) y)) := by
        rw [hV, ev_smul, ev_sub, ev_add, ev_smul, hw]
      rw [hE, ev_sub, hev, h6, h7, evc, ← hd, ← hu1]
      rcases indicator_cases (β γ '' B 0) y with p | p <;> rcases indicator_cases (B j) y with q | q
        <;> rw [p, q] <;> norm_num
    have h6 : V 0 = 4 * (ν.real (B 0) + ν.real (B j) - 2 * ν.real (β γ '' B 0 ∩ B j)) := by
      rw [hV, smul_apply, sub_apply, add_apply, smul_apply, u0, w0,
        d0, smul_eq_mul, smul_eq_mul]
    rw [h4, ← h.integral_ev_sq, integral_congr_ae (ae_of_all _ h5), h.integral_ev, h6]
    have b0 := abs_lt.mp (hself 0)
    have bj := abs_lt.mp (hself j)
    have b0j := abs_lt.mp (hclose γ (Finset.mem_insert_of_mem hγ) 0 j)
    rw [h0] at b0
    rw [hj] at bj
    rw [hγj, Set.inter_self, hj] at b0j
    linarith [b0.1, bj.1, b0j.2]

end Imitate

end BurtonKechris324
