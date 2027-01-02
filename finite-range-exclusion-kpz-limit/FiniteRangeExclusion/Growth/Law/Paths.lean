/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Law.Ramp
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Topology.Metrizable.Uniformity
public import Mathlib.Topology.UniformSpace.CompactConvergence

/-!
# From finitely many places to random continuous functions, and densities

A family of laws that converges is tight.  If the increments at each single time have the same law
under two rules, a compact set of increments that serves for one rule serves for the other.  The
values at one place converge in law, so they stay in a compact set as well, and a function is the
sum of its increments and its value at one place.  So the second family is tight too, without any
estimate.  On a compact set of functions every continuous functional is close to one that looks at
finitely many places only, by the theorem of Stone and Weierstrass.
-/

@[expose] public section


set_option autoImplicit false

open Filter MeasureTheory Set Topology
open scoped BoundedContinuousFunction ENNReal Uniformity

namespace FiniteRangeExclusion.Growth.Law

/-! ### Two general lemmas -/

/-- A sequence of laws that converges leaves little mass outside one compact set. -/
lemma exists_compact_of_tendsto {X : Type} [UniformSpace X] [IsCountablyGenerated (𝓤 X)]
    [CompleteSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    {μ : ℕ → ProbabilityMeasure X} {μ₀ : ProbabilityMeasure X} (h : Tendsto μ atTop (𝓝 μ₀))
    {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ K, IsCompact K ∧ (∀ n, (μ n : Measure X) Kᶜ ≤ δ) ∧ (μ₀ : Measure X) Kᶜ ≤ δ := by
  letI : PseudoMetricSpace X := UniformSpace.pseudoMetricSpace X
  have h1 : IsCompact (insert μ₀ (range μ)) := h.isCompact_insert_range
  have h2 := isTightMeasureSet_of_isCompact_closure h1.closure
  obtain ⟨K, hK, hK'⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 h2 δ hδ
  exact ⟨K, hK, fun n ↦ hK' _ ⟨μ n, Or.inr ⟨n, rfl⟩, rfl⟩, hK' _ ⟨μ₀, Or.inl rfl, rfl⟩⟩

/-- Two bounded functions that are close on a large set have nearly the same mean. -/
lemma abs_integral_sub_le_of_near {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (φ ψ : X →ᵇ ℝ) {K : Set X}
    (hK : MeasurableSet K) {η M : ℝ} (hη : 0 ≤ η) (h : ∀ x ∈ K, |φ x - ψ x| ≤ η)
    (hφ : ∀ x, |φ x| ≤ M) (hψ : ∀ x, |ψ x| ≤ M) :
    |∫ x, φ x ∂μ - ∫ x, ψ x ∂μ| ≤ η + 2 * M * μ.real Kᶜ := by
  have I : Integrable (fun x ↦ 2 * M * Kᶜ.indicator (1 : X → ℝ) x) μ :=
    ((integrable_const (1 : ℝ)).indicator hK.compl).const_mul _
  have e : η + 2 * M * μ.real Kᶜ = ∫ x, (η + 2 * M * Kᶜ.indicator (1 : X → ℝ) x) ∂μ := by
    rw [integral_add (integrable_const η) I, integral_const, probReal_univ, one_smul,
      integral_const_mul, integral_indicator_one hK.compl]
  rw [e, ← integral_sub (φ.integrable μ) (ψ.integrable μ), ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((integrable_const η).add I) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  by_cases hx : x ∈ K
  · rw [indicator_of_notMem (show x ∉ Kᶜ from fun hx' ↦ hx' hx), mul_zero, add_zero]
    exact h x hx
  · rw [indicator_of_mem (show x ∈ Kᶜ from hx), Pi.one_apply, mul_one]
    have h1 := abs_le.1 (hφ x)
    have h2 := abs_le.1 (hψ x)
    exact abs_le.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩

lemma abs_clip_le {M : ℝ} (hM : 0 ≤ M) (t : ℝ) : |clip M t| ≤ M :=
  abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

lemma continuous_clip (M : ℝ) : Continuous (clip M) :=
  continuous_const.max (continuous_const.min continuous_id)

/-! ### Functionals that look at finitely many places -/

variable {J : Type}

/-- The values of the functions `h j` at the places in `S`. -/
def values (S : Finset ℝ) (h : J → C(ℝ, ℝ)) (i : J × S) : ℝ :=
  h i.1 i.2

lemma continuous_value (j : J) (x : ℝ) : Continuous fun h : J → C(ℝ, ℝ) ↦ h j x :=
  (ContinuousEvalConst.continuous_eval_const x).comp (continuous_apply j)

lemma continuous_values (S : Finset ℝ) : Continuous (values (J := J) S) :=
  continuous_pi fun i ↦ continuous_value i.1 i.2

/-- The value of the function number `i.1` at the place `i.2`. -/
def value (i : J × ℝ) : C(J → C(ℝ, ℝ), ℝ) :=
  ⟨fun h ↦ h i.1 i.2, continuous_value i.1 i.2⟩

/-- A polynomial in the values looks at finitely many places only. -/
lemma exists_values_eq {g : C(J → C(ℝ, ℝ), ℝ)}
    (hg : g ∈ Algebra.adjoin ℝ (range (value (J := J)))) :
    ∃ (S : Finset ℝ) (ψ : (J × S → ℝ) → ℝ), Continuous ψ ∧ ∀ h, g h = ψ (values S h) := by
  classical
  induction hg using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact ⟨{i.2}, fun z ↦ z (i.1, ⟨i.2, Finset.mem_singleton_self _⟩), continuous_apply _,
      fun h ↦ rfl⟩
  | algebraMap r =>
    refine ⟨∅, fun _ ↦ r, continuous_const, fun h ↦ ?_⟩
    simp [Algebra.algebraMap_eq_smul_one]
  | add x y hx hy ihx ihy =>
    obtain ⟨S, ψ, hψ, e⟩ := ihx
    obtain ⟨S', ψ', hψ', e'⟩ := ihy
    exact ⟨S ∪ S', fun z ↦ ψ (fun i ↦ z (i.1, ⟨i.2, Finset.mem_union_left _ i.2.2⟩)) +
      ψ' (fun i ↦ z (i.1, ⟨i.2, Finset.mem_union_right _ i.2.2⟩)),
      (hψ.comp (continuous_pi fun i ↦ continuous_apply _)).add
        (hψ'.comp (continuous_pi fun i ↦ continuous_apply _)),
      fun h ↦ congrArg₂ (· + ·) (e h) (e' h)⟩
  | mul x y hx hy ihx ihy =>
    obtain ⟨S, ψ, hψ, e⟩ := ihx
    obtain ⟨S', ψ', hψ', e'⟩ := ihy
    exact ⟨S ∪ S', fun z ↦ ψ (fun i ↦ z (i.1, ⟨i.2, Finset.mem_union_left _ i.2.2⟩)) *
      ψ' (fun i ↦ z (i.1, ⟨i.2, Finset.mem_union_right _ i.2.2⟩)),
      (hψ.comp (continuous_pi fun i ↦ continuous_apply _)).mul
        (hψ'.comp (continuous_pi fun i ↦ continuous_apply _)),
      fun h ↦ congrArg₂ (· * ·) (e h) (e' h)⟩

/-- On a compact set a bounded continuous functional is close to a function of finitely many values
with the same bound. -/
lemma exists_values_near (φ : C(J → C(ℝ, ℝ), ℝ)) {M : ℝ} (hφ : ∀ h, |φ h| ≤ M)
    {K : Set (J → C(ℝ, ℝ))} (hK : IsCompact K) {η : ℝ} (hη : 0 < η) :
    ∃ (S : Finset ℝ) (ψ : (J × S → ℝ) → ℝ), Continuous ψ ∧
      ∀ h ∈ K, |φ h - clip M (ψ (values S h))| ≤ η := by
  have hA : (Algebra.adjoin ℝ (range (value (J := J)))).SeparatesPoints := by
    intro x y hxy
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hxy
    obtain ⟨t, ht⟩ := DFunLike.ne_iff.1 hj
    exact ⟨fun h ↦ h j t, ⟨value (j, t), Algebra.subset_adjoin ⟨(j, t), rfl⟩, rfl⟩, ht⟩
  obtain ⟨g, hg, hgK⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints hA φ hK hη
  obtain ⟨S, ψ, hψ, e⟩ := exists_values_eq hg
  refine ⟨S, ψ, hψ, fun h hh ↦ ?_⟩
  have h1 : |φ h - ψ (values S h)| ≤ η := by
    rw [← e h, abs_sub_comm, ← Real.norm_eq_abs]
    exact (hgK h hh).le
  have h2 := abs_clip_sub_clip_le M (φ h) (ψ (values S h))
  rw [clip_of_abs_le (hφ h)] at h2
  exact h2.trans h1

/-! ### Tightness from the increments -/

/-- The increments of the function number `j`, from the place `0` on. -/
def increments (j : J) (h : J → C(ℝ, ℝ)) : C(ℝ, ℝ) :=
  h j - ContinuousMap.const ℝ (h j 0)

lemma continuous_increments (j : J) : Continuous (increments j) :=
  (continuous_apply j).sub (ContinuousMap.continuous_const'.comp (continuous_value j 0))

section Tight

variable [Fintype J] [MeasurableSpace C(ℝ, ℝ)] [BorelSpace C(ℝ, ℝ)]

/-- One compact set carries nearly the whole mass of all late members of the family. -/
lemma exists_compact_paths {P P' : ℕ → ProbabilityMeasure (J → C(ℝ, ℝ))}
    {Q : ProbabilityMeasure (J → C(ℝ, ℝ))} (hP' : Tendsto P' atTop (𝓝 Q))
    (hinc : ∀ᶠ n in atTop, ∀ j, (P n : Measure (J → C(ℝ, ℝ))).map (increments j) =
      (P' n : Measure (J → C(ℝ, ℝ))).map (increments j))
    (hfd : ∀ (S : Finset ℝ) (φ : (J × S → ℝ) →ᵇ ℝ),
      Tendsto (fun n ↦ ∫ h, φ (values S h) ∂(P n : Measure (J → C(ℝ, ℝ)))) atTop
        (𝓝 (∫ h, φ (values S h) ∂(Q : Measure (J → C(ℝ, ℝ))))))
    {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ K : Set (J → C(ℝ, ℝ)), IsCompact K ∧
      (∀ᶠ n in atTop, (P n : Measure (J → C(ℝ, ℝ))) Kᶜ ≤ (Fintype.card J + 1) * δ) ∧
      (Q : Measure (J → C(ℝ, ℝ))) Kᶜ ≤ (Fintype.card J + 1) * δ := by
  obtain ⟨K₁, hK₁, hP₁, hQ₁⟩ := exists_compact_of_tendsto hP' hδ
  have hv : Measurable (values (J := J) {0}) := (continuous_values {0}).measurable
  have h0 : Tendsto (fun n ↦ (P n).map hv.aemeasurable) atTop (𝓝 (Q.map hv.aemeasurable)) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro φ
    have e : ∀ μ : ProbabilityMeasure (J → C(ℝ, ℝ)),
        ∫ z, φ z ∂(μ.map hv.aemeasurable : Measure (J × ({0} : Finset ℝ) → ℝ)) =
          ∫ h, φ (values {0} h) ∂(μ : Measure (J → C(ℝ, ℝ))) := fun μ ↦
      integral_map hv.aemeasurable φ.continuous.aestronglyMeasurable
    simp only [e]
    exact hfd {0} φ
  obtain ⟨K₀, hK₀, hP₀, hQ₀⟩ := exists_compact_of_tendsto h0 hδ
  let Φ : (J → C(ℝ, ℝ)) × (J × ({0} : Finset ℝ) → ℝ) → J → C(ℝ, ℝ) :=
    fun q j ↦ q.1 j + ContinuousMap.const ℝ (q.2 (j, ⟨0, Finset.mem_singleton_self 0⟩))
  have hΦ : Continuous Φ := continuous_pi fun j ↦
    ((continuous_apply j).comp continuous_fst).add
      (ContinuousMap.continuous_const'.comp ((continuous_apply _).comp continuous_snd))
  have cover : ∀ μ : Measure (J → C(ℝ, ℝ)),
      (∀ j, μ (increments j ⁻¹' (increments j '' K₁)ᶜ) ≤ δ) → μ (values {0} ⁻¹' K₀ᶜ) ≤ δ →
      μ (Φ '' ((univ.pi fun j ↦ increments j '' K₁) ×ˢ K₀))ᶜ ≤ (Fintype.card J + 1) * δ := by
    intro μ h1 h2
    have hsub : (Φ '' ((univ.pi fun j ↦ increments j '' K₁) ×ˢ K₀))ᶜ ⊆
        (⋃ j, increments j ⁻¹' (increments j '' K₁)ᶜ) ∪ values {0} ⁻¹' K₀ᶜ := by
      intro h hh
      by_contra hcon
      rw [mem_union, not_or, mem_iUnion, not_exists] at hcon
      refine hh ⟨(fun j ↦ increments j h, values {0} h),
        ⟨fun j _ ↦ not_not.1 (hcon.1 j), not_not.1 hcon.2⟩, ?_⟩
      funext j
      ext x
      exact sub_add_cancel (h j x) (h j 0)
    calc μ (Φ '' ((univ.pi fun j ↦ increments j '' K₁) ×ˢ K₀))ᶜ
        ≤ μ (⋃ j, increments j ⁻¹' (increments j '' K₁)ᶜ) + μ (values {0} ⁻¹' K₀ᶜ) :=
          (measure_mono hsub).trans (measure_union_le _ _)
      _ ≤ (∑ _j : J, δ) + δ :=
          add_le_add ((measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun j _ ↦ h1 j)) h2
      _ = (Fintype.card J + 1) * δ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, add_mul, one_mul]
  have hcl : ∀ j, MeasurableSet (increments j '' K₁)ᶜ := fun j ↦
    (hK₁.image (continuous_increments j)).measurableSet.compl
  have himg : ∀ (μ : Measure (J → C(ℝ, ℝ))) (j : J),
      μ (increments j ⁻¹' (increments j '' K₁)ᶜ) ≤ μ K₁ᶜ := fun μ j ↦
    measure_mono fun h hh hmem ↦ hh ⟨h, hmem, rfl⟩
  have hval : ∀ μ : ProbabilityMeasure (J → C(ℝ, ℝ)),
      (μ.map hv.aemeasurable : Measure (J × ({0} : Finset ℝ) → ℝ)) K₀ᶜ =
        (μ : Measure (J → C(ℝ, ℝ))) (values {0} ⁻¹' K₀ᶜ) := fun μ ↦
    Measure.map_apply hv hK₀.measurableSet.compl
  refine ⟨Φ '' ((univ.pi fun j ↦ increments j '' K₁) ×ˢ K₀),
    ((isCompact_univ_pi fun j ↦ hK₁.image (continuous_increments j)).prod hK₀).image hΦ, ?_,
    cover Q (fun j ↦ (himg _ j).trans hQ₁) (by rw [← hval]; exact hQ₀)⟩
  filter_upwards [hinc] with n hn
  refine cover (P n) (fun j ↦ ?_) (by rw [← hval]; exact hP₀ n)
  rw [← Measure.map_apply (continuous_increments j).measurable (hcl j), hn j,
    Measure.map_apply (continuous_increments j).measurable (hcl j)]
  exact (himg _ j).trans (hP₁ n)

/-- `LawOfPaths` for sequences. -/
lemma tendsto_paths {P P' : ℕ → ProbabilityMeasure (J → C(ℝ, ℝ))}
    {Q : ProbabilityMeasure (J → C(ℝ, ℝ))} (hP' : Tendsto P' atTop (𝓝 Q))
    (hinc : ∀ᶠ n in atTop, ∀ j, (P n : Measure (J → C(ℝ, ℝ))).map (increments j) =
      (P' n : Measure (J → C(ℝ, ℝ))).map (increments j))
    (hfd : ∀ (S : Finset ℝ) (φ : (J × S → ℝ) →ᵇ ℝ),
      Tendsto (fun n ↦ ∫ h, φ (values S h) ∂(P n : Measure (J → C(ℝ, ℝ)))) atTop
        (𝓝 (∫ h, φ (values S h) ∂(Q : Measure (J → C(ℝ, ℝ)))))) :
    Tendsto P atTop (𝓝 Q) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro φ
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  have hM : 0 ≤ ‖φ‖ := norm_nonneg φ
  have hφ : ∀ h, |φ h| ≤ ‖φ‖ := fun h ↦ φ.norm_coe_le_norm h
  obtain ⟨d, hd, hd'⟩ : ∃ d : ℝ, 0 < d ∧ 2 * ‖φ‖ * ((Fintype.card J + 1) * d) ≤ ε / 8 := by
    have hA : (0 : ℝ) < (‖φ‖ + 1) * (Fintype.card J + 1) := by positivity
    refine ⟨ε / 16 / ((‖φ‖ + 1) * (Fintype.card J + 1)), by positivity, ?_⟩
    set d : ℝ := ε / 16 / ((‖φ‖ + 1) * (Fintype.card J + 1)) with hdd
    have h1 : d * ((‖φ‖ + 1) * (Fintype.card J + 1)) = ε / 16 := div_mul_cancel₀ _ hA.ne'
    have h2 : 0 ≤ (Fintype.card J + 1) * d := by positivity
    have h3 : (‖φ‖ + 1) * ((Fintype.card J + 1) * d) = ε / 16 := by
      rw [← h1]
      ring
    linarith
  obtain ⟨K, hK, hPK, hQK⟩ := exists_compact_paths hP' hinc hfd (ENNReal.ofReal_pos.2 hd)
  obtain ⟨S, ψ, hψ, hψK⟩ := exists_values_near φ.toContinuousMap (M := ‖φ‖) hφ hK
    (show (0 : ℝ) < ε / 8 by positivity)
  let Ψ : (J × S → ℝ) →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun z ↦ clip ‖φ‖ (ψ z)) ((continuous_clip _).comp hψ) ‖φ‖ fun z ↦ abs_clip_le hM _
  let Ψ' : (J → C(ℝ, ℝ)) →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun h ↦ clip ‖φ‖ (ψ (values S h)))
    ((continuous_clip _).comp (hψ.comp (continuous_values S))) ‖φ‖ fun h ↦ abs_clip_le hM _
  have near : ∀ μ : ProbabilityMeasure (J → C(ℝ, ℝ)),
      (μ : Measure (J → C(ℝ, ℝ))) Kᶜ ≤ (Fintype.card J + 1) * ENNReal.ofReal d →
      |∫ h, φ h ∂(μ : Measure (J → C(ℝ, ℝ))) - ∫ h, Ψ (values S h) ∂(μ : Measure (J → C(ℝ, ℝ)))| ≤
        ε / 4 := by
    intro μ hμ
    have h1 : (μ : Measure (J → C(ℝ, ℝ))).real Kᶜ ≤ (Fintype.card J + 1) * d := by
      refine ENNReal.toReal_le_of_le_ofReal (by positivity) (hμ.trans (le_of_eq ?_))
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one,
        ENNReal.ofReal_natCast, ENNReal.ofReal_one]
    have h2 := abs_integral_sub_le_of_near (μ : Measure (J → C(ℝ, ℝ))) φ Ψ' hK.measurableSet
      (show (0 : ℝ) ≤ ε / 8 by positivity) hψK hφ fun h ↦ abs_clip_le hM _
    have h3 : 2 * ‖φ‖ * (μ : Measure (J → C(ℝ, ℝ))).real Kᶜ ≤
        2 * ‖φ‖ * ((Fintype.card J + 1) * d) := mul_le_mul_of_nonneg_left h1 (by positivity)
    change |∫ h, φ h ∂(μ : Measure (J → C(ℝ, ℝ))) - ∫ h, Ψ' h ∂(μ : Measure (J → C(ℝ, ℝ)))| ≤ ε / 4
    linarith
  filter_upwards [hPK, Metric.tendsto_nhds.1 (hfd S Ψ) (ε / 2) (by positivity)] with n h1 h2
  have k1 := abs_le.1 (near (P n) h1)
  have k2 := abs_le.1 (near Q hQK)
  rw [Real.dist_eq] at h2 ⊢
  have k3 := abs_lt.1 h2
  exact abs_lt.2 ⟨by linarith [k1.1, k2.2, k3.1], by linarith [k1.2, k2.1, k3.2]⟩

end Tight

/-- See `LawOfPaths`. -/
theorem lawOfPaths : LawOfPaths := by
  intro Θ J _ _ _ l _ P P' Q hP' hinc hfd
  refine tendsto_of_seq_tendsto fun x hx ↦ ?_
  exact tendsto_paths (P := P ∘ x) (P' := P' ∘ x) (hP'.comp hx) (hx.eventually hinc)
    fun S φ ↦ (hfd S φ).comp hx

/-- See `LawWithDensity`. -/
theorem lawWithDensity : LawWithDensity := by
  intro Θ X _ _ _ l P Q ρ φ h hρ
  have h1 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 h
  exact (h1 (ρ * φ)).div (h1 ρ) hρ

end FiniteRangeExclusion.Growth.Law
