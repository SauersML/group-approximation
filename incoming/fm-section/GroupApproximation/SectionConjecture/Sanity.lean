import GroupApproximation.SectionConjecture.Defs
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# A check of the definitions: compact groups are sofic

The definition of a sofic locally compact group in `Defs.lean` can be satisfied: a compact group is a
local space over itself by right translations, the Haar measure is its canonical measure, and
`G[U] = G` for every open `U` which contains `1`.
-/

set_option linter.unusedSectionVars false

namespace SectionConjecture

open MeasureTheory Set Topology Filter

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- A topological group acts on itself by right translations. -/
def rightTranslation : PartialRightAction G G where
  dom := univ
  act p g := p * g
  isOpen_dom := isOpen_univ
  continuousOn_act := continuous_mul.continuousOn
  one_mem _ := mem_univ _
  act_one := mul_one
  inv_mem _ _ _ := mem_univ _
  act_inv p g _ := mul_inv_cancel_right p g
  act_mul p g h _ _ _ := (mul_assoc p g h).symm

variable {G}

theorem rightTranslation_isHomeoOn (p : G) {O : Set G} (hO : IsOpen O) (h1 : 1 ∈ O) :
    (rightTranslation G).IsHomeoOn p O where
  mem_dom _ _ := mem_univ _
  isOpenEmbedding := (Homeomorph.mulLeft p).isOpenEmbedding.comp hO.isOpenEmbedding_subtypeVal
  mem_image := ⟨1, h1, mul_one p⟩

theorem rightTranslation_isHomogeneous : (rightTranslation G).IsHomogeneous := fun p ↦
  ⟨univ, isOpen_univ, mem_univ 1, rightTranslation_isHomeoOn p isOpen_univ (mem_univ 1)⟩

theorem rightTranslation_core {U : Set G} (hU : IsOpen U) (h1 : 1 ∈ U) :
    (rightTranslation G).core U = univ :=
  eq_univ_of_forall fun p ↦ ⟨fun _ _ _ _ _ ↦
    ⟨mem_univ _, mem_univ _, mem_univ _, mul_assoc p _ _⟩, rightTranslation_isHomeoOn p hU h1⟩

/-- The Haar measure is the canonical measure of the group over itself. -/
theorem rightTranslation_isCanonicalMeasure [LocallyCompactSpace G] [MeasurableSpace G]
    [BorelSpace G] : (rightTranslation G).IsCanonicalMeasure (Measure.haar : Measure G) := by
  intro p O _ _ _ B _ hB
  have h : {g : G | g ∈ O ∧ (rightTranslation G).act p g ∈ B} = (fun g ↦ p * g) ⁻¹' B := by
    ext g
    refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
    obtain ⟨g', hg', h2⟩ := hB h
    have h3 : p * g' = p * g := h2
    rwa [← mul_left_cancel h3]
  rw [h, measure_preimage_mul]

/-- **Compact groups are sofic** in the sense of Bowen and Burton. -/
theorem isSofic_of_compactSpace [T2Space G] [CompactSpace G] [SecondCountableTopology G]
    [m : MeasurableSpace G] [hm : BorelSpace G] : IsSofic G := by
  obtain rfl : m = borel G := hm.measurable_eq
  letI : MeasurableSpace G := borel G
  haveI : BorelSpace G := ⟨rfl⟩
  let M : LocalGSpace G := ⟨G, rightTranslation G, rightTranslation_isHomogeneous⟩
  refine ⟨fun _ ↦ M, fun _ ↦ univ, fun n ↦ 1 / ((n : ℝ) + 1), fun _ ↦ ⟨(1 : G)⟩,
    fun _ ↦ ⟨isOpen_univ, isClosed_closure.isCompact⟩, monotone_const, iUnion_const _,
    fun n ↦ by positivity, fun a b h ↦ ?_, tendsto_one_div_add_atTop_nhds_zero_nat, fun n ↦ ?_⟩
  · have h1 : (a : ℝ) ≤ b := by exact_mod_cast h
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  · refine ⟨(Measure.haar : Measure G), rightTranslation_isCanonicalMeasure,
      isCompact_univ.measure_lt_top, ?_⟩
    have h1 : M.α.core univ = univ := rightTranslation_core isOpen_univ (mem_univ (1 : G))
    change ENNReal.ofReal _ * (Measure.haar : Measure G) univ ≤
      (Measure.haar : Measure G) (M.α.core univ)
    rw [h1]
    refine mul_le_of_le_one_left' (ENNReal.ofReal_le_one.mpr ?_)
    have h2 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith

end SectionConjecture
