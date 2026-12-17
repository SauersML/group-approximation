/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import SoficSectionConjecture.Solution

/-!
# Checks of the definitions

The definition of a sofic locally compact group in `Defs.lean` can be satisfied: a compact group is
a local space over itself by right translations, the Haar measure is its canonical measure, and
`G[U] = G` for every open `U` which contains `1`.

The second part shows for each definition a case where it fails. A group which is not sofic, and a
relation which is sofic, are in `Solution.lean`.
-/

@[expose] public noncomputable section

namespace SoficSectionConjecture

namespace ModelTests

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

/-! ### Cases where a definition fails -/

/-- The measure `0` is not the canonical measure of a group over itself. -/
theorem not_isCanonicalMeasure_zero [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] :
    ¬(rightTranslation G).IsCanonicalMeasure (0 : Measure G) := by
  intro h
  have h1 := h 1 univ isOpen_univ (mem_univ 1)
    (rightTranslation_isHomeoOn 1 isOpen_univ (mem_univ 1)) univ MeasurableSet.univ
    fun g _ ↦ ⟨g, mem_univ g, one_mul g⟩
  have h2 : {g : G | g ∈ (univ : Set G) ∧ (rightTranslation G).act 1 g ∈ (univ : Set G)} = univ :=
    eq_univ_of_forall fun g ↦ ⟨mem_univ g, mem_univ _⟩
  rw [h2, FunLike.coe_zero, Pi.zero_apply] at h1
  exact (isOpen_univ.measure_pos (Measure.haar : Measure G) ⟨1, mem_univ 1⟩).ne h1

variable (G) in
/-- The trivial partial action on a point. -/
def trivialAction : PartialRightAction G PUnit where
  dom := univ
  act _ _ := PUnit.unit
  isOpen_dom := isOpen_univ
  continuousOn_act := continuous_const.continuousOn
  one_mem _ := mem_univ _
  act_one _ := rfl
  inv_mem _ _ _ := mem_univ _
  act_inv _ _ _ := rfl
  act_mul _ _ _ _ _ _ := rfl

/-- If the trivial action on a point is homogeneous, then the group is discrete. -/
theorem discreteTopology_of_trivialAction (h : (trivialAction G).IsHomogeneous) :
    DiscreteTopology G := by
  obtain ⟨O, hO, h1, hh⟩ := h PUnit.unit
  have h2 : O = {1} := by
    have hinj : ∀ x y : O, x = y := fun x y ↦ hh.isOpenEmbedding.injective rfl
    exact Subset.antisymm (fun g hg ↦ congrArg Subtype.val (hinj ⟨g, hg⟩ ⟨1, h1⟩))
      (singleton_subset_iff.mpr h1)
  exact discreteTopology_of_isOpen_singleton_one (h2 ▸ hO)

/-- The point is not in the core of the whole group for the trivial action. -/
theorem trivialAction_core [Nontrivial G] : (trivialAction G).core univ = ∅ := by
  refine eq_empty_of_forall_notMem fun p hp ↦ ?_
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  have hinj : ∀ x y : (univ : Set G), x = y := fun x y ↦ hp.2.isOpenEmbedding.injective rfl
  exact hg (congrArg Subtype.val (hinj ⟨g, mem_univ g⟩ ⟨1, mem_univ 1⟩))

/-- The empty set is not a complete lacunary section. -/
theorem not_isCompleteLacunarySection_empty {X : Type*} [MeasurableSpace X] [MulAction G X]
    (μ : Measure X) [IsProbabilityMeasure μ] (U : Set G) :
    ¬IsCompleteLacunarySection μ U (∅ : Set X) := by
  intro h
  obtain ⟨x, g, s, hs, -⟩ := h.conull.exists
  exact hs

/-- In a relation which contains the diagonal, the identity is a partial isomorphism; in the
relation of equality, the exchange of two points is not. -/
theorem isPartialIsomorphism_refl {S : Type*} [MeasurableSpace S] {R : S → S → Prop}
    (hR : ∀ x, R x x) : IsPartialIsomorphism R (PEquiv.refl S) where
  measurable_preimage B hB := by
    have h : {x | ∃ y ∈ B, PEquiv.refl S x = some y} = B := by
      ext x
      simp
    rwa [h]
  measurable_image A hA := by
    have h : {y | ∃ x ∈ A, PEquiv.refl S x = some y} = A := by
      ext x
      simp
    rwa [h]
  rel x y h := by
    rw [PEquiv.refl_apply, Option.some_inj] at h
    exact h ▸ hR x

theorem not_isPartialIsomorphism_single :
    ¬IsPartialIsomorphism (fun x y : Bool ↦ x = y) (PEquiv.single true false) := fun h ↦
  Bool.noConfusion (h.rel true false (PEquiv.single_apply true false))

/-- A relation which is not reflexive is not an orbit relation. -/
theorem not_isFreeOrbitRelation_false (ν : Measure Unit) :
    ¬IsFreeOrbitRelationOfResiduallyFinite ν fun _ _ ↦ False := by
  rintro ⟨Γ, _, _, _, _, -, -, h⟩
  exact (h () ()).mpr ⟨1, one_smul Γ ()⟩

/-- **A relation which does not preserve the measure is not sofic**: two related points, of which
only one has positive measure. -/
theorem not_isSoficRelation_dirac :
    ¬IsSoficRelation (Measure.dirac true) fun _ _ : Bool ↦ True := by
  classical
  intro h
  let a : Bool ≃. Bool := PEquiv.single true false
  let b : Bool ≃. Bool := PEquiv.single false true
  have hab : a.trans b = PEquiv.single true true := PEquiv.single_trans_single _ _ _
  have hba : b.trans a = PEquiv.single false false := PEquiv.single_trans_single _ _ _
  obtain ⟨V, _, _, Θ, hmul, htr⟩ := h {a, b, a.trans b, b.trans a}
    (fun φ _ ↦ ⟨fun _ _ ↦ .of_discrete, fun _ _ ↦ .of_discrete, fun _ _ _ ↦ trivial⟩) (1 / 5)
    (by norm_num)
  have hn : (0 : ℝ) < Nat.card V := by exact_mod_cast Nat.card_pos
  have h1 := hmul a (by simp) b (by simp)
  have h2 := hmul b (by simp) a (by simp)
  have h3 := htr (a.trans b) (by simp)
  have h4 := htr (b.trans a) (by simp)
  have m1 : (Measure.dirac true : Measure Bool) {x | a.trans b x = some x} = 1 :=
    Measure.dirac_apply_of_mem (by rw [hab]; exact PEquiv.single_apply true true)
  have m2 : (Measure.dirac true : Measure Bool) {x | b.trans a x = some x} = 0 := by
    rw [Measure.dirac_apply' true .of_discrete, indicator_of_notMem]
    rw [hba]
    intro hx
    have hx' : PEquiv.single false false true = some true := hx
    rw [PEquiv.single_apply_of_ne Bool.false_ne_true] at hx'
    exact Option.some_ne_none true hx'.symm
  have m3 : (Measure.dirac true : Measure Bool) univ = 1 :=
    Measure.dirac_apply_of_mem (mem_univ true)
  rw [m1, m3, ENNReal.toReal_one, div_one, abs_le] at h3
  rw [m2, m3, ENNReal.toReal_zero, zero_div, sub_zero, abs_le] at h4
  -- the points which come back under `a` and then `b`, and under `b` and then `a`
  let A : Set V := {v | (Θ a).trans (Θ b) v = some v}
  let B : Set V := {v | (Θ b).trans (Θ a) v = some v}
  have hAB : A.ncard ≤ B.ncard := by
    have hw : ∀ v ∈ A, ∃ w, Θ a v = some w ∧ Θ b w = some v := fun v hv ↦
      (PEquiv.trans_eq_some _ _ _ _).mp hv
    refine ncard_le_ncard_of_injOn (fun v ↦ (Θ a v).getD v) (fun v hv ↦ ?_) (fun v hv v' hv' e ↦ ?_)
      (toFinite B)
    · obtain ⟨w, hw1, hw2⟩ := hw v hv
      change (Θ b).trans (Θ a) ((Θ a v).getD v) = some ((Θ a v).getD v)
      rw [hw1, Option.getD_some]
      exact (PEquiv.trans_eq_some _ _ _ _).mpr ⟨v, hw2, hw1⟩
    · obtain ⟨w, hw1, hw2⟩ := hw v hv
      obtain ⟨w', hw1', hw2'⟩ := hw v' hv'
      have e' : (Θ a v).getD v = (Θ a v').getD v' := e
      rw [hw1, hw1', Option.getD_some, Option.getD_some] at e'
      rw [← e', hw2] at hw2'
      exact Option.some_inj.mp hw2'
  have hA : ({v | Θ (a.trans b) v = some v}.ncard : ℝ) ≤
      {v | Θ (a.trans b) v ≠ (Θ a).trans (Θ b) v}.ncard + A.ncard := by
    have hs : {v | Θ (a.trans b) v = some v} ⊆
        {v | Θ (a.trans b) v ≠ (Θ a).trans (Θ b) v} ∪ A := by
      intro v hv
      by_cases hv' : Θ (a.trans b) v = (Θ a).trans (Θ b) v
      · exact Or.inr (hv'.symm.trans hv)
      · exact Or.inl hv'
    exact_mod_cast (ncard_le_ncard hs (toFinite _)).trans (ncard_union_le _ _)
  have hB : (B.ncard : ℝ) ≤ {v | Θ (b.trans a) v ≠ (Θ b).trans (Θ a) v}.ncard +
      {v | Θ (b.trans a) v = some v}.ncard := by
    have hs : B ⊆ {v | Θ (b.trans a) v ≠ (Θ b).trans (Θ a) v} ∪
        {v | Θ (b.trans a) v = some v} := by
      intro v hv
      by_cases hv' : Θ (b.trans a) v = (Θ b).trans (Θ a) v
      · exact Or.inr (hv'.trans hv)
      · exact Or.inl hv'
    exact_mod_cast (ncard_le_ncard hs (toFinite _)).trans (ncard_union_le _ _)
  have hAB' : (A.ncard : ℝ) ≤ B.ncard := by exact_mod_cast hAB
  have h5 : (4 / 5 : ℝ) * Nat.card V ≤ {v | Θ (a.trans b) v = some v}.ncard := by
    rw [← le_div_iff₀ hn]
    linarith [h3.1]
  have h6 : ({v | Θ (b.trans a) v = some v}.ncard : ℝ) ≤ 1 / 5 * Nat.card V := by
    rw [← div_le_iff₀ hn]
    exact h4.2
  linarith

end ModelTests

end SoficSectionConjecture
