/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import FiniteRangeExclusion.Growth.Neighbours.Path

/-!
# Rules with neighbours on the line: the path is measurable

Let the rings `R ω` depend on a point `ω` of a measurable space, such that for each place and all
times `a`, `b` it is a measurable question whether the place rings after `a` and up to `b`
(`Observable`).  Then the values that one gets by going back at most `n` rings are measurable, in
the time and in `ω` together (`measurable_stage`).

If almost all `R ω` are sparse, then each value of the path is the limit of these, so it is
measurable up to a set of measure zero (`aemeasurable_course`).  This holds for all clocks, and also
if only the clocks in some set of places are used (`Observable.only`).
-/

@[expose] public section


set_option autoImplicit false

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace FiniteRangeExclusion.Growth.Neighbours

variable {Ω V : Type*} [MeasurableSpace Ω] {R : Ω → ℤ → ℝ≥0 → Prop}

/-- Whether the place `i` rings after `a` and up to `b` is a measurable question. -/
def Observable (R : Ω → ℤ → ℝ≥0 → Prop) : Prop :=
  ∀ (i : ℤ) (a b : ℝ≥0), MeasurableSet {ω | ∃ r, a < r ∧ r ≤ b ∧ R ω i r}

theorem Observable.only (hR : Observable R) (Λ : Set ℤ) : Observable fun ω ↦ only Λ (R ω) := by
  intro i a b
  have goal : MeasurableSet {ω | ∃ r, a < r ∧ r ≤ b ∧ Neighbours.only Λ (R ω) i r} := by
    by_cases h : i ∈ Λ
    · have e : {ω | ∃ r, a < r ∧ r ≤ b ∧ Neighbours.only Λ (R ω) i r} =
          {ω | ∃ r, a < r ∧ r ≤ b ∧ R ω i r} := by
        ext ω
        constructor
        · rintro ⟨r, h₁, h₂, h₃⟩
          exact ⟨r, h₁, h₂, h₃.2⟩
        · rintro ⟨r, h₁, h₂, h₃⟩
          exact ⟨r, h₁, h₂, h, h₃⟩
      rw [e]
      exact hR i a b
    · have e : {ω | ∃ r, a < r ∧ r ≤ b ∧ Neighbours.only Λ (R ω) i r} = ∅ := by
        refine eq_empty_of_forall_notMem ?_
        rintro ω ⟨r, _, _, h₃⟩
        exact h h₃.1
      rw [e]
      exact MeasurableSet.empty
  exact goal

/-! ### The time of the last ring -/

/-- The time of the last ring before a time is measurable in this time and in `ω` together. -/
theorem measurable_last (hR : Observable R) (i : ℤ) :
    Measurable fun z : ℝ≥0 × Ω ↦ sSup {r | r < z.1 ∧ R z.2 i r} := by
  refine measurable_of_Ioi fun a ↦ ?_
  have e : (fun z : ℝ≥0 × Ω ↦ sSup {r | r < z.1 ∧ R z.2 i r}) ⁻¹' Ioi a =
      ⋃ q : ℚ, {z : ℝ≥0 × Ω | Real.toNNReal q < z.1} ∩
        {z : ℝ≥0 × Ω | ∃ r, a < r ∧ r ≤ Real.toNNReal q ∧ R z.2 i r} := by
    ext z
    have hb : BddAbove {r | r < z.1 ∧ R z.2 i r} := ⟨z.1, fun r hr ↦ hr.1.le⟩
    refine (lt_csSup_iff' hb).trans ?_
    rw [mem_iUnion]
    constructor
    · rintro ⟨r, ⟨h₁, h₂⟩, h₃⟩
      obtain ⟨q, -, h₄, h₅⟩ := (NNReal.lt_iff_exists_rat_btwn r z.1).1 h₁
      exact ⟨q, h₅, r, h₃, h₄.le, h₂⟩
    · rintro ⟨q, h₁, r, h₂, h₃, h₄⟩
      exact ⟨r, ⟨lt_of_le_of_lt h₃ h₁, h₄⟩, h₂⟩
  rw [e]
  exact MeasurableSet.iUnion fun q ↦ (measurableSet_lt measurable_const measurable_fst).inter
    (measurable_snd (hR i a (Real.toNNReal q)))

/-- The time of the last ring up to a fixed time is measurable. -/
theorem measurable_last_le (hR : Observable R) (i : ℤ) (t : ℝ≥0) :
    Measurable fun ω ↦ sSup {r | r ≤ t ∧ R ω i r} := by
  refine measurable_of_Ioi fun a ↦ ?_
  have e : (fun ω ↦ sSup {r | r ≤ t ∧ R ω i r}) ⁻¹' Ioi a =
      {ω | ∃ r, a < r ∧ r ≤ t ∧ R ω i r} := by
    ext ω
    have hb : BddAbove {r | r ≤ t ∧ R ω i r} := ⟨t, fun r hr ↦ hr.1⟩
    refine (lt_csSup_iff' hb).trans ?_
    constructor
    · rintro ⟨r, ⟨h₁, h₂⟩, h₃⟩
      exact ⟨r, h₃, h₁, h₂⟩
    · rintro ⟨r, h₁, h₂, h₃⟩
      exact ⟨r, ⟨h₂, h₃⟩, h₁⟩
  rw [e]
  exact hR i a t

/-! ### The path -/

variable [MeasurableSpace V] [Countable V] [MeasurableSingletonClass V]
  {u : ℤ → V → V → V → V} {x₀ : ℤ → V}

/-- One step back, for measurable values just before the last ring. -/
theorem measurable_after {Z : Type*} [MeasurableSpace Z] {G : Z → ℝ≥0 → ℤ → V} {S : Z → Set ℝ≥0}
    {i : ℤ} (hS : Measurable fun z ↦ sSup (S z))
    (hG : ∀ j, Measurable fun z ↦ G z (sSup (S z)) j) :
    Measurable fun z ↦ after u x₀ (G z) (S z) i := by
  have h₁ : Measurable fun p : V × V × V ↦ u i p.1 p.2.1 p.2.2 := measurable_of_countable _
  have h₂ : Measurable fun z ↦ move u (G z (sSup (S z))) i :=
    h₁.comp ((hG (i - 1)).prodMk ((hG i).prodMk (hG (i + 1))))
  change Measurable fun z ↦ if 0 < sSup (S z) then move u (G z (sSup (S z))) i else x₀ i
  exact Measurable.ite (measurableSet_lt measurable_const hS) h₂ measurable_const

theorem measurable_stage (hR : Observable R) (n : ℕ) : ∀ i : ℤ,
    Measurable fun z : ℝ≥0 × Ω ↦ stage u x₀ (R z.2) n z.1 i := by
  induction n with
  | zero =>
    intro i
    change Measurable fun _ : ℝ≥0 × Ω ↦ x₀ i
    exact measurable_const
  | succ n ih =>
    intro i
    have h := measurable_last hR i
    change Measurable fun z : ℝ≥0 × Ω ↦
      after u x₀ (stage u x₀ (R z.2) n) {r | r < z.1 ∧ R z.2 i r} i
    exact measurable_after (G := fun z : ℝ≥0 × Ω ↦ stage u x₀ (R z.2) n)
      (S := fun z : ℝ≥0 × Ω ↦ {r | r < z.1 ∧ R z.2 i r}) h
      fun j ↦ (ih j).comp (h.prodMk measurable_snd)

/-- **Each value of the path is measurable**, up to a set of measure zero. -/
theorem aemeasurable_course [TopologicalSpace V] [TopologicalSpace.PseudoMetrizableSpace V]
    [BorelSpace V] {μ : Measure Ω} (hR : Observable R) (hμ : ∀ᵐ ω ∂μ, Sparse (R ω)) (t : ℝ≥0)
    (i : ℤ) : AEMeasurable (fun ω ↦ course u x₀ (R ω) t i) μ := by
  have h := measurable_last_le hR i t
  refine aemeasurable_of_tendsto_metrizable_ae' (f := fun n ω ↦
    after u x₀ (stage u x₀ (R ω) n) {r | r ≤ t ∧ R ω i r} i) (fun n ↦ ?_) ?_
  · exact (measurable_after (G := fun ω ↦ stage u x₀ (R ω) n)
      (S := fun ω ↦ {r | r ≤ t ∧ R ω i r}) h
      fun j ↦ (measurable_stage hR n j).comp (h.prodMk measurable_id)).aemeasurable
  · filter_upwards [hμ] with ω hω
    exact tendsto_const_nhds.congr' ((eventually_course hω t i).mono fun _ hn ↦ hn.symm)

end FiniteRangeExclusion.Growth.Neighbours
