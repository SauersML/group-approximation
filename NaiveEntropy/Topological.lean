/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Adapted from `GroupApproximation/NaiveEntropy/Topological.lean` in the repository
SauersML/group-approximation (commit 59ef215f2).
-/
module

public import NaiveEntropy.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.Topology.Metrizable.Basic

/-!
# The topological version is false

The group `ℤ`, written multiplicatively, acts on the sequences `ℤ → Bool` by the shift, with positive topological
naive entropy: the refinement along `W` of the cover by the two values at one place consists of `2 ^ |W|` disjoint
nonempty sets.  The measure of the constant sequence `false` is ergodic, and this point is fixed by the whole
group.
-/

@[expose] public section

set_option autoImplicit false

namespace NaiveEntropy

open MeasureTheory Filter Topology

open scoped ENNReal

/-- The group of the integers, written multiplicatively. -/
abbrev Z : Type := Multiplicative ℤ

instance : Infinite Z := inferInstanceAs (Infinite ℤ)

instance : Countable Z := inferInstanceAs (Countable ℤ)

/-- The sequences of `true` and `false`, indexed by the integers. -/
def Seqs : Type := Z → Bool

instance : TopologicalSpace Seqs := inferInstanceAs (TopologicalSpace (Z → Bool))

instance : CompactSpace Seqs := inferInstanceAs (CompactSpace (Z → Bool))

instance : TopologicalSpace.MetrizableSpace Seqs := inferInstanceAs (TopologicalSpace.MetrizableSpace (Z → Bool))

instance : MeasurableSpace Seqs := borel Seqs

instance : BorelSpace Seqs := ⟨rfl⟩

/-- The shift. -/
instance : MulAction Z Seqs where
  smul g F := fun a => F (a * g)
  one_smul F := funext fun a => congrArg F (mul_one a)
  mul_smul g h F := funext fun a => congrArg F (mul_assoc a g h).symm

theorem smul_apply (g : Z) (F : Seqs) (a : Z) : (g • F) a = F (a * g) := rfl

theorem continuous_place (a : Z) : Continuous fun F : Seqs => F a := continuous_apply (A := fun _ : Z => Bool) a

instance : ContinuousConstSMul Z Seqs where
  continuous_const_smul g := continuous_pi (A := fun _ : Z => Bool) fun a => continuous_place (a * g)

/-- The constant sequence. -/
def still : Seqs := fun _ => false

theorem smul_still (g : Z) : g • still = still := rfl

instance : ErgodicSMul Z Seqs (Measure.dirac still) where
  measure_preimage_smul g s hs := by
    have hm : MeasurableSet ((fun F : Seqs => g • F) ⁻¹' s) :=
      (ContinuousConstSMul.continuous_const_smul g).measurable hs
    by_cases h : still ∈ s
    · have h' : still ∈ (fun F : Seqs => g • F) ⁻¹' s := h
      rw [Measure.dirac_apply_of_mem h, Measure.dirac_apply_of_mem h']
    · have h' : still ∉ (fun F : Seqs => g • F) ⁻¹' s := h
      rw [Measure.dirac_apply' _ hs, Measure.dirac_apply' _ hm, Set.indicator_of_notMem h,
        Set.indicator_of_notMem h']
  aeconst_of_forall_preimage_smul_ae_eq := @fun s _ _ => eventuallyEmptyOrUniv_iff.2 (by
    rw [ae_dirac_eq, eventually_pure, eventually_pure]
    exact em _)

/-- The two sets of the cover: the value at the place `1` is `false`, or it is `true`. -/
def twoSets (i : Fin 2) : Set Seqs := {F | F 1 = decide (i = 1)}

theorem isOpen_twoSets (i : Fin 2) : IsOpen (twoSets i) :=
  (isOpen_discrete ({decide (i = 1)} : Set Bool)).preimage (continuous_place 1)

theorem iUnion_twoSets : (⋃ i, twoSets i) = Set.univ := by
  refine Set.eq_univ_of_forall fun F => Set.mem_iUnion.2 ?_
  cases h : F 1
  · exact ⟨0, h⟩
  · exact ⟨1, h⟩

theorem decide_inj {i j : Fin 2} (h : decide (i = 1) = decide (j = 1)) : i = j := by
  revert i j
  decide

theorem mem_refinement {W : Finset Z} {i : W → Fin 2} {F : Seqs} :
    F ∈ refinement twoSets W i ↔ ∀ w : W, F w = decide (i w = 1) := by
  have h : ∀ w : W, ((w : Z) • F) 1 = F w := fun w => by rw [smul_apply, one_mul]
  constructor
  · intro hF w
    rw [← h w]
    exact hF w
  · intro hF w
    show ((w : Z) • F) 1 = decide (i w = 1)
    rw [h w]
    exact hF w

/-- Every member of the refinement contains a sequence that lies in no other member, so all are needed. -/
theorem eq_univ_of_cover {W : Finset Z} {s : Finset (W → Fin 2)}
    (hs : (⋃ i ∈ s, refinement twoSets W i) = Set.univ) : s = Finset.univ := by
  classical
  refine Finset.eq_univ_of_forall fun i => ?_
  obtain ⟨F, hF⟩ : ∃ F : Seqs, ∀ w : W, F w = decide (i w = 1) :=
    ⟨fun a => if h : a ∈ W then decide (i ⟨a, h⟩ = 1) else false, fun w => dite_eq_left w.2⟩
  have h1 : F ∈ ⋃ i ∈ s, refinement twoSets W i := by
    rw [hs]
    exact Set.mem_univ F
  obtain ⟨j, hj, hFj⟩ := Set.mem_iUnion₂.1 h1
  have h2 : j = i := funext fun w => decide_inj ((mem_refinement.1 hFj w).symm.trans (hF w))
  rwa [h2] at hj

theorem coverNumber_refinement (W : Finset Z) : coverNumber (refinement twoSets W) = 2 ^ W.card := by
  classical
  have h1 : (⋃ i ∈ (Finset.univ : Finset (W → Fin 2)), refinement twoSets W i) = Set.univ := by
    refine Set.eq_univ_of_forall fun F => Set.mem_iUnion₂.2
      ⟨fun w => if F w = true then 1 else 0, Finset.mem_univ _, mem_refinement.2 fun w => ?_⟩
    show F w = decide ((if F w = true then (1 : Fin 2) else 0) = 1)
    cases F w <;> rfl
  obtain ⟨s, hs, hcard⟩ : coverNumber (refinement twoSets W) ∈
      {n | ∃ s : Finset (W → Fin 2), (⋃ i ∈ s, refinement twoSets W i) = Set.univ ∧ s.card = n} :=
    Nat.sInf_mem ⟨_, Finset.univ, h1, rfl⟩
  rw [← hcard, eq_univ_of_cover hs, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]

theorem topologicalNaiveEntropy_pos : 0 < topologicalNaiveEntropy Z Seqs := by
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1 : ENNReal.ofReal (Real.log 2) ≤ topologicalNaiveEntropyOf Z twoSets := by
    rw [topologicalNaiveEntropyOf]
    refine le_iInf fun W => le_iInf fun hW => ?_
    have h0 : (W.card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_pos.2 hW).ne'
    have h2 : ENNReal.ofReal (Real.log ((2 ^ W.card : ℕ) : ℝ)) = ENNReal.ofReal (Real.log 2) * (W.card : ℝ≥0∞) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, mul_comm (W.card : ℝ), ENNReal.ofReal_mul hlog.le,
        ENNReal.ofReal_natCast]
    rw [ENNReal.le_div_iff_mul_le (Or.inl h0) (Or.inl (ENNReal.natCast_ne_top _)), coverNumber_refinement]
    exact le_of_eq h2.symm
  refine lt_of_lt_of_le (lt_of_lt_of_le (ENNReal.ofReal_pos.2 hlog) h1) ?_
  rw [topologicalNaiveEntropy]
  exact le_iSup_of_le 2 (le_iSup_of_le twoSets (le_iSup_of_le isOpen_twoSets (le_iSup_of_le iUnion_twoSets le_rfl)))

/-- **The topological version is false.** -/
theorem not_topologicalVersion : ¬TopologicalVersion := by
  intro h
  have h1 := h Z Seqs (Measure.dirac still) topologicalNaiveEntropy_pos
  rw [ae_dirac_eq, eventually_pure] at h1
  refine Set.infinite_univ (α := Z) (h1.subset fun g _ => ?_)
  exact MulAction.mem_stabilizer_iff.2 (smul_still g)

end NaiveEntropy
