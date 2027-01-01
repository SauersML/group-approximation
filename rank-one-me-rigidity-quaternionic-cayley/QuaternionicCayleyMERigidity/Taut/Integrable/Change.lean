/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Integrable.Ekeland
public import QuaternionicCayleyMERigidity.Taut.Integrable.Tail

/-!
# Changing a section on a small set, and limits of sections

* `disp_congr`, `disp_le_add_of_close`: how the displacement of a section changes with the section.
* `spread S A`: the points `x` such that `x` or some `s x`, `s ∈ S`, lies in `A`.
* `exists_limit_of_geometric`: sections that change on sets of geometrically decreasing measure
  converge, and the limit differs from the `j`-th section on a set of comparable measure.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open QuaternionicCayleyMERigidity.Lib.WordMetric
open scoped ENNReal Topology

namespace QuaternionicCayleyMERigidity.Lib.Taut.Integrable

variable {G X H : Type*} [Group G] [MulAction G X] [Group H]

/-- A cocycle with measurable level sets whose equation holds everywhere, and generating sets of the
two groups. -/
structure IsSystem [MeasurableSpace X] (S : Finset G) (T : Set H) (c : G → X → H) : Prop where
  strict : IsStrict c
  levels : ∀ g, HasLevels (c g)
  gen : IsSymmetricGeneratingSet (S : Set G)
  gen' : IsSymmetricGeneratingSet T

section Pointwise

variable {S : Finset G} {T : Set H} {c : G → X → H} {z z' : X → H} {x : X}

theorem disp_congr (h0 : z' x = z x) (hs : ∀ s ∈ S, z' (s • x) = z (s • x)) :
    disp S T c z' x = disp S T c z x := by
  unfold disp
  exact Finset.sup_congr rfl fun s hs' => by rw [h0, hs s hs']

theorem disp_le_add_of_close (hT : IsSymmetricGeneratingSet T) {n : ℕ}
    (h0 : wordDist T (z x) (z' x) ≤ n) (hs : ∀ s ∈ S, wordDist T (z (s • x)) (z' (s • x)) ≤ n) :
    disp S T c z' x ≤ disp S T c z x + 2 * n := by
  refine disp_le fun s hs' => ?_
  have h1 := le_disp (T := T) (c := c) z hs' x
  have h2 := hs s hs'
  have h3 := wordDist_triangle hT (z' (s • x)) (z (s • x)) (c s x * z' x)
  have h4 := wordDist_triangle hT (z (s • x)) (c s x * z x) (c s x * z' x)
  rw [wordDist_left_invariant] at h4
  have h5 := wordDist_comm hT (z' (s • x)) (z (s • x))
  omega

end Pointwise

section Spread

variable [MeasurableSpace X] [MeasurableConstSMul G X]

/-- The points `x` such that `x` or some `s x` lies in `A`. -/
def spread (S : Finset G) (A : Set X) : Set X := A ∪ ⋃ s ∈ S, {x | s • x ∈ A}

omit [MeasurableSpace X] [MeasurableConstSMul G X] in
theorem notMem_spread {S : Finset G} {A : Set X} {x : X} (h : x ∉ spread S A) :
    x ∉ A ∧ ∀ s ∈ S, s • x ∉ A := by
  refine ⟨fun hx => h (Or.inl hx), fun s hs hx => h (Or.inr ?_)⟩
  exact Set.mem_biUnion (Finset.mem_coe.2 hs) hx

theorem measurableSet_spread (S : Finset G) {A : Set X} (hA : MeasurableSet A) :
    MeasurableSet (spread S A) :=
  hA.union (MeasurableSet.biUnion S.countable_toSet fun s _ => measurable_const_smul s hA)

omit [MeasurableConstSMul G X] in
theorem measureReal_spread_le (S : Finset G) (μ : Measure X) [IsProbabilityMeasure μ]
    [SMulInvariantMeasure G X μ] {A : Set X} (hA : MeasurableSet A) :
    μ.real (spread S A) ≤ (S.card + 1) * μ.real A := by
  calc μ.real (spread S A) ≤ μ.real A + μ.real (⋃ s ∈ S, {x | s • x ∈ A}) :=
        measureReal_union_le _ _
    _ ≤ μ.real A + ∑ s ∈ S, μ.real {x | s • x ∈ A} :=
        add_le_add le_rfl (measureReal_biUnion_finset_le _ _)
    _ = μ.real A + ∑ _s ∈ S, μ.real A := by
        congr 1
        exact Finset.sum_congr rfl fun s _ => measureReal_smul_mem μ s hA
    _ = (S.card + 1) * μ.real A := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring

end Spread

section Limits

variable [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

omit [Group H] in
theorem HasLevels.ne [Countable H] {z z' : X → H} (hz : HasLevels z) (hz' : HasLevels z') :
    MeasurableSet {x | z x ≠ z' x} :=
  (hz.prodMk hz').preimage {p | p.1 ≠ p.2}

omit [Group H] in
theorem HasLevels.ite {z z' : X → H} (hz : HasLevels z) (hz' : HasLevels z') {E : Set X}
    [DecidablePred (· ∈ E)] (hE : MeasurableSet E) :
    HasLevels fun x => if x ∈ E then z x else z' x := by
  intro h
  have h1 : {x | (if x ∈ E then z x else z' x) = h} =
      (E ∩ {x | z x = h}) ∪ (Eᶜ ∩ {x | z' x = h}) := by
    ext x
    by_cases hx : x ∈ E
    · simp only [Set.mem_setOf_eq, ↓reduceIte, Set.mem_union, Set.mem_inter_iff, hx, true_and,
        Set.mem_compl_iff, not_true_eq_false, false_and, or_false]
    · simp only [Set.mem_setOf_eq, ↓reduceIte, Set.mem_union, Set.mem_inter_iff, hx, false_and,
        Set.mem_compl_iff, not_false_eq_true, true_and, false_or]
  rw [h1]
  exact (hE.inter (hz h)).union (hE.compl.inter (hz' h))

/-- The part of the space where a function with natural values is large. -/
theorem exists_measureReal_lt_le {f : X → ℕ} (hf : Measurable f) {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, μ.real {x | N < f x} ≤ η := by
  have hs : ∀ n : ℕ, MeasurableSet {x | n < f x} := fun n => measurableSet_lt measurable_const hf
  have h1 := tendsto_measure_iInter_atTop (μ := μ) (s := fun n : ℕ => {x | n < f x})
    (fun n => (hs n).nullMeasurableSet)
    (fun a b hab x hx => lt_of_le_of_lt hab hx) ⟨0, measure_ne_top μ _⟩
  have h2 : ⋂ n : ℕ, {x | n < f x} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun x hx => ?_
    exact lt_irrefl (f x) (Set.mem_iInter.1 hx (f x))
  rw [h2, measure_empty] at h1
  have h3 : ∀ᶠ n in atTop, μ {x | n < f x} < ENNReal.ofReal η :=
    h1.eventually_lt_const (ENNReal.ofReal_pos.2 hη)
  obtain ⟨N, hN⟩ := h3.exists
  exact ⟨N, ENNReal.toReal_le_of_le_ofReal hη.le hN.le⟩

omit [Group H] in
/-- Limits of sections that change on sets of geometrically decreasing measure. -/
theorem exists_limit_of_geometric [Countable H] (z : ℕ → X → H) (hz : ∀ n, HasLevels (z n))
    {a : ℝ} (ha : 0 ≤ a) (h : ∀ n, μ.real {x | z n x ≠ z (n + 1) x} ≤ a * (1 / 4) ^ n) (h₀ : H) :
    ∃ y : X → H, HasLevels y ∧ ∀ j, μ.real {x | z j x ≠ y x} ≤ 2 * a * (1 / 4) ^ j := by
  have hle : ∀ n, μ {x | z n x ≠ z (n + 1) x} ≤ ENNReal.ofReal (a * (1 / 4) ^ n) := fun n =>
    (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ _) (by positivity)).2 (h n)
  have htail : ∀ j, ∑' n, μ {x | z (j + n) x ≠ z (j + n + 1) x} ≤
      ENNReal.ofReal (2 * a * (1 / 4) ^ j) := by
    intro j
    have hsum : Summable fun n : ℕ => a * (1 / 4 : ℝ) ^ j * (1 / 4) ^ n :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    calc ∑' n, μ {x | z (j + n) x ≠ z (j + n + 1) x}
        ≤ ∑' n : ℕ, ENNReal.ofReal (a * (1 / 4) ^ j * (1 / 4) ^ n) := by
          refine ENNReal.tsum_le_tsum fun n => (hle (j + n)).trans (le_of_eq ?_)
          rw [pow_add, mul_assoc]
      _ = ENNReal.ofReal (∑' n : ℕ, a * (1 / 4) ^ j * (1 / 4) ^ n) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum).symm
      _ ≤ ENNReal.ofReal (2 * a * (1 / 4) ^ j) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
          have h1 : 0 ≤ a * (1 / 4 : ℝ) ^ j := by positivity
          have h2 : ((1 : ℝ) - 1 / 4)⁻¹ ≤ 2 := by norm_num
          calc a * (1 / 4 : ℝ) ^ j * (1 - 1 / 4)⁻¹ ≤ a * (1 / 4) ^ j * 2 :=
                mul_le_mul_of_nonneg_left h2 h1
            _ = 2 * a * (1 / 4) ^ j := by ring
  have hfin : ∑' n, μ {x | z n x ≠ z (n + 1) x} ≠ ∞ := by
    have h1 := htail 0
    simp only [zero_add] at h1
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1
  obtain ⟨y, hy, hlim⟩ := exists_ae_eventually_eq (μ := μ) z hz hfin h₀
  refine ⟨y, hy, fun j => ?_⟩
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) (le_trans ?_ (htail j))
  refine le_trans (measure_mono_ae ?_) (measure_iUnion_le _)
  filter_upwards [hlim] with x hx hne
  by_contra hcon
  have hcon' : ∀ n, z (j + n) x = z (j + n + 1) x := by
    intro n
    by_contra h1
    exact hcon (Set.mem_iUnion.2 ⟨n, h1⟩)
  have h1 : ∀ n, z (j + n) x = z j x := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => exact (hcon' n).symm.trans ih
  obtain ⟨N, hN⟩ := eventually_atTop.1 hx
  have h2 := hN (j + N) (Nat.le_add_left N j)
  rw [h1] at h2
  exact hne h2

end Limits

end QuaternionicCayleyMERigidity.Lib.Taut.Integrable
