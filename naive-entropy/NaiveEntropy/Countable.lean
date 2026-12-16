/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Adapted from `GroupApproximation/NaiveEntropy/Countable.lean` in the repository
SauersML/group-approximation (commit 59ef215f2).
-/
module

public import NaiveEntropy.Doubling
public import NaiveEntropy.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Countably many labels

`cent μ φ` is the entropy, with values in `[0, ∞]`, of a labelling with countably many labels.  It does not
increase when the labels are made coarser (`cent_le_of_factor`), and the entropy of a pair is at most the sum of
the entropies (`cent_prod_le`).

A labelling `π : X → ℕ` of finite entropy is the pair of `min π N`, which has finitely many labels, and `π - N`,
whose entropy tends to `0` (`exists_tail`).  So `exists_ent_lt` carries over to `π` (`exists_cent_code_le`), and
the naive entropy is `0` if almost all stabilizers are infinite (`naiveEntropy_eq_zero`).
-/

@[expose] public section

set_option autoImplicit false

namespace NaiveEntropy

open MeasureTheory Filter Topology

open scoped ENNReal NNReal

/-- The entropy of a labelling, with values in `[0, ∞]`. -/
noncomputable def cent {X α : Type*} [MeasurableSpace X] (μ : Measure X) (φ : X → α) : ℝ≥0∞ :=
  ∑' a, ENNReal.ofReal (Real.negMulLog (μ.real (φ ⁻¹' {a})))

/-- The information `-log μ(s)`. -/
noncomputable def info {X : Type*} [MeasurableSpace X] (μ : Measure X) (s : Set X) : ℝ≥0∞ :=
  ENNReal.ofReal (-Real.log (μ.real s))

section Cent

variable {X α β : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

theorem ofReal_negMulLog (s : Set X) : ENNReal.ofReal (Real.negMulLog (μ.real s)) = μ s * info μ s := by
  have h : Real.negMulLog (μ.real s) = μ.real s * -Real.log (μ.real s) := by
    rw [Real.negMulLog]
    ring
  rw [h, ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal, info]

theorem mul_info_le {s t : Set X} (h : s ⊆ t) : μ s * info μ t ≤ μ s * info μ s := by
  by_cases h0 : μ s = 0
  · rw [h0, zero_mul, zero_mul]
  · have hpos : 0 < μ.real s := ENNReal.toReal_pos h0 (measure_ne_top μ s)
    have h1 : info μ t ≤ info μ s :=
      ENNReal.ofReal_le_ofReal (neg_le_neg (Real.log_le_log hpos (measureReal_mono h)))
    exact mul_le_mul' le_rfl h1

variable [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]
  [Countable β] [MeasurableSpace β] [MeasurableSingletonClass β]

omit [IsProbabilityMeasure μ] in
theorem tsum_measure_inter {φ : X → α} (hφ : Measurable φ) {s : Set X} (hs : MeasurableSet s) :
    ∑' a, μ (s ∩ φ ⁻¹' {a}) = μ s := by
  have hd : Pairwise (Function.onFun Disjoint fun a => s ∩ φ ⁻¹' {a}) := by
    intro a b hab
    show Disjoint (s ∩ φ ⁻¹' {a}) (s ∩ φ ⁻¹' {b})
    refine Set.disjoint_left.2 fun x hx hx' => hab ?_
    have h1 : φ x = a := hx.2
    have h2 : φ x = b := hx'.2
    exact h1.symm.trans h2
  have hU : (⋃ a, s ∩ φ ⁻¹' {a}) = s := Set.ext fun x =>
    ⟨fun h => (Set.mem_iUnion.1 h).elim fun a ha => ha.1, fun h => Set.mem_iUnion.2 ⟨φ x, h, rfl⟩⟩
  have h := measure_iUnion (μ := μ) hd fun a => hs.inter (hφ (measurableSet_singleton a))
  rw [hU] at h
  exact h.symm

theorem tsum_measure_fiber {φ : X → α} (hφ : Measurable φ) : ∑' a, μ (φ ⁻¹' {a}) = 1 := by
  have h := tsum_measure_inter μ hφ MeasurableSet.univ
  rw [measure_univ] at h
  exact (tsum_congr fun a => by rw [Set.univ_inter]).trans h

/-- If `φ` determines `ψ`, then `ψ` has no more entropy than `φ`. -/
theorem cent_le_of_factor {φ : X → α} {ψ : X → β} (hφ : Measurable φ) (hψ : Measurable ψ)
    (h : ∀ x y, φ x = φ y → ψ x = ψ y) : cent μ ψ ≤ cent μ φ := by
  have h1 : cent μ ψ = ∑' b, ∑' a, μ (ψ ⁻¹' {b} ∩ φ ⁻¹' {a}) * info μ (ψ ⁻¹' {b}) := tsum_congr fun b => by
    rw [ofReal_negMulLog, ENNReal.tsum_mul_right, tsum_measure_inter μ hφ (hψ (measurableSet_singleton b))]
  have h2 : cent μ φ = ∑' a, ∑' b, μ (ψ ⁻¹' {b} ∩ φ ⁻¹' {a}) * info μ (φ ⁻¹' {a}) := tsum_congr fun a => by
    have h3 : ∑' b, μ (ψ ⁻¹' {b} ∩ φ ⁻¹' {a}) = ∑' b, μ (φ ⁻¹' {a} ∩ ψ ⁻¹' {b}) :=
      tsum_congr fun b => by rw [Set.inter_comm]
    rw [ofReal_negMulLog, ENNReal.tsum_mul_right, h3, tsum_measure_inter μ hψ (hφ (measurableSet_singleton a))]
  rw [h1, h2, tsum_comm]
  refine tsum_le_tsum fun a => tsum_le_tsum fun b => ?_
  show μ (ψ ⁻¹' {b} ∩ φ ⁻¹' {a}) * info μ (ψ ⁻¹' {b}) ≤ μ (ψ ⁻¹' {b} ∩ φ ⁻¹' {a}) * info μ (φ ⁻¹' {a})
  rcases Set.eq_empty_or_nonempty (ψ ⁻¹' {b} ∩ φ ⁻¹' {a}) with h6 | ⟨x, hx1, hx2⟩
  · rw [h6, measure_empty, zero_mul]
    exact bot_le
  · have h7 : φ ⁻¹' {a} ⊆ ψ ⁻¹' {b} := by
      intro y hy
      have hy' : φ y = a := hy
      have hx2' : φ x = a := hx2
      have hx1' : ψ x = b := hx1
      show ψ y = b
      exact (h y x (hy'.trans hx2'.symm)).trans hx1'
    rw [Set.inter_eq_right.2 h7]
    exact mul_info_le μ h7

/-- Gibbs' inequality for one pair of labels. -/
theorem pair_term (s t : Set X) : ENNReal.ofReal (Real.negMulLog (μ.real (s ∩ t))) + μ (s ∩ t)
    ≤ μ (s ∩ t) * info μ s + μ (s ∩ t) * info μ t + μ s * μ t := by
  by_cases h : μ (s ∩ t) = 0
  · rw [ofReal_negMulLog, h, zero_mul, add_zero]
    exact bot_le
  · have hp : 0 < μ.real (s ∩ t) := ENNReal.toReal_pos h (measure_ne_top μ _)
    have hP : μ.real (s ∩ t) ≤ μ.real s := measureReal_mono Set.inter_subset_left
    have hQ : μ.real (s ∩ t) ≤ μ.real t := measureReal_mono Set.inter_subset_right
    have h1 := gibbs_term hp (hp.trans_le hP) (hp.trans_le hQ)
    have h2 : 0 ≤ -Real.log (μ.real s) := neg_nonneg.2 (Real.log_nonpos measureReal_nonneg measureReal_le_one)
    have h3 : 0 ≤ -Real.log (μ.real t) := neg_nonneg.2 (Real.log_nonpos measureReal_nonneg measureReal_le_one)
    have h4 : 0 ≤ Real.negMulLog (μ.real (s ∩ t)) := Real.negMulLog_nonneg measureReal_nonneg measureReal_le_one
    have e1 : ENNReal.ofReal (Real.negMulLog (μ.real (s ∩ t))) + μ (s ∩ t)
        = ENNReal.ofReal (Real.negMulLog (μ.real (s ∩ t)) + μ.real (s ∩ t)) := by
      rw [ENNReal.ofReal_add h4 measureReal_nonneg, ofReal_measureReal]
    have e2 : μ (s ∩ t) * info μ s = ENNReal.ofReal (μ.real (s ∩ t) * -Real.log (μ.real s)) := by
      rw [info, ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal]
    have e3 : μ (s ∩ t) * info μ t = ENNReal.ofReal (μ.real (s ∩ t) * -Real.log (μ.real t)) := by
      rw [info, ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal]
    have e4 : μ s * μ t = ENNReal.ofReal (μ.real s * μ.real t) := by
      rw [ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal, ofReal_measureReal]
    have n2 := mul_nonneg hp.le h2
    have n3 := mul_nonneg hp.le h3
    rw [e1, e2, e3, e4, ← ENNReal.ofReal_add n2 n3,
      ← ENNReal.ofReal_add (add_nonneg n2 n3) (mul_nonneg measureReal_nonneg measureReal_nonneg)]
    refine ENNReal.ofReal_le_ofReal ?_
    linarith

/-- The entropy of a pair is at most the sum of the entropies. -/
theorem cent_prod_le {φ : X → α} {ψ : X → β} (hφ : Measurable φ) (hψ : Measurable ψ) :
    cent μ (fun x => (φ x, ψ x)) ≤ cent μ φ + cent μ ψ := by
  have h0 : ∀ p : α × β, (fun x => (φ x, ψ x)) ⁻¹' {p} = φ ⁻¹' {p.1} ∩ ψ ⁻¹' {p.2} := fun p =>
    Set.ext fun x => by
      show (φ x, ψ x) = p ↔ φ x = p.1 ∧ ψ x = p.2
      exact Prod.ext_iff
  have h1 : cent μ (fun x => (φ x, ψ x))
      = ∑' a, ∑' b, ENNReal.ofReal (Real.negMulLog (μ.real (φ ⁻¹' {a} ∩ ψ ⁻¹' {b}))) := by
    have h2 : cent μ (fun x => (φ x, ψ x))
        = ∑' p : α × β, ENNReal.ofReal (Real.negMulLog (μ.real (φ ⁻¹' {p.1} ∩ ψ ⁻¹' {p.2}))) :=
      tsum_congr fun p => by rw [h0 p]
    exact h2.trans (tsum_prod
      (f := fun a b => ENNReal.ofReal (Real.negMulLog (μ.real (φ ⁻¹' {a} ∩ ψ ⁻¹' {b})))))
  have a1 : ∑' a, ∑' b, μ (φ ⁻¹' {a} ∩ ψ ⁻¹' {b}) = 1 :=
    (tsum_congr fun a => tsum_measure_inter μ hψ (hφ (measurableSet_singleton a))).trans (tsum_measure_fiber μ hφ)
  have a2 : ∑' a, ∑' b, μ (φ ⁻¹' {a} ∩ ψ ⁻¹' {b}) * info μ (φ ⁻¹' {a}) = cent μ φ := tsum_congr fun a => by
    rw [ofReal_negMulLog, ENNReal.tsum_mul_right, tsum_measure_inter μ hψ (hφ (measurableSet_singleton a))]
  have a3 : ∑' a, ∑' b, μ (φ ⁻¹' {a} ∩ ψ ⁻¹' {b}) * info μ (ψ ⁻¹' {b}) = cent μ ψ := by
    rw [tsum_comm]
    refine tsum_congr fun b => ?_
    have h3 : ∑' a, μ (φ ⁻¹' {a} ∩ ψ ⁻¹' {b}) = ∑' a, μ (ψ ⁻¹' {b} ∩ φ ⁻¹' {a}) :=
      tsum_congr fun a => by rw [Set.inter_comm]
    rw [ofReal_negMulLog, ENNReal.tsum_mul_right, h3, tsum_measure_inter μ hφ (hψ (measurableSet_singleton b))]
  have a4 : ∑' a, ∑' b, μ (φ ⁻¹' {a}) * μ (ψ ⁻¹' {b}) = 1 := by
    have h3 : ∀ a, ∑' b, μ (φ ⁻¹' {a}) * μ (ψ ⁻¹' {b}) = μ (φ ⁻¹' {a}) := fun a => by
      rw [ENNReal.tsum_mul_left, tsum_measure_fiber μ hψ, mul_one]
    exact (tsum_congr h3).trans (tsum_measure_fiber μ hφ)
  have main : ∑' a, ∑' b, (ENNReal.ofReal (Real.negMulLog (μ.real (φ ⁻¹' {a} ∩ ψ ⁻¹' {b})))
        + μ (φ ⁻¹' {a} ∩ ψ ⁻¹' {b}))
      ≤ ∑' a, ∑' b, (μ (φ ⁻¹' {a} ∩ ψ ⁻¹' {b}) * info μ (φ ⁻¹' {a})
        + μ (φ ⁻¹' {a} ∩ ψ ⁻¹' {b}) * info μ (ψ ⁻¹' {b}) + μ (φ ⁻¹' {a}) * μ (ψ ⁻¹' {b})) :=
    tsum_le_tsum fun a => tsum_le_tsum fun b => pair_term μ (φ ⁻¹' {a}) (ψ ⁻¹' {b})
  simp only [tsum_add] at main
  rw [a1, a2, a3, a4, ← h1] at main
  exact (ENNReal.add_le_add_iff_right ENNReal.one_ne_top).1 main

omit [Countable α] in
/-- For finitely many labels this is the entropy used before. -/
theorem cent_eq_ofReal [Fintype α] {φ : X → α} (hφ : Measurable φ) :
    cent μ φ = ENNReal.ofReal (ent μ Set.univ φ) := by
  have h1 : ∑ a, μ.real (φ ⁻¹' {a}) = 1 := by
    have h := sum_weights μ hφ Set.univ
    rwa [Measure.restrict_univ, probReal_univ] at h
  have h2 : ent μ Set.univ φ = ∑ a, Real.negMulLog (μ.real (φ ⁻¹' {a})) := by
    rw [ent, Measure.restrict_univ, L, h1, Real.negMulLog_one, sub_zero]
  have h3 : ∀ a ∈ (Finset.univ : Finset α), 0 ≤ Real.negMulLog (μ.real (φ ⁻¹' {a})) := fun a _ =>
    Real.negMulLog_nonneg measureReal_nonneg measureReal_le_one
  rw [h2, ENNReal.ofReal_sum_of_nonneg h3, cent, tsum_fintype]

end Cent

/-! ### The labels along a finite set of group elements -/

section Code

variable {Γ X : Type*} [Group Γ] [DecidableEq Γ] [MulAction Γ X] [MeasurableSpace X] [MeasurableConstSMul Γ X]
  (μ : Measure X) [IsProbabilityMeasure μ] [SMulInvariantMeasure Γ X μ]

/-- The entropy along `W` is at most `|W|` times the entropy of the labelling. -/
theorem cent_code_le {α : Type*} [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α] {R : X → α}
    (hR : Measurable R) (W : Finset Γ) : cent μ (code R W) ≤ (W.card : ℝ≥0∞) * cent μ R := by
  induction W using Finset.induction_on with
  | empty =>
    have h : ∀ a, code R (∅ : Finset Γ) ⁻¹' {a} = Set.univ := fun a => Set.eq_univ_of_forall fun x => by
      show code R (∅ : Finset Γ) x = a
      funext e
      exact absurd e.2 (Finset.notMem_empty _)
    have h1 : cent μ (code R (∅ : Finset Γ)) = ∑' _a : ((∅ : Finset Γ) → α), (0 : ℝ≥0∞) :=
      tsum_congr fun a => by rw [h a, probReal_univ, Real.negMulLog_one, ENNReal.ofReal_zero]
    rw [h1, tsum_zero]
    exact bot_le
  | insert w W hw ih =>
    have hw1 : Measurable fun x => R (w • x) := hR.comp (MeasurableConstSMul.measurable_const_smul w)
    have h1 : cent μ (code R (insert w W)) ≤ cent μ (fun x => (R (w • x), code R W x)) := by
      refine cent_le_of_factor μ (hw1.prodMk (measurable_code hR W)) (measurable_code hR _)
        fun x y h => funext fun e => ?_
      have h' : (R (w • x), code R W x) = (R (w • y), code R W y) := h
      show R ((e : Γ) • x) = R ((e : Γ) • y)
      rcases Finset.mem_insert.1 e.2 with he | he
      · rw [he]
        exact (Prod.mk.inj h').1
      · exact congrFun (Prod.mk.inj h').2 ⟨e, he⟩
    have h2 : cent μ (fun x => R (w • x)) = cent μ R := by
      have h3 : ∀ a, μ.real ((fun x => R (w • x)) ⁻¹' {a}) = μ.real (R ⁻¹' {a}) := fun a => by
        have h4 : (fun x => R (w • x)) ⁻¹' {a} = (fun x => w • x) ⁻¹' (R ⁻¹' {a}) := rfl
        rw [h4, measureReal_def, measureReal_def, measure_preimage_smul]
      exact tsum_congr fun a => by rw [h3 a]
    have h3 := h1.trans (cent_prod_le μ hw1 (measurable_code hR W))
    rw [h2] at h3
    refine h3.trans ((add_le_add le_rfl ih).trans (le_of_eq ?_))
    rw [Finset.card_insert_of_notMem hw]
    push_cast
    ring

end Code

/-- The part `π - N` of a labelling `π : X → ℕ` of finite entropy has small entropy if `N` is large. -/
theorem exists_tail {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] {π : X → ℕ}
    (h : cent μ π ≠ ∞) {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ N : ℕ, cent μ (fun x => π x - N) ≤ ε := by
  have a : Tendsto (fun N : ℕ => ∑' i, ENNReal.ofReal (Real.negMulLog (μ.real (π ⁻¹' {i + (N + 1)})))) atTop
      (𝓝 0) :=
    (ENNReal.tendsto_sum_nat_add (fun i => ENNReal.ofReal (Real.negMulLog (μ.real (π ⁻¹' {i})))) h).comp
      (tendsto_add_atTop_nat 1)
  have b1 : Tendsto (fun N : ℕ => μ {x | π x ≤ N}) atTop (𝓝 1) := by
    have h1 : Tendsto (μ ∘ fun N : ℕ => {x | π x ≤ N}) atTop (𝓝 (μ (⋃ N : ℕ, {x | π x ≤ N}))) :=
      tendsto_measure_iUnion_atTop fun M N hMN x hx => le_trans (show π x ≤ M from hx) hMN
    have h2 : (⋃ N : ℕ, {x | π x ≤ N}) = Set.univ :=
      Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ⟨π x, le_refl (π x)⟩
    rw [h2, measure_univ] at h1
    exact h1
  have b2 : Tendsto (fun N : ℕ => μ.real {x | π x ≤ N}) atTop (𝓝 1) := by
    have h1 := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp b1
    rw [ENNReal.toReal_one] at h1
    exact h1
  have b3 : Tendsto (fun N : ℕ => ENNReal.ofReal (Real.negMulLog (μ.real {x | π x ≤ N}))) atTop (𝓝 0) := by
    have h1 := ((ENNReal.continuous_ofReal.comp Real.continuous_negMulLog).tendsto 1).comp b2
    have h2 : (ENNReal.ofReal ∘ Real.negMulLog) 1 = 0 := by
      rw [Function.comp_apply, Real.negMulLog_one, ENNReal.ofReal_zero]
    rw [h2] at h1
    exact h1
  have c := b3.add a
  rw [add_zero] at c
  obtain ⟨N, hN⟩ := ((tendsto_order.1 c).2 ε hε).exists
  have hN' : ENNReal.ofReal (Real.negMulLog (μ.real {x | π x ≤ N}))
      + ∑' i, ENNReal.ofReal (Real.negMulLog (μ.real (π ⁻¹' {i + (N + 1)}))) < ε := hN
  have e0 : (fun x => π x - N) ⁻¹' {0} = {x | π x ≤ N} := Set.ext fun x => by
    show π x - N = 0 ↔ π x ≤ N
    omega
  have e1 : ∀ i : ℕ, (fun x => π x - N) ⁻¹' {i + 1} = π ⁻¹' {i + (N + 1)} := fun i => Set.ext fun x => by
    show π x - N = i + 1 ↔ π x = i + (N + 1)
    omega
  have e2 : ∑' i : ℕ, ENNReal.ofReal (Real.negMulLog (μ.real ((fun x => π x - N) ⁻¹' {i + 1})))
      = ∑' i, ENNReal.ofReal (Real.negMulLog (μ.real (π ⁻¹' {i + (N + 1)}))) :=
    tsum_congr fun i => by rw [e1 i]
  have e3 : cent μ (fun x => π x - N) = ENNReal.ofReal (Real.negMulLog (μ.real {x | π x ≤ N}))
      + ∑' i, ENNReal.ofReal (Real.negMulLog (μ.real (π ⁻¹' {i + (N + 1)}))) := by
    rw [cent, tsum_eq_zero_add' CompleteLattice.summable, e0, e2]
  refine ⟨N, ?_⟩
  rw [e3]
  exact hN'.le

section Main

variable {Γ X : Type*} [Group Γ] [Countable Γ] [MulAction Γ X] [MeasurableSpace X]
  [StandardBorelSpace X] [MeasurableConstSMul Γ X] (μ : Measure X) [IsProbabilityMeasure μ]
  [SMulInvariantMeasure Γ X μ]

theorem exists_cent_code_le {π : X → ℕ} (hπ : Measurable π) (h : cent μ π ≠ ∞)
    (hinf : ∀ᵐ x ∂μ, ¬(MulAction.stabilizer Γ x : Set Γ).Finite) {ε : ℝ≥0∞} (hε : 0 < ε) (hε' : ε ≠ ∞) :
    ∃ W : Finset Γ, W.Nonempty ∧ cent μ (code π W) ≤ (ε + ε) * (W.card : ℝ≥0∞) := by
  classical
  obtain ⟨N, hN⟩ := exists_tail μ h hε
  obtain ⟨Q, hQ⟩ : ∃ Q : X → Fin (N + 1), ∀ x, (Q x : ℕ) = min (π x) N :=
    ⟨fun x => ⟨min (π x) N, by omega⟩, fun _ => rfl⟩
  have hQm : Measurable Q := measurable_to_countable' fun i => by
    have h1 : Q ⁻¹' {i} = π ⁻¹' {n | min n N = (i : ℕ)} := Set.ext fun x => by
      show Q x = i ↔ min (π x) N = (i : ℕ)
      rw [← hQ x]
      exact Fin.ext_iff
    rw [h1]
    exact hπ (Set.to_countable _).measurableSet
  have hRm : Measurable fun x => π x - N := (measurable_from_nat (f := fun n : ℕ => n - N)).comp hπ
  obtain ⟨W, hW, hlt⟩ := exists_ent_lt μ hQm hinf (ENNReal.toReal_pos hε.ne' hε')
  refine ⟨W, hW, ?_⟩
  have h1 : cent μ (code π W) ≤ cent μ (fun x => (code Q W x, code (fun x => π x - N) W x)) := by
    refine cent_le_of_factor μ ((measurable_code hQm W).prodMk (measurable_code hRm W)) (measurable_code hπ W)
      fun x y hxy => funext fun e => ?_
    have h2 : (code Q W x, code (fun x => π x - N) W x) = (code Q W y, code (fun x => π x - N) W y) := hxy
    have h3 : Q ((e : Γ) • x) = Q ((e : Γ) • y) := congrFun (Prod.mk.inj h2).1 e
    have h4 : π ((e : Γ) • x) - N = π ((e : Γ) • y) - N := congrFun (Prod.mk.inj h2).2 e
    have h5 := congrArg (fun i : Fin (N + 1) => (i : ℕ)) h3
    have h6 : min (π ((e : Γ) • x)) N = min (π ((e : Γ) • y)) N := by
      rw [← hQ, ← hQ]
      exact h5
    show π ((e : Γ) • x) = π ((e : Γ) • y)
    omega
  have h2 : cent μ (code Q W) ≤ ε * (W.card : ℝ≥0∞) := by
    rw [cent_eq_ofReal μ (measurable_code hQm W)]
    refine (ENNReal.ofReal_le_ofReal hlt.le).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hε', ENNReal.ofReal_natCast]
  have h3 : cent μ (code (fun x => π x - N) W) ≤ ε * (W.card : ℝ≥0∞) := by
    refine (cent_code_le μ hRm W).trans ?_
    rw [mul_comm]
    exact mul_le_mul' hN le_rfl
  refine h1.trans ((cent_prod_le μ (measurable_code hQm W) (measurable_code hRm W)).trans ?_)
  rw [add_mul]
  exact add_le_add h2 h3

end Main

/-! ### The naive entropy -/

/-- The entropy of a partition is the entropy of the labelling that belongs to it. -/
theorem shannonEntropy_eq_cent {X ι : Type} [MeasurableSpace X] (μ : Measure X) {P : ι → Set X} {φ : X → ι}
    (h : ∀ i, P i = φ ⁻¹' {i}) : shannonEntropy μ P = cent μ φ :=
  tsum_congr fun i => by rw [h i, Real.negMulLog, neg_mul]

/-- If almost no point has a finite stabilizer, the measure naive entropy is `0`. The file `Solution` states this as
`naiveEntropy_eq_zero_of_infinite_stabilizers`. -/
theorem naiveEntropy_eq_zero {Γ X : Type} [Group Γ] [Countable Γ] [MulAction Γ X] [MeasurableSpace X]
    [StandardBorelSpace X] [MeasurableConstSMul Γ X] (μ : Measure X) [IsProbabilityMeasure μ]
    [SMulInvariantMeasure Γ X μ] (hinf : ∀ᵐ x ∂μ, ¬(MulAction.stabilizer Γ x : Set Γ).Finite) :
    naiveEntropy Γ μ = 0 := by
  rw [naiveEntropy]
  refine le_antisymm (iSup_le fun P => iSup_le fun hP => iSup_le fun hfin => ?_) bot_le
  have hex : ∀ x, ∃ i, x ∈ P i := fun x => Set.mem_iUnion.1 (by
    rw [hP.2.2]
    exact Set.mem_univ x)
  choose π hπ using hex
  have hPπ : ∀ i, P i = π ⁻¹' {i} := fun i => Set.ext fun x => by
    show x ∈ P i ↔ π x = i
    constructor
    · intro hx
      by_contra hne
      exact Set.disjoint_left.1 (hP.2.1 (π x) i hne) (hπ x) hx
    · intro hx
      rw [← hx]
      exact hπ x
  have hπm : Measurable π := measurable_to_countable' fun i => by
    rw [← hPπ i]
    exact hP.1 i
  rw [shannonEntropy_eq_cent μ hPπ] at hfin
  have hW : ∀ W : Finset Γ, shannonEntropy μ (refinement P W) = cent μ (code π W) := fun W =>
    shannonEntropy_eq_cent μ fun i => Set.ext fun x => by
      show (∀ w : W, (w : Γ) • x ∈ P (i w)) ↔ code π W x = i
      rw [funext_iff]
      refine forall_congr' fun w => ?_
      rw [hPπ]
      exact Iff.rfl
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have h0 : (ε : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hε.ne'
  obtain ⟨W, hWne, hle⟩ := exists_cent_code_le μ hπm hfin hinf (ENNReal.half_pos h0)
    (lt_of_le_of_lt ENNReal.half_le_self ENNReal.coe_lt_top).ne
  rw [ENNReal.add_halves] at hle
  rw [zero_add]
  rw [naiveEntropyOf]
  refine iInf_le_of_le W (iInf_le_of_le hWne ?_)
  show shannonEntropy μ (refinement P W) / (W.card : ℝ≥0∞) ≤ ε
  rw [hW W]
  exact ENNReal.div_le_of_le_mul hle

end NaiveEntropy
