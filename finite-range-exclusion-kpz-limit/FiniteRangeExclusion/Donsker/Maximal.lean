/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Fourth moments of sums of independent centred variables

A maximal inequality through the first passage, and the bound `E S_n^4 ≤ (m + 3 v^2) n^2`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace FiniteRangeExclusion.Donsker

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}

theorem memLp_finsetSum_four (h4 : ∀ i, MemLp (X i) 4 P) (s : Finset ℕ) :
    MemLp (fun ω => ∑ i ∈ s, X i ω) 4 P :=
  memLp_finsetSum s fun i _ => h4 i

theorem integrable_pow_of_memLp_four [IsFiniteMeasure P] {Y : Ω → ℝ} (hY : MemLp Y 4 P) {k : ℕ}
    (hk : k ≤ 4) : Integrable (fun ω => Y ω ^ k) P := by
  rcases Nat.eq_zero_or_pos k with rfl | h0
  · simpa using integrable_const (1 : ℝ)
  have h : MemLp Y (k : ℝ≥0∞) P := hY.mono_exponent (by exact_mod_cast hk)
  refine (h.integrable_norm_pow h0.ne').mono' (h.aestronglyMeasurable.pow k)
    (ae_of_all _ fun ω => ?_)
  rw [norm_pow]

variable [IsProbabilityMeasure P]

/-- **Maximal inequality**: the probability that some partial sum exceeds `a` is at most
`E S_n^4 / a^4`. -/
theorem maximal_fourth (hm : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (h4 : ∀ i, MemLp (X i) 4 P) (h0 : ∀ i, ∫ ω, X i ω ∂P = 0) (n : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    a ^ 4 * P.real {ω | ∃ k ≤ n, a < |∑ i ∈ range k, X i ω|} ≤
      ∫ ω, (∑ i ∈ range n, X i ω) ^ 4 ∂P := by
  set S : ℕ → Ω → ℝ := fun k ω => ∑ i ∈ range k, X i ω with hS
  have mS : ∀ k, Measurable (S k) := fun k => Finset.measurable_fun_sum _ fun i _ => hm i
  set A : ℕ → Set Ω := fun k => {ω | a < |S k ω|} ∩ ⋂ j ∈ range k, {ω | a < |S j ω|}ᶜ with hA
  have mA0 : ∀ j, MeasurableSet {ω | a < |S j ω|} := fun j =>
    measurableSet_lt measurable_const (continuous_abs.measurable.comp (mS j))
  have mA : ∀ k, MeasurableSet (A k) := fun k =>
    (mA0 k).inter (Finset.measurableSet_biInter _ fun j _ => (mA0 j).compl)
  have hdisj : Set.PairwiseDisjoint (range (n + 1) : Set ℕ) A := by
    intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_left]
    intro ω hi hj
    rcases lt_or_gt_of_ne hij with h | h
    · exact (Set.mem_iInter₂.1 hj.2 i (mem_range.2 h)) hi.1
    · exact (Set.mem_iInter₂.1 hi.2 j (mem_range.2 h)) hj.1
  have hU : {ω | ∃ k ≤ n, a < |S k ω|} = ⋃ k ∈ range (n + 1), A k := by
    ext ω
    constructor
    · rintro ⟨k, hk, h⟩
      classical
      have hex : ∃ k, a < |S k ω| := ⟨k, h⟩
      refine Set.mem_iUnion₂.2 ⟨Nat.find hex, mem_range.2 ?_, Nat.find_spec hex, ?_⟩
      · exact Nat.lt_succ_of_le ((Nat.find_min' hex h).trans hk)
      · exact Set.mem_iInter₂.2 fun j hj => Nat.find_min hex (mem_range.1 hj)
    · intro h
      obtain ⟨k, hk, h'⟩ := Set.mem_iUnion₂.1 h
      exact ⟨k, Nat.lt_succ_iff.1 (mem_range.1 hk), h'.1⟩
  have iS4 : Integrable (fun ω => S n ω ^ 4) P :=
    integrable_pow_of_memLp_four (memLp_finsetSum_four h4 _) le_rfl
  have step : ∀ k ∈ range (n + 1), a ^ 4 * P.real (A k) ≤ ∫ ω in A k, S n ω ^ 4 ∂P := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hk)
    set R : Ω → ℝ := fun ω => ∑ i ∈ Ico k n, X i ω with hR
    have hSR : ∀ ω, S n ω = S k ω + R ω := fun ω =>
      (sum_range_add_sum_Ico (fun i => X i ω) hkn).symm
    set W : Ω → ℝ := (A k).indicator fun ω => S k ω ^ 3 with hW
    have iW : Integrable W P :=
      (integrable_pow_of_memLp_four (memLp_finsetSum_four h4 _) (by norm_num)).indicator (mA k)
    have iR : Integrable R P :=
      integrable_finsetSum _ fun i _ => (h4 i).integrable (by norm_num)
    have hIndep : IndepFun W R P := by
      have base := hind.indepFun_finset (range k) (Ico k n)
        (disjoint_left.2 fun i hi hi' => by
          rw [mem_range] at hi
          rw [mem_Ico] at hi'
          omega) hm
      let T : ℕ → (range k → ℝ) → ℝ := fun j v =>
        ∑ i ∈ range j, if h : i ∈ range k then v ⟨i, h⟩ else 0
      have mT : ∀ j, Measurable (T j) := by
        intro j
        refine Finset.measurable_fun_sum _ fun i _ => ?_
        by_cases h : i ∈ range k
        · simp only [h, dif_pos]
          exact measurable_pi_apply _
        · simp only [h, dif_neg, not_false_iff]
          exact measurable_const
      let B : Set (range k → ℝ) := {v | a < |T k v|} ∩ ⋂ j ∈ range k, {v | a < |T j v|}ᶜ
      have mB : MeasurableSet B :=
        (measurableSet_lt measurable_const (continuous_abs.measurable.comp (mT k))).inter
          (Finset.measurableSet_biInter _ fun j _ =>
            (measurableSet_lt measurable_const (continuous_abs.measurable.comp (mT j))).compl)
      have hT : ∀ j ≤ k, ∀ ω, T j (fun i : range k => X i ω) = S j ω := by
        intro j hj ω
        refine sum_congr rfl fun i hi => ?_
        have : i ∈ range k := mem_range.2 (lt_of_lt_of_le (mem_range.1 hi) hj)
        rw [dif_pos this]
      have hWv : W = (B.indicator fun v => T k v ^ 3) ∘ fun ω (i : range k) => X i ω := by
        funext ω
        have hmem : (fun i : range k => X i ω) ∈ B ↔ ω ∈ A k := by
          simp only [B, hA, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_iInter,
            Set.mem_compl_iff, hT k le_rfl]
          refine and_congr_right fun _ => forall₂_congr fun j hj => ?_
          rw [hT j (mem_range.1 hj).le]
        by_cases h : ω ∈ A k
        · rw [Function.comp_apply, Set.indicator_of_mem (hmem.2 h), hW, Set.indicator_of_mem h,
            hT k le_rfl]
        · rw [Function.comp_apply, Set.indicator_of_notMem (mt hmem.1 h), hW,
            Set.indicator_of_notMem h]
      have hRv : R = (fun v : Ico k n → ℝ => ∑ i, v i) ∘ fun ω (i : Ico k n) => X i ω := by
        funext ω
        exact (sum_coe_sort (Ico k n) fun i => X i ω).symm
      rw [hWv, hRv]
      exact base.comp (((mT k).pow_const 3).indicator mB)
        (Finset.measurable_fun_sum _ fun i _ => measurable_pi_apply i)
    have hR0 : ∫ ω, R ω ∂P = 0 := by
      rw [integral_finsetSum _ fun i _ => (h4 i).integrable (by norm_num)]
      exact sum_eq_zero fun i _ => h0 i
    have hWR : ∫ ω, W ω * R ω ∂P = 0 := by
      rw [hIndep.integral_fun_mul_eq_mul_integral iW.aestronglyMeasurable
        iR.aestronglyMeasurable, hR0, mul_zero]
    have iWR : Integrable (fun ω => W ω * R ω) P := hIndep.integrable_mul iW iR
    have iSk : Integrable (fun ω => S k ω ^ 4) P :=
      integrable_pow_of_memLp_four (memLp_finsetSum_four h4 _) le_rfl
    have h1 : ∫ ω in A k, S k ω ^ 4 ∂P ≤ ∫ ω in A k, S n ω ^ 4 ∂P := by
      have h2 : ∫ ω, ((A k).indicator (fun ω => S k ω ^ 4) ω + 4 * (W ω * R ω)) ∂P ≤
          ∫ ω, (A k).indicator (fun ω => S n ω ^ 4) ω ∂P := by
        refine integral_mono ((iSk.indicator (mA k)).add (iWR.const_mul 4))
          (iS4.indicator (mA k)) fun ω => ?_
        by_cases h : ω ∈ A k
        · simp only [hW, Set.indicator_of_mem h]
          rw [hSR ω]
          have key : 0 ≤ R ω ^ 2 * (2 * (S k ω + R ω) ^ 2 + 4 * S k ω ^ 2 - R ω ^ 2 * 1) := by
            refine mul_nonneg (sq_nonneg _) ?_
            nlinarith [sq_nonneg (R ω + 2 * S k ω), sq_nonneg (S k ω)]
          nlinarith [key, sq_nonneg (R ω * (R ω + 2 * S k ω)), sq_nonneg (R ω * S k ω)]
        · simp only [hW, Set.indicator_of_notMem h]
          simp
      rw [integral_add (iSk.indicator (mA k)) (iWR.const_mul 4), integral_const_mul, hWR,
        mul_zero, add_zero, integral_indicator (mA k), integral_indicator (mA k)] at h2
      exact h2
    refine le_trans ?_ h1
    have h3 : ∫ _ω in A k, a ^ 4 ∂P ≤ ∫ ω in A k, S k ω ^ 4 ∂P := by
      refine setIntegral_mono_on (integrable_const _).integrableOn iSk.integrableOn (mA k)
        fun ω hω => ?_
      have : a < |S k ω| := hω.1
      calc a ^ 4 ≤ |S k ω| ^ 4 := pow_le_pow_left₀ ha this.le 4
        _ = S k ω ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
    rwa [setIntegral_const, smul_eq_mul, mul_comm] at h3
  rw [hU, measureReal_biUnion_finset hdisj fun k _ => mA k, mul_sum]
  refine (sum_le_sum step).trans ?_
  rw [← integral_biUnion_finset _ (fun k _ => mA k) hdisj fun k _ => iS4.integrableOn]
  exact setIntegral_le_integral iS4 (ae_of_all _ fun ω => by positivity)

/-- The second and fourth moments of a sum of independent centred variables. -/
theorem moment_sum_le (hm : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (h4 : ∀ i, MemLp (X i) 4 P) (h0 : ∀ i, ∫ ω, X i ω ∂P = 0) {v m : ℝ}
    (hv : ∀ i, ∫ ω, X i ω ^ 2 ∂P ≤ v) (hm4 : ∀ i, ∫ ω, X i ω ^ 4 ∂P ≤ m) (n : ℕ) :
    (∫ ω, (∑ i ∈ range n, X i ω) ^ 2 ∂P ≤ n * v) ∧
      ∫ ω, (∑ i ∈ range n, X i ω) ^ 4 ∂P ≤ (m + 3 * v ^ 2) * n ^ 2 := by
  have v0 : 0 ≤ v := le_trans (integral_nonneg fun ω => sq_nonneg (X 0 ω)) (hv 0)
  have m0 : 0 ≤ m := le_trans (integral_nonneg fun ω => by positivity) (hm4 0)
  induction n with
  | zero => simp
  | succ n ih =>
    set S : Ω → ℝ := fun ω => ∑ i ∈ range n, X i ω with hS
    set Y : Ω → ℝ := X n with hY
    have hSm : MemLp S 4 P := memLp_finsetSum_four h4 _
    have hInd : IndepFun S Y P := by
      have := hind.indepFun_finsetSum_of_notMem₀ (fun i => (hm i).aemeasurable)
        (s := range n) (i := n) (by simp)
      have e : (∑ j ∈ range n, X j) = S := by
        funext ω
        simp [hS]
      rwa [e] at this
    have key : ∀ a b : ℕ, a ≤ 4 → b ≤ 4 →
        Integrable (fun ω => S ω ^ a * Y ω ^ b) P ∧
          ∫ ω, S ω ^ a * Y ω ^ b ∂P = (∫ ω, S ω ^ a ∂P) * ∫ ω, Y ω ^ b ∂P := by
      intro a b ha hb
      have i1 := integrable_pow_of_memLp_four hSm ha
      have i2 := integrable_pow_of_memLp_four (h4 n) hb
      have h := hInd.comp (measurable_id.pow_const a) (measurable_id.pow_const b)
      refine ⟨h.integrable_mul i1 i2, ?_⟩
      exact h.integral_fun_mul_eq_mul_integral i1.aestronglyMeasurable i2.aestronglyMeasurable
    have hS0 : ∫ ω, S ω ∂P = 0 := by
      rw [integral_finsetSum _ fun i _ => (h4 i).integrable (by norm_num)]
      exact sum_eq_zero fun i _ => h0 i
    have hY0 : ∫ ω, Y ω ∂P = 0 := h0 n
    have hsum : ∀ ω, ∑ i ∈ range (n + 1), X i ω = S ω + Y ω := fun ω => sum_range_succ _ _
    simp only [hsum]
    have iS2 := integrable_pow_of_memLp_four hSm (k := 2) (by norm_num)
    have iY2 := integrable_pow_of_memLp_four (h4 n) (k := 2) (by norm_num)
    have iS4 := integrable_pow_of_memLp_four hSm (k := 4) le_rfl
    have iY4 := integrable_pow_of_memLp_four (h4 n) (k := 4) le_rfl
    have c11 := key 1 1 (by norm_num) (by norm_num)
    have c31 := key 3 1 (by norm_num) (by norm_num)
    have c22 := key 2 2 (by norm_num) (by norm_num)
    have c13 := key 1 3 (by norm_num) (by norm_num)
    simp only [pow_one] at c11 c31 c13
    have e2 : ∫ ω, (S ω + Y ω) ^ 2 ∂P = (∫ ω, S ω ^ 2 ∂P) + ∫ ω, Y ω ^ 2 ∂P := by
      have : ∀ ω, (S ω + Y ω) ^ 2 = S ω ^ 2 + 2 * (S ω * Y ω) + Y ω ^ 2 := fun ω => by ring
      simp only [this]
      have i1 : Integrable (fun ω => 2 * (S ω * Y ω)) P := c11.1.const_mul 2
      have i2 : Integrable (fun ω => S ω ^ 2 + 2 * (S ω * Y ω)) P := iS2.add i1
      rw [integral_add i2 iY2, integral_add iS2 i1, integral_const_mul, c11.2, hS0]
      simp [hY]
    have e4 : ∫ ω, (S ω + Y ω) ^ 4 ∂P = (∫ ω, S ω ^ 4 ∂P) +
        6 * ((∫ ω, S ω ^ 2 ∂P) * ∫ ω, Y ω ^ 2 ∂P) + ∫ ω, Y ω ^ 4 ∂P := by
      have : ∀ ω, (S ω + Y ω) ^ 4 = S ω ^ 4 + 4 * (S ω ^ 3 * Y ω) + 6 * (S ω ^ 2 * Y ω ^ 2) +
          4 * (S ω * Y ω ^ 3) + Y ω ^ 4 := fun ω => by ring
      simp only [this]
      have i1 : Integrable (fun ω => 4 * (S ω ^ 3 * Y ω)) P := c31.1.const_mul 4
      have i2 : Integrable (fun ω => 6 * (S ω ^ 2 * Y ω ^ 2)) P := c22.1.const_mul 6
      have i3 : Integrable (fun ω => 4 * (S ω * Y ω ^ 3)) P := c13.1.const_mul 4
      have j1 : Integrable (fun ω => S ω ^ 4 + 4 * (S ω ^ 3 * Y ω)) P := iS4.add i1
      have j2 : Integrable (fun ω => S ω ^ 4 + 4 * (S ω ^ 3 * Y ω) +
          6 * (S ω ^ 2 * Y ω ^ 2)) P := j1.add i2
      have j3 : Integrable (fun ω => S ω ^ 4 + 4 * (S ω ^ 3 * Y ω) +
          6 * (S ω ^ 2 * Y ω ^ 2) + 4 * (S ω * Y ω ^ 3)) P := j2.add i3
      rw [integral_add j3 iY4, integral_add j2 i3, integral_add j1 i2, integral_add iS4 i1,
        integral_const_mul, integral_const_mul, integral_const_mul, c31.2, c22.2, c13.2, hS0, hY0]
      ring
    have b2 : ∫ ω, Y ω ^ 2 ∂P ≤ v := hv n
    have b4 : ∫ ω, Y ω ^ 4 ∂P ≤ m := hm4 n
    have y0 : 0 ≤ ∫ ω, Y ω ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
    have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
    constructor
    · rw [e2]
      push_cast
      linarith [ih.1]
    · rw [e4]
      have h1 : (∫ ω, S ω ^ 2 ∂P) * (∫ ω, Y ω ^ 2 ∂P) ≤ (n * v) * v :=
        mul_le_mul ih.1 b2 y0 (mul_nonneg n0 v0)
      push_cast
      nlinarith [ih.2, mul_nonneg m0 n0, mul_nonneg (sq_nonneg v) n0, sq_nonneg v]

end FiniteRangeExclusion.Donsker
