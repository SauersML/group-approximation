import GroupApproximation.Stirring.Det.Cycles
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# The first moment of the next pin on the all-hit event

Proposition 4.3 of OpenAI, *Spontaneous magnetization in the quantum Heisenberg ferromagnet* (2026).
For a random permutation whose law satisfies `DetMean`, in particular for every law in `SwapLaw`,

* the probability that every cycle meets `J` is `det (1 - K_QQ)`, with `K` the mean matrix,
* on that event the next pin has the first-hitting matrix of `K` as its mean.
-/

set_option autoImplicit false

open Filter MeasureTheory
open scoped Topology Matrix

namespace GroupApproximation.Stirring

variable {V : Type*} {Ω : Type*}

/-! ### Finite sums over permutations -/

section Weights

variable [Fintype V] [DecidableEq V] {p : Equiv.Perm V → ℝ}

open Classical in
theorem sum_allHit_det (hp : DetMean p) (J : Finset V)
    (W : Matrix {v // v ∈ J} {v // v ∈ J} ℝ) :
    ∑ π, p π * (if AllHit J π then (1 - W * nextMat J π).det else 0) =
      (1 - dil J W * meanMat p).det := by
  rw [← hp (dil J W)]
  exact Finset.sum_congr rfl fun π _ => by rw [det_dil_permMat]

open Classical in
theorem sum_allHit (hp : DetMean p) (J : Finset V) :
    ∑ π, p π * (if AllHit J π then 1 else 0) = (1 - outOut J (meanMat p)).det := by
  rw [← det_dil_zero, ← sum_allHit_det hp]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [Matrix.zero_mul, sub_zero, Matrix.det_one]

open Classical in
theorem sum_allHit_det_eq_mul (hp : DetMean p) (J : Finset V)
    (W : Matrix {v // v ∈ J} {v // v ∈ J} ℝ) (h0 : (1 - outOut J (meanMat p)).det ≠ 0) :
    ∑ π, p π * (if AllHit J π then (1 - W * nextMat J π).det else 0) =
      (1 - outOut J (meanMat p)).det * (1 - W * firstHit J (meanMat p)).det := by
  rw [sum_allHit_det hp, det_dil_schur J W _ (isUnit_iff_ne_zero.2 h0)]

theorem det_one_sub_single_mul {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (a b : n) : (1 - Matrix.single a b (1 : ℝ) * A).det = 1 - A b a := by
  have e : 1 - Matrix.single a b (1 : ℝ) * A =
      1 + Matrix.replicateCol Unit (-Pi.single a 1 : n → ℝ) * Matrix.replicateRow Unit (A b) := by
    ext i k
    rw [Matrix.sub_apply, Matrix.add_apply, sub_eq_add_neg]
    refine congrArg (fun t => (1 : Matrix n n ℝ) i k + t) ?_
    rw [Matrix.mul_apply (M := Matrix.replicateCol Unit (-Pi.single a 1 : n → ℝ)),
      Finset.univ_unique, Finset.sum_singleton, Matrix.replicateCol_apply,
      Matrix.replicateRow_apply, Pi.neg_apply, neg_mul]
    refine congrArg Neg.neg ?_
    by_cases h : i = a
    · rw [h, Matrix.single_mul_apply_same, Pi.single_eq_same]
    · rw [Matrix.single_mul_apply_of_ne _ _ _ _ h, Pi.single_eq_of_ne h, zero_mul]
  rw [e, Matrix.det_one_add_replicateCol_mul_replicateRow, dotProduct_neg, dotProduct_single,
    mul_one, sub_eq_add_neg]

open Classical in
theorem sum_allHit_nextPin (hp : DetMean p) (J : Finset V)
    (h0 : (1 - outOut J (meanMat p)).det ≠ 0) (i j : {v // v ∈ J}) :
    ∑ π, p π * (if AllHit J π ∧ nextPin J π j = i then 1 else 0) =
      (1 - outOut J (meanMat p)).det * firstHit J (meanMat p) i j := by
  have h1 := sum_allHit_det_eq_mul hp J (Matrix.single j i 1) h0
  have e : ∀ π, p π * (if AllHit J π then (1 - Matrix.single j i (1 : ℝ) * nextMat J π).det else 0) =
      p π * (if AllHit J π then 1 else 0) -
        p π * (if AllHit J π ∧ nextPin J π j = i then 1 else 0) := by
    intro π
    rw [det_one_sub_single_mul]
    by_cases h : AllHit J π
    · by_cases h' : nextPin J π j = i
      · simp [h, h', nextMat]
      · simp [h, h', nextMat]
    · simp [h]
  rw [det_one_sub_single_mul, Finset.sum_congr rfl fun π _ => e π, Finset.sum_sub_distrib,
    sum_allHit hp] at h1
  linear_combination (-1 : ℝ) * h1

end Weights

/-! ### The series of a substochastic matrix -/

section Series

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem pow_entry_nonneg {A : Matrix n n ℝ} (h0 : ∀ i j, 0 ≤ A i j) (m : ℕ) (i j : n) :
    0 ≤ (A ^ m) i j := by
  induction m generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs
    · exact zero_le_one
    · exact le_rfl
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (ih i k) (h0 k j)

theorem sum_pow_entry_le {A : Matrix n n ℝ} (h0 : ∀ i j, 0 ≤ A i j) (h1 : ∀ j, ∑ i, A i j ≤ 1)
    (m : ℕ) (j : n) : ∑ i, (A ^ m) i j ≤ 1 := by
  induction m generalizing j with
  | zero =>
    rw [pow_zero, Finset.sum_eq_single j]
    · rw [Matrix.one_apply_eq]
    · intro i _ hi
      exact Matrix.one_apply_ne hi
    · intro h
      exact absurd (Finset.mem_univ _) h
  | succ m ih =>
    calc ∑ i, (A ^ (m + 1)) i j = ∑ i, ∑ k, (A ^ m) i k * A k j :=
          Finset.sum_congr rfl fun i _ => by rw [pow_succ, Matrix.mul_apply]
      _ = ∑ k, (∑ i, (A ^ m) i k) * A k j := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => by rw [Finset.sum_mul]
      _ ≤ ∑ k, A k j := Finset.sum_le_sum fun k _ =>
          mul_le_of_le_one_left (h0 k j) (ih k)
      _ ≤ 1 := h1 j

/-- For a substochastic matrix `A` with `1 - A` invertible, the inverse is the sum of the powers. -/
theorem hasSum_pow_entry {A : Matrix n n ℝ} (h0 : ∀ i j, 0 ≤ A i j) (h1 : ∀ j, ∑ i, A i j ≤ 1)
    (hu : IsUnit (1 - A).det) (i j : n) : HasSum (fun m : ℕ => (A ^ m) i j) ((1 - A)⁻¹ i j) := by
  have nn := pow_entry_nonneg h0
  have le1 : ∀ (m : ℕ) (i j : n), (A ^ m) i j ≤ 1 := fun m i j =>
    (Finset.single_le_sum (f := fun k => (A ^ m) k j) (fun k _ => nn m k j)
      (Finset.mem_univ i)).trans (sum_pow_entry_le h0 h1 m j)
  have part : ∀ (m : ℕ) (i j : n), ∑ k ∈ Finset.range m, (A ^ k) i j =
      (1 - A)⁻¹ i j - ∑ l, (1 - A)⁻¹ i l * (A ^ m) l j := by
    intro m i j
    have e : ∑ k ∈ Finset.range m, A ^ k = (1 - A)⁻¹ - (1 - A)⁻¹ * A ^ m := by
      calc ∑ k ∈ Finset.range m, A ^ k
          = (1 - A)⁻¹ * ((1 - A) * ∑ k ∈ Finset.range m, A ^ k) := by
            rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
        _ = (1 - A)⁻¹ - (1 - A)⁻¹ * A ^ m := by
            rw [mul_neg_geom_sum, Matrix.mul_sub, Matrix.mul_one]
    have e' := congrFun (congrFun e i) j
    rw [Matrix.sum_apply, Matrix.sub_apply, Matrix.mul_apply] at e'
    exact e'
  have summ : ∀ i j : n, Summable fun m : ℕ => (A ^ m) i j := by
    intro i j
    refine summable_of_sum_range_le (c := (1 - A)⁻¹ i j + ∑ l, |(1 - A)⁻¹ i l|)
      (fun m => nn m i j) fun m => ?_
    rw [part m i j, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    refine add_le_add le_rfl (Finset.sum_le_sum fun l _ => ?_)
    calc -((1 - A)⁻¹ i l * (A ^ m) l j) ≤ |(1 - A)⁻¹ i l * (A ^ m) l j| := neg_le_abs _
      _ = |(1 - A)⁻¹ i l| * (A ^ m) l j := by rw [abs_mul, abs_of_nonneg (nn m l j)]
      _ ≤ |(1 - A)⁻¹ i l| := mul_le_of_le_one_right (abs_nonneg _) (le1 m l j)
  rw [hasSum_iff_tendsto_nat_of_nonneg fun m => nn m i j]
  have lim : Tendsto (fun m : ℕ => (1 - A)⁻¹ i j - ∑ l, (1 - A)⁻¹ i l * (A ^ m) l j) atTop
      (𝓝 ((1 - A)⁻¹ i j - ∑ l, (1 - A)⁻¹ i l * 0)) :=
    tendsto_const_nhds.sub (tendsto_finsetSum _ fun l _ =>
      (summ l j).tendsto_atTop_zero.const_mul _)
  simp only [mul_zero, Finset.sum_const_zero, sub_zero] at lim
  exact lim.congr fun m => (part m i j).symm

end Series

/-- The first-hitting matrix as a series over the number of intermediate steps outside `J`. -/
theorem hasSum_firstHit [Fintype V] [DecidableEq V] (J : Finset V) {K : Matrix V V ℝ}
    (h0 : ∀ i j, 0 ≤ K i j) (h1 : ∀ j, ∑ i, K i j ≤ 1) (hu : IsUnit (1 - outOut J K).det)
    (i j : {v // v ∈ J}) :
    HasSum (fun m : ℕ => (inOut J K * outOut J K ^ m * outIn J K) i j)
      (firstHit J K i j - K i j) := by
  have hsub : ∀ j : {v // v ∉ J}, ∑ i, outOut J K i j ≤ 1 := by
    intro j
    refine le_trans ?_ (h1 j)
    rw [sum_split J fun i => K i j]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun l _ => h0 l j)
  have hs := hasSum_pow_entry (A := outOut J K) (fun i j => h0 i j) hsub hu
  have e : firstHit J K i j - K i j =
      ∑ l, (∑ k, inOut J K i k * (1 - outOut J K)⁻¹ k l) * outIn J K l j := by
    rw [firstHit, Matrix.add_apply, Matrix.mul_apply]
    simp only [Matrix.mul_apply]
    exact add_sub_cancel_left _ _
  rw [e]
  simp only [Matrix.mul_apply]
  exact hasSum_sum fun l _ => (hasSum_sum fun k _ => (hs k l).mul_left _).mul_right _

/-! ### Random permutations -/

section Random

variable [MeasurableSpace Ω] {μ : Measure Ω} {σ : Ω → Equiv.Perm V}

theorem measurableSet_perm [Finite V] (hσ : ∀ π, MeasurableSet (σ ⁻¹' {π}))
    (S : Equiv.Perm V → Prop) : MeasurableSet {ω | S (σ ω)} := by
  classical
  haveI := Fintype.ofFinite V
  have e : {ω | S (σ ω)} = ⋃ π ∈ Finset.univ.filter S, σ ⁻¹' {π} := by
    ext ω
    simp
  rw [e]
  exact Finset.measurableSet_biUnion _ fun π _ => hσ π

theorem prob_eq_sum [Fintype V] [DecidableEq V] [IsFiniteMeasure μ]
    (hσ : ∀ π, MeasurableSet (σ ⁻¹' {π})) (S : Equiv.Perm V → Prop) [DecidablePred S] :
    μ.real {ω | S (σ ω)} = ∑ π, law μ σ π * (if S π then 1 else 0) := by
  have h := sum_measureReal_preimage_singleton (μ := μ) (Finset.univ.filter S) (f := σ)
    fun π _ => hσ π
  have e : σ ⁻¹' ((Finset.univ.filter S : Finset (Equiv.Perm V)) : Set (Equiv.Perm V)) =
      {ω | S (σ ω)} := by
    ext ω
    simp
  rw [e] at h
  rw [← h, Finset.sum_filter]
  refine Finset.sum_congr rfl fun π _ => ?_
  by_cases hS : S π
  · rw [if_pos hS, if_pos hS, mul_one, law]
  · rw [if_neg hS, if_neg hS, mul_zero]

theorem mean_eq_meanMat [Fintype V] [DecidableEq V] [IsFiniteMeasure μ]
    (hσ : ∀ π, MeasurableSet (σ ⁻¹' {π})) : mean μ σ = meanMat (law μ σ) := by
  ext i j
  rw [meanMat_apply]
  exact prob_eq_sum hσ fun π => π j = i

open Classical in
theorem setIntegral_eq_sum [Fintype V] [DecidableEq V] [IsFiniteMeasure μ]
    (hσ : ∀ π, MeasurableSet (σ ⁻¹' {π})) (S : Equiv.Perm V → Prop) (F : Equiv.Perm V → ℝ) :
    ∫ ω in {ω | S (σ ω)}, F (σ ω) ∂μ = ∑ π, law μ σ π * (if S π then F π else 0) := by
  rw [← integral_indicator (measurableSet_perm hσ S)]
  have e : ∀ ω, Set.indicator {ω | S (σ ω)} (fun ω => F (σ ω)) ω =
      ∑ π, Set.indicator (σ ⁻¹' {π}) (fun _ => if S π then F π else 0) ω := by
    intro ω
    rw [Finset.sum_eq_single (σ ω)]
    · by_cases h : S (σ ω) <;> simp [Set.indicator, h]
    · intro π _ hπ
      exact Set.indicator_of_notMem (fun h => hπ (Set.mem_singleton_iff.1 h).symm) _
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [integral_congr_ae (Eventually.of_forall e),
    integral_finsetSum _ fun π _ => (integrable_const _).indicator (hσ π)]
  exact Finset.sum_congr rfl fun π _ => integral_indicator_const _ (hσ π)

/-- The law of the product of two independent random permutations. -/
theorem law_mul [Fintype V] [DecidableEq V] [IsFiniteMeasure μ] {τ : Ω → Equiv.Perm V}
    (hσ : ∀ π, MeasurableSet (σ ⁻¹' {π})) (hτ : ∀ π, MeasurableSet (τ ⁻¹' {π}))
    (hind : ∀ a b, μ.real (σ ⁻¹' {a} ∩ τ ⁻¹' {b}) = law μ σ a * law μ τ b) :
    law μ (fun ω => σ ω * τ ω) = conv (law μ σ) (law μ τ) := by
  funext π
  have e : (fun ω => σ ω * τ ω) ⁻¹' {π} =
      ⋃ a ∈ (Finset.univ : Finset (Equiv.Perm V)), σ ⁻¹' {a} ∩ τ ⁻¹' {a⁻¹ * π} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_inter_iff,
      Finset.mem_univ, exists_prop, true_and]
    constructor
    · intro h
      exact ⟨σ ω, rfl, by rw [← h, inv_mul_cancel_left]⟩
    · rintro ⟨a, h1, h2⟩
      rw [h2, h1, mul_inv_cancel_left]
  rw [law, e, measureReal_biUnion_finset
    (fun a _ b _ hab => Set.disjoint_left.2 fun ω h1 h2 =>
      hab ((Set.mem_singleton_iff.1 h1.1).symm.trans (Set.mem_singleton_iff.1 h2.1)))
    fun a _ => (hσ a).inter (hτ _)]
  exact Finset.sum_congr rfl fun a _ => hind a _

/-- Proposition 4.3. Let `σ` be a random permutation whose law satisfies the determinant identity of
Lemma 4.2 (`SwapLaw.detMean`), with mean matrix `K`. For every set `J` of pins, the event that every
cycle meets `J` has probability `det (1 - K_QQ)`; on it the next pin has the first-hitting matrix of
`K` as its mean; and that matrix is the sum over the paths of the chain with independent steps. -/
theorem nextPinFormula [Fintype V] [DecidableEq V] [IsProbabilityMeasure μ]
    (hσ : ∀ π, MeasurableSet (σ ⁻¹' {π})) (hp : DetMean (law μ σ)) (J : Finset V) :
    NextPinFormula μ σ J := by
  classical
  have hm : mean μ σ = meanMat (law μ σ) := mean_eq_meanMat hσ
  have hprob : μ.real {ω | AllHit J (σ ω)} = (1 - outOut J (meanMat (law μ σ))).det := by
    rw [prob_eq_sum hσ (AllHit J), sum_allHit hp]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hprob, hm]
  · intro i j
    by_cases h0 : (1 - outOut J (meanMat (law μ σ))).det = 0
    · have hle : μ.real {ω | AllHit J (σ ω) ∧ nextPin J (σ ω) j = i} ≤
          μ.real {ω | AllHit J (σ ω)} := measureReal_mono fun ω h => h.1
      rw [hprob, h0] at hle
      rw [hprob, h0, zero_mul]
      exact le_antisymm hle measureReal_nonneg
    · rw [hprob, hm, prob_eq_sum hσ fun π => AllHit J π ∧ nextPin J π j = i]
      exact sum_allHit_nextPin hp J h0 i j
  · intro W
    by_cases h0 : (1 - outOut J (meanMat (law μ σ))).det = 0
    · have hz : μ {ω | AllHit J (σ ω)} = 0 := by
        rw [← measureReal_eq_zero_iff, hprob, h0]
      rw [setIntegral_measure_zero _ hz, hprob, h0, zero_mul]
    · rw [hprob, hm, setIntegral_eq_sum hσ (AllHit J) fun π => (1 - W * nextMat J π).det]
      exact sum_allHit_det_eq_mul hp J W h0
  · intro hpos i j
    have h0 : ∀ i j, 0 ≤ mean μ σ i j := fun i j => measureReal_nonneg
    have h1 : ∀ j, ∑ i, mean μ σ i j ≤ 1 := by
      intro j
      have e := sum_measureReal_preimage_singleton (μ := μ) (Finset.univ : Finset V)
        (f := fun ω => σ ω j) fun i _ => measurableSet_perm hσ fun π => π j = i
      exact e.trans_le measureReal_le_one
    refine hasSum_firstHit J h0 h1 ?_ i j
    rw [hm, ← hprob]
    exact isUnit_iff_ne_zero.2 hpos.ne'

/-- Proposition 4.3 for products of independent random swaps and fixed permutations, and for limits
of such laws. -/
theorem SwapLaw.nextPinFormula [Fintype V] [DecidableEq V] [IsProbabilityMeasure μ]
    (hσ : ∀ π, MeasurableSet (σ ⁻¹' {π})) (hp : SwapLaw (law μ σ)) (J : Finset V) :
    NextPinFormula μ σ J :=
  GroupApproximation.Stirring.nextPinFormula hσ hp.detMean J

end Random

end GroupApproximation.Stirring
