import GroupApproximation.Sofic.AdjointMatrix
import GroupApproximation.Sofic.NormMFUniversalCorona
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Korchagin's amplification: add the summand `1`, then iterate `Ad`

The proof of `lem:local-models` in `mf_recognition_complexity.tex` prints Korchagin's
amplification: `V` is replaced by `V ⊕ 1`, so that `1` lies in the spectrum, and then the
adjoint representation is applied `k` times.  `LocalityAndCertificates.lean` proves the lemma
with tensor powers instead; this file proves the printed amplification.

`conjDouble U` is the matrix of `X ↦ U X U*` (`conjDouble_mulVec_rowVec`).  That it is
multiplicative and unitary, and that it at most doubles distances, is in
`Sofic/AdjointMatrix.lean`.  New here is what it does to the spectrum.

* `one_mem_spectrum_plusOne`, `norm_sub_one_le_diam_spectrum_plusOne`: the spectrum of
  `V ⊕ 1` contains `1`, and its diameter is at least `‖V - 1‖`.
* `conjDouble_smul_one`: `Ad` of a scalar unitary is the identity, which is why the summand
  `1` is needed.
* `exists_iterations`: for every `c > 0` there is a number `k` such that `Ad ^ k` of `V ⊕ 1`
  has distance at least `√2` from `1` for all unitary `V` of every size with `c ≤ ‖V - 1‖`,
  while every defect is multiplied by at most `2 ^ k`.

The spectral argument: if `z` and `1` are eigenvalues of `U`, then `z` and its conjugate are
eigenvalues of `Ad U`, so `z ^ 2` is one of `Ad (Ad U)`.  For `‖z‖ = 1` we have
`‖z ^ 2 - 1‖ = ‖z - 1‖ * ‖z + 1‖` and `‖z + 1‖ ^ 2 = 4 - ‖z - 1‖ ^ 2`.  Two iterations
therefore multiply the distance from `1` by at least `√2`, until `√2` is reached.
-/

namespace GroupApproximation
namespace Manuscript
namespace MFRecognition
namespace Korchagin

open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate

noncomputable section

/-! ### Two facts about real and complex numbers -/

/-- Squaring a number of the unit circle at distance at most `√2` from `1` multiplies this
distance by at least `√2`. -/
theorem sqrt_two_mul_norm_sub_one_le {z : ℂ} (hz : ‖z‖ = 1) (h : ‖z - 1‖ ≤ √2) :
    √2 * ‖z - 1‖ ≤ ‖z ^ 2 - 1‖ := by
  have hpar := parallelogram_law_with_norm ℝ z 1
  rw [hz, norm_one] at hpar
  have hsq : ‖z - 1‖ ^ 2 ≤ 2 := by
    have h2 := pow_le_pow_left₀ (norm_nonneg (z - 1)) h 2
    rwa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h2
  have hplus : √2 ≤ ‖z + 1‖ :=
    Real.sqrt_le_iff.2 ⟨norm_nonneg _, by nlinarith⟩
  have hfac : z ^ 2 - 1 = (z + 1) * (z - 1) := by ring
  rw [hfac, norm_mul]
  exact mul_le_mul_of_nonneg_right hplus (norm_nonneg _)

/-- A sequence that gains the factor `√2` in every second step, up to `√2`. -/
theorem min_le_of_two_step {f : ℕ → ℝ} (h : ∀ k, min √2 (√2 * f k) ≤ f (k + 2)) (j : ℕ) :
    min √2 (√2 ^ j * f 0) ≤ f (2 * j) := by
  induction j with
  | zero =>
    rw [pow_zero, one_mul]
    exact min_le_right _ _
  | succ j ih =>
    refine le_trans (le_min (min_le_left _ _) ?_) (h (2 * j))
    have h0 : (0 : ℝ) ≤ √2 := Real.sqrt_nonneg 2
    have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hle : √2 ≤ 2 := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left ih h0
    rcases le_total √2 (√2 ^ j * f 0) with hj | hj
    · rw [min_eq_left hj, h2] at hmul
      exact (min_le_left _ _).trans (hle.trans hmul)
    · rw [min_eq_right hj] at hmul
      refine (min_le_right _ _).trans (le_trans (le_of_eq ?_) hmul)
      rw [pow_succ]
      ring

/-! ### The spectrum of a unitary matrix -/

/-- Complex matrices with the operator norm are a C*-algebra. -/
local instance instCStarAlgebraMatrix {Z : Type*} [Fintype Z] [DecidableEq Z] :
    CStarAlgebra (Matrix Z Z ℂ) where

variable {Z : Type*} [Fintype Z] [DecidableEq Z]

/-- The spectrum of a matrix consists of its eigenvalues. -/
theorem mem_spectrum_iff_exists {U : Matrix Z Z ℂ} {z : ℂ} :
    z ∈ spectrum ℂ U ↔ ∃ v : Z → ℂ, v ≠ 0 ∧ U *ᵥ v = z • v := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    ← Matrix.exists_mulVec_eq_zero_iff]
  refine exists_congr fun v => and_congr_right fun _ => ?_
  rw [Matrix.sub_mulVec, sub_eq_zero, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec,
    Matrix.one_mulVec]
  exact eq_comm

theorem norm_sub_one_le_of_mem {U : Matrix Z Z ℂ} {z : ℂ} (hz : z ∈ spectrum ℂ U) :
    ‖z - 1‖ ≤ ‖U - 1‖ := by
  rcases subsingleton_or_nontrivial (Matrix Z Z ℂ) with _ | _
  · simp at hz
  · have h : z - 1 ∈ spectrum ℂ (U - 1) := by
      rw [spectrum.mem_iff] at hz ⊢
      rwa [map_sub, map_one, sub_sub_sub_cancel_right]
    exact spectrum.norm_le_norm_of_mem h

/-- For a unitary matrix `U` the norm `‖U - 1‖` is attained on the spectrum. -/
theorem exists_mem_spectrum_norm_eq [Nontrivial (Matrix Z Z ℂ)] {U : Matrix Z Z ℂ}
    (hU : U ∈ Matrix.unitaryGroup Z ℂ) : ∃ z ∈ spectrum ℂ U, ‖z - 1‖ = ‖U - 1‖ := by
  have h₁ : star U * U = 1 := Unitary.star_mul_self_of_mem hU
  have h₂ : U * star U = 1 := Unitary.mul_star_self_of_mem hU
  haveI : IsStarNormal (U - 1) := ⟨by
    show star (U - 1) * (U - 1) = (U - 1) * star (U - 1)
    rw [star_sub, star_one]
    simp only [sub_mul, mul_sub, h₁, h₂, one_mul, mul_one]
    abel⟩
  obtain ⟨z, hz, hzr⟩ := spectrum.exists_nnnorm_eq_spectralRadius (U - 1)
  rw [IsStarNormal.spectralRadius_eq_nnnorm] at hzr
  have hnn : ‖z‖₊ = ‖U - 1‖₊ := by exact_mod_cast hzr
  refine ⟨z + 1, ?_, ?_⟩
  · rw [spectrum.mem_iff] at hz ⊢
    have e : algebraMap ℂ (Matrix Z Z ℂ) (z + 1) - U
        = algebraMap ℂ (Matrix Z Z ℂ) z - (U - 1) := by
      rw [map_add, map_one]
      abel
    rwa [e]
  · rw [add_sub_cancel_right]
    exact congrArg NNReal.toReal hnn

/-! ### `Ad` on scalars and on the spectrum -/

set_option linter.unusedSectionVars false in
/-- **`Ad` of a scalar unitary is the identity.** -/
theorem conjDouble_smul_one {c : ℂ} (hc : ‖c‖ = 1) :
    conjDouble (c • (1 : Matrix Z Z ℂ)) = 1 := by
  have hcc : c * conj c = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]
    norm_num
  rw [← conjDouble_one (Y := Z)]
  ext p q
  simp only [conjDouble_apply, Matrix.smul_apply, smul_eq_mul, map_mul]
  calc c * (1 : Matrix Z Z ℂ) p.1 q.1 * (conj c * conj ((1 : Matrix Z Z ℂ) p.2 q.2))
      = c * conj c * ((1 : Matrix Z Z ℂ) p.1 q.1 * conj ((1 : Matrix Z Z ℂ) p.2 q.2)) := by
        ring
    _ = _ := by rw [hcc, one_mul]

/-- Products `z * conj w` of eigenvalues of `U` are eigenvalues of `Ad U`. -/
theorem mul_conj_mem_spectrum_conjDouble {U : Matrix Z Z ℂ} {z w : ℂ}
    (hz : z ∈ spectrum ℂ U) (hw : w ∈ spectrum ℂ U) :
    z * conj w ∈ spectrum ℂ (conjDouble U) := by
  obtain ⟨a, ha, hUa⟩ := mem_spectrum_iff_exists.1 hz
  obtain ⟨b, hb, hUb⟩ := mem_spectrum_iff_exists.1 hw
  refine mem_spectrum_iff_exists.2 ⟨fun p => a p.1 * conj (b p.2), ?_, ?_⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 ha
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hb
    intro h
    have hij : a i * conj (b j) = 0 := congrFun h (i, j)
    rcases mul_eq_zero.1 hij with h0 | h0
    · exact hi h0
    · exact hj ((map_eq_zero (starRingEnd ℂ)).1 h0)
  · ext ⟨i, j⟩
    have hi : ∑ k, U i k * a k = z * a i := congrFun hUa i
    have hj : ∑ l, U j l * b l = w * b j := congrFun hUb j
    show (conjDouble U *ᵥ fun p => a p.1 * conj (b p.2)) (i, j)
      = z * conj w * (a i * conj (b j))
    calc (conjDouble U *ᵥ fun p => a p.1 * conj (b p.2)) (i, j)
        = (∑ k, U i k * a k) * conj (∑ l, U j l * b l) := by
          rw [map_sum, Finset.sum_mul_sum]
          simp only [Matrix.mulVec, dotProduct, conjDouble_apply, Fintype.sum_prod_type,
            map_mul]
          exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
      _ = z * conj w * (a i * conj (b j)) := by
          rw [hi, hj, map_mul]
          ring

theorem one_mem_spectrum_conjDouble {U : Matrix Z Z ℂ} (h : (1 : ℂ) ∈ spectrum ℂ U) :
    (1 : ℂ) ∈ spectrum ℂ (conjDouble U) := by
  simpa using mul_conj_mem_spectrum_conjDouble h h

/-- **Two applications of `Ad`.**  If `1` lies in the spectrum of the unitary matrix `U`, then
the distance from `1` grows by the factor `√2` until it is at least `√2`, and it stays at least
`√2` afterwards. -/
theorem min_le_norm_conjDouble_conjDouble_sub_one {U : Matrix Z Z ℂ}
    (hU : U ∈ Matrix.unitaryGroup Z ℂ) (h1 : (1 : ℂ) ∈ spectrum ℂ U) :
    min √2 (√2 * ‖U - 1‖) ≤ ‖conjDouble (conjDouble U) - 1‖ := by
  rcases subsingleton_or_nontrivial (Matrix Z Z ℂ) with _ | _
  · simp at h1
  obtain ⟨z, hz, hzn⟩ := exists_mem_spectrum_norm_eq hU
  have hz1 : ‖z‖ = 1 := spectrum.norm_eq_one_of_unitary hU hz
  have hza : z ∈ spectrum ℂ (conjDouble U) := by
    simpa using mul_conj_mem_spectrum_conjDouble hz h1
  have hzc : conj z ∈ spectrum ℂ (conjDouble U) := by
    simpa using mul_conj_mem_spectrum_conjDouble h1 hz
  rcases le_total ‖U - 1‖ √2 with h | h
  · have hsq : z ^ 2 ∈ spectrum ℂ (conjDouble (conjDouble U)) := by
      have h2 := mul_conj_mem_spectrum_conjDouble hza hzc
      rwa [Complex.conj_conj, ← pow_two] at h2
    refine (min_le_right _ _).trans ?_
    rw [← hzn] at h ⊢
    exact (sqrt_two_mul_norm_sub_one_le hz1 h).trans (norm_sub_one_le_of_mem hsq)
  · have hzz : z ∈ spectrum ℂ (conjDouble (conjDouble U)) := by
      simpa using mul_conj_mem_spectrum_conjDouble hza (one_mem_spectrum_conjDouble h1)
    refine (min_le_left _ _).trans (h.trans ?_)
    rw [← hzn]
    exact norm_sub_one_le_of_mem hzz

/-! ### The summand `1` -/

/-- The model with one point. -/
abbrev onePoint : FiniteModel := ⟨Unit, inferInstance, inferInstance⟩

variable {Y : FiniteModel}

/-- `V ⊕ 1`. -/
def plusOne (V : Matrix Y Y ℂ) :
    Matrix (blockSumModel Y onePoint) (blockSumModel Y onePoint) ℂ :=
  blockDiagMatrix Y onePoint V 1

theorem plusOne_mul (V W : Matrix Y Y ℂ) : plusOne (V * W) = plusOne V * plusOne W := by
  rw [plusOne, plusOne, plusOne, blockDiagMatrix_mul, one_mul]

theorem plusOne_one : plusOne (1 : Matrix Y Y ℂ) = 1 := blockDiagMatrix_one Y onePoint

theorem plusOne_mem_unitaryGroup {V : Matrix Y Y ℂ} (hV : V ∈ Matrix.unitaryGroup Y ℂ) :
    plusOne V ∈ Matrix.unitaryGroup (blockSumModel Y onePoint) ℂ :=
  blockDiagMatrix_mem_unitaryGroup Y onePoint hV (one_mem _)

theorem norm_plusOne_sub_plusOne (V W : Matrix Y Y ℂ) :
    ‖plusOne V - plusOne W‖ = ‖V - W‖ := by
  rw [plusOne, plusOne, blockDiagMatrix_sub, l2_opNorm_blockDiag, sub_self, norm_zero]
  exact max_eq_left (norm_nonneg _)

theorem norm_plusOne_sub_one (V : Matrix Y Y ℂ) : ‖plusOne V - 1‖ = ‖V - 1‖ := by
  rw [← plusOne_one, norm_plusOne_sub_plusOne]

/-- **`1` lies in the spectrum of `V ⊕ 1`.** -/
theorem one_mem_spectrum_plusOne (V : Matrix Y Y ℂ) : (1 : ℂ) ∈ spectrum ℂ (plusOne V) := by
  refine mem_spectrum_iff_exists.2 ⟨Sum.elim 0 1, ?_, ?_⟩
  · intro h
    exact one_ne_zero (congrFun h (Sum.inr ()) : (1 : ℂ) = 0)
  · rw [plusOne, blockDiagMatrix, Matrix.fromBlocks_mulVec]
    ext i
    rcases i with i | i <;> simp

/-- **The spectrum of `V ⊕ 1` has diameter at least `‖V - 1‖`.** -/
theorem norm_sub_one_le_diam_spectrum_plusOne {V : Matrix Y Y ℂ}
    (hV : V ∈ Matrix.unitaryGroup Y ℂ) : ‖V - 1‖ ≤ Metric.diam (spectrum ℂ (plusOne V)) := by
  have h1 := one_mem_spectrum_plusOne V
  rcases subsingleton_or_nontrivial
    (Matrix (blockSumModel Y onePoint) (blockSumModel Y onePoint) ℂ) with _ | _
  · simp at h1
  obtain ⟨z, hz, hzn⟩ := exists_mem_spectrum_norm_eq (plusOne_mem_unitaryGroup hV)
  rw [← norm_plusOne_sub_one, ← hzn, ← dist_eq_norm]
  exact Metric.dist_le_diam_of_mem (spectrum.isBounded _) hz h1

/-! ### Iteration -/

/-- The model of `Ad ^ k`. -/
def adModel (Y : FiniteModel) : ℕ → FiniteModel
  | 0 => Y
  | k + 1 => doubleModel (adModel Y k)

/-- `Ad ^ k`, as a map on matrices. -/
def adIter : (k : ℕ) → Matrix Y Y ℂ → Matrix (adModel Y k) (adModel Y k) ℂ
  | 0, U => U
  | k + 1, U => conjDouble (adIter k U)

theorem adIter_mul (k : ℕ) (U V : Matrix Y Y ℂ) :
    adIter k (U * V) = adIter k U * adIter k V := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show conjDouble (adIter k (U * V)) = conjDouble (adIter k U) * conjDouble (adIter k V)
    rw [ih, conjDouble_mul]

theorem adIter_one (k : ℕ) : adIter k (1 : Matrix Y Y ℂ) = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show conjDouble (adIter k (1 : Matrix Y Y ℂ)) = 1
    rw [ih, conjDouble_one]

theorem adIter_mem_unitaryGroup (k : ℕ) {U : Matrix Y Y ℂ}
    (hU : U ∈ Matrix.unitaryGroup Y ℂ) :
    adIter k U ∈ Matrix.unitaryGroup (adModel Y k) ℂ := by
  induction k with
  | zero => exact hU
  | succ k ih => exact conjDouble_mem_unitaryGroup ih

theorem one_mem_spectrum_adIter (k : ℕ) {U : Matrix Y Y ℂ} (h : (1 : ℂ) ∈ spectrum ℂ U) :
    (1 : ℂ) ∈ spectrum ℂ (adIter k U) := by
  induction k with
  | zero => exact h
  | succ k ih => exact one_mem_spectrum_conjDouble ih

/-- `k` iterations multiply distances by at most `2 ^ k`. -/
theorem norm_adIter_sub_le (k : ℕ) {U V : Matrix Y Y ℂ} (hU : U ∈ Matrix.unitaryGroup Y ℂ)
    (hV : V ∈ Matrix.unitaryGroup Y ℂ) : ‖adIter k U - adIter k V‖ ≤ 2 ^ k * ‖U - V‖ := by
  induction k with
  | zero =>
    rw [pow_zero, one_mul]
    exact le_rfl
  | succ k ih =>
    have h := l2_opNorm_conjDouble_sub_le_two (adIter_mem_unitaryGroup k hU)
      (adIter_mem_unitaryGroup k hV)
    refine le_trans h ?_
    rw [pow_succ]
    linarith

/-- `2 * j` iterations move `U` to distance at least `min (√2) (√2 ^ j * ‖U - 1‖)` from `1`,
if `1` is in the spectrum of `U`. -/
theorem min_le_norm_adIter_sub_one (j : ℕ) {U : Matrix Y Y ℂ}
    (hU : U ∈ Matrix.unitaryGroup Y ℂ) (h1 : (1 : ℂ) ∈ spectrum ℂ U) :
    min √2 (√2 ^ j * ‖U - 1‖) ≤ ‖adIter (2 * j) U - 1‖ :=
  min_le_of_two_step (f := fun k => ‖adIter k U - 1‖)
    (fun k => min_le_norm_conjDouble_conjDouble_sub_one (adIter_mem_unitaryGroup k hU)
      (one_mem_spectrum_adIter k h1)) j

/-! ### The amplification -/

/-- **Korchagin's amplification.**  For every `c > 0` there is a number `k` of iterations,
depending on `c` alone, such that `V ↦ Ad ^ k (V ⊕ 1)`, on unitary matrices of every size,

* has unitary values and maps `1` to `1`;
* multiplies the defect `‖Z - V * W‖` by at most `2 ^ k`;
* moves every `V` with `c ≤ ‖V - 1‖` to distance at least `√2` from `1`. -/
theorem exists_iterations {c : ℝ} (hc : 0 < c) :
    ∃ k : ℕ, ∀ Y : FiniteModel,
      (∀ V ∈ Matrix.unitaryGroup Y ℂ,
        adIter k (plusOne V) ∈ Matrix.unitaryGroup (adModel (blockSumModel Y onePoint) k) ℂ) ∧
      adIter k (plusOne (1 : Matrix Y Y ℂ)) = 1 ∧
      (∀ Z ∈ Matrix.unitaryGroup Y ℂ, ∀ V ∈ Matrix.unitaryGroup Y ℂ,
        ∀ W ∈ Matrix.unitaryGroup Y ℂ,
          ‖adIter k (plusOne Z) - adIter k (plusOne V) * adIter k (plusOne W)‖
            ≤ 2 ^ k * ‖Z - V * W‖) ∧
      ∀ V ∈ Matrix.unitaryGroup Y ℂ, c ≤ ‖V - 1‖ → √2 ≤ ‖adIter k (plusOne V) - 1‖ := by
  have hone : (1 : ℝ) < √2 := by
    rw [Real.lt_sqrt zero_le_one]
    norm_num
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (√2 / c) hone
  have hj' : √2 ≤ √2 ^ j * c := ((div_lt_iff₀ hc).1 hj).le
  refine ⟨2 * j, fun Y => ⟨fun V hV => adIter_mem_unitaryGroup _ (plusOne_mem_unitaryGroup hV),
    ?_, fun Z hZ V hV W hW => ?_, fun V hV hcV => ?_⟩⟩
  · rw [plusOne_one, adIter_one]
  · rw [← adIter_mul, ← plusOne_mul, ← norm_plusOne_sub_plusOne Z (V * W)]
    exact norm_adIter_sub_le _ (plusOne_mem_unitaryGroup hZ)
      (plusOne_mem_unitaryGroup (mul_mem hV hW))
  · have hsep := min_le_norm_adIter_sub_one j (plusOne_mem_unitaryGroup hV)
      (one_mem_spectrum_plusOne V)
    rw [norm_plusOne_sub_one] at hsep
    have hbig : √2 ≤ √2 ^ j * ‖V - 1‖ :=
      hj'.trans (mul_le_mul_of_nonneg_left hcV (by positivity))
    rwa [min_eq_left hbig] at hsep

end

end Korchagin
end MFRecognition
end Manuscript
end GroupApproximation
