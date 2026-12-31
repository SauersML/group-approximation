/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# The Golden-Thompson inequality for real symmetric matrices

`trace (exp (A + B)) ≤ trace (exp A * exp B)`.

The proof is elementary. Let `m = 2 ^ r`. By the Cauchy-Schwarz inequality for `trace (Aᵀ * B)` and an
induction on `r`, for every matrix `M` and all symmetric `A`, `B`,

* `|trace (M ^ (2 * m))| ≤ trace ((Mᵀ * M) ^ m)`,
* `trace ((A * B) ^ m) ^ 2 ≤ trace (A ^ (2 * m)) * trace (B ^ (2 * m))`.

The first line with `M = X * Y` gives `trace ((X * Y) ^ (2 * m)) ≤ trace ((X ^ 2 * Y ^ 2) ^ m)`, hence
`trace ((X * Y) ^ m) ≤ trace (X ^ m * Y ^ m)`. Now take `X = exp (A / m)`, `Y = exp (B / m)` and let `r` tend
to infinity in the Lie product formula.
-/

@[expose] public section


set_option autoImplicit false
set_option linter.unusedSectionVars false

open Filter Topology Matrix

namespace FullDeckCutoff

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ### Traces of words -/

lemma trace_mul_pow_comm (P Q : Matrix X X ℝ) (m : ℕ) :
    trace ((P * Q) ^ m) = trace ((Q * P) ^ m) := by
  cases m with
  | zero => simp
  | succ k =>
    have h : (P * Q) ^ (k + 1) = P * (Q * P) ^ k * Q := by
      rw [pow_succ, ← Matrix.mul_assoc, _root_.mul_pow_mul]
    rw [h, trace_mul_comm, ← Matrix.mul_assoc, ← pow_succ']

lemma trace_transpose_mul_eq_sum (C D : Matrix X X ℝ) :
    trace (Cᵀ * D) = ∑ p : X × X, C p.2 p.1 * D p.2 p.1 := by
  simp [Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type]

lemma trace_transpose_mul_self_nonneg (C : Matrix X X ℝ) : 0 ≤ trace (Cᵀ * C) := by
  rw [trace_transpose_mul_eq_sum]
  exact Finset.sum_nonneg fun p _ => mul_self_nonneg _

lemma trace_transpose_mul_sq_le (A B : Matrix X X ℝ) :
    trace (Aᵀ * B) ^ 2 ≤ trace (Aᵀ * A) * trace (Bᵀ * B) := by
  rw [trace_transpose_mul_eq_sum, trace_transpose_mul_eq_sum, trace_transpose_mul_eq_sum]
  simpa only [sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun p : X × X => A p.2 p.1) (fun p : X × X => B p.2 p.1)

lemma isSymm_transpose_mul_self (M : Matrix X X ℝ) : (Mᵀ * M).IsSymm := by
  simp [Matrix.IsSymm, Matrix.transpose_mul]

lemma isSymm_mul_transpose_self (M : Matrix X X ℝ) : (M * Mᵀ).IsSymm := by
  simp [Matrix.IsSymm, Matrix.transpose_mul]

lemma trace_even_pow_nonneg {A : Matrix X X ℝ} (hA : A.IsSymm) (m : ℕ) :
    0 ≤ trace (A ^ (2 * m)) := by
  have h : A ^ (2 * m) = (A ^ m)ᵀ * A ^ m := by
    rw [Matrix.transpose_pow, hA.eq, two_mul, pow_add]
  rw [h]
  exact trace_transpose_mul_self_nonneg _

/-- The two bounds for traces of words, proved together by induction. -/
theorem trace_word_bounds (r : ℕ) :
    (∀ M : Matrix X X ℝ, |trace (M ^ (2 * 2 ^ r))| ≤ trace ((Mᵀ * M) ^ 2 ^ r)) ∧
    (∀ A B : Matrix X X ℝ, A.IsSymm → B.IsSymm →
      trace ((A * B) ^ 2 ^ r) ^ 2 ≤ trace (A ^ (2 * 2 ^ r)) * trace (B ^ (2 * 2 ^ r))) := by
  induction r with
  | zero =>
    constructor
    · intro M
      have h := trace_transpose_mul_sq_le Mᵀ M
      rw [Matrix.transpose_transpose, trace_mul_comm M Mᵀ, ← sq (trace (Mᵀ * M))] at h
      simpa [sq] using abs_le_of_sq_le_sq h (trace_transpose_mul_self_nonneg M)
    · intro A B hA hB
      have h := trace_transpose_mul_sq_le A B
      rw [hA.eq, hB.eq] at h
      simpa [sq] using h
  | succ r ih =>
    obtain ⟨ihD, ihE⟩ := ih
    have htwo : (2 : ℕ) ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ']
    constructor
    · intro M
      have hz : 0 ≤ trace ((Mᵀ * M) ^ (2 * 2 ^ r)) :=
        trace_even_pow_nonneg (isSymm_transpose_mul_self M) _
      have h1 : |trace (M ^ (2 * 2 ^ (r + 1)))| ≤ trace (((Mᵀ * M) * (M * Mᵀ)) ^ 2 ^ r) := by
        have h := ihD (M ^ 2)
        have e1 : (M ^ 2) ^ (2 * 2 ^ r) = M ^ (2 * 2 ^ (r + 1)) := by
          rw [← pow_mul, htwo]
        have e2 : (M ^ 2)ᵀ * M ^ 2 = Mᵀ * (Mᵀ * M * M) := by
          rw [sq, Matrix.transpose_mul]
          simp only [Matrix.mul_assoc]
        rw [e1, e2, trace_mul_pow_comm] at h
        simpa only [Matrix.mul_assoc] using h
      have h2 : trace (((Mᵀ * M) * (M * Mᵀ)) ^ 2 ^ r) ≤ trace ((Mᵀ * M) ^ (2 * 2 ^ r)) := by
        have h := ihE (Mᵀ * M) (M * Mᵀ) (isSymm_transpose_mul_self M) (isSymm_mul_transpose_self M)
        rw [trace_mul_pow_comm M Mᵀ, ← sq] at h
        exact (le_abs_self _).trans (abs_le_of_sq_le_sq h hz)
      rw [htwo] at h1 ⊢
      exact h1.trans h2
    · intro A B hA hB
      have h1 : |trace ((A * B) ^ (2 * 2 ^ r))| ≤ trace ((A ^ 2 * B ^ 2) ^ 2 ^ r) := by
        have h := ihD (A * B)
        have e : (A * B)ᵀ * (A * B) = B * (A ^ 2 * B) := by
          rw [Matrix.transpose_mul, hA.eq, hB.eq, sq]
          simp only [Matrix.mul_assoc]
        rw [e, trace_mul_pow_comm B (A ^ 2 * B)] at h
        simpa only [sq, Matrix.mul_assoc] using h
      have h2 := ihE (A ^ 2) (B ^ 2) (hA.pow 2) (hB.pow 2)
      rw [← pow_mul, ← pow_mul] at h2
      rw [htwo]
      calc trace ((A * B) ^ (2 * 2 ^ r)) ^ 2 = |trace ((A * B) ^ (2 * 2 ^ r))| ^ 2 := (sq_abs _).symm
        _ ≤ trace ((A ^ 2 * B ^ 2) ^ 2 ^ r) ^ 2 := by gcongr
        _ ≤ _ := h2

/-- `trace ((X Y) ^ m) ≤ trace (X ^ m Y ^ m)` for symmetric `X`, `Y` and `m` a power of two. -/
theorem trace_mul_pow_le (r : ℕ) : ∀ {A B : Matrix X X ℝ}, A.IsSymm → B.IsSymm →
    trace ((A * B) ^ 2 ^ r) ≤ trace (A ^ 2 ^ r * B ^ 2 ^ r) := by
  induction r with
  | zero => intro A B _ _; simp
  | succ r ih =>
    intro A B hA hB
    have htwo : (2 : ℕ) ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ']
    have h1 : |trace ((A * B) ^ (2 * 2 ^ r))| ≤ trace ((A ^ 2 * B ^ 2) ^ 2 ^ r) := by
      have h := (trace_word_bounds r).1 (A * B)
      have e : (A * B)ᵀ * (A * B) = B * (A ^ 2 * B) := by
        rw [Matrix.transpose_mul, hA.eq, hB.eq, sq]
        simp only [Matrix.mul_assoc]
      rw [e, trace_mul_pow_comm B (A ^ 2 * B)] at h
      simpa only [sq, Matrix.mul_assoc] using h
    have h2 := ih (hA.pow 2) (hB.pow 2)
    rw [← pow_mul, ← pow_mul] at h2
    rw [htwo]
    exact (le_abs_self _).trans (h1.trans h2)

/-! ### The Lie product formula -/

section LieProduct

variable {𝔸 : Type*} [NormedRing 𝔸] [NormOneClass 𝔸] [NormedAlgebra ℝ 𝔸]

lemma norm_pow_sub_pow_le {S T : 𝔸} {c : ℝ} (hc : 1 ≤ c) (hS : ‖S‖ ≤ c) (hT : ‖T‖ ≤ c) (n : ℕ) :
    ‖S ^ n - T ^ n‖ ≤ n * c ^ n * ‖S - T‖ := by
  have hc0 : 0 ≤ c := zero_le_one.trans hc
  induction n with
  | zero => simp
  | succ n ih =>
    have e : S ^ (n + 1) - T ^ (n + 1) = S ^ n * (S - T) + (S ^ n - T ^ n) * T := by
      rw [pow_succ, pow_succ]; noncomm_ring
    have hSn : ‖S ^ n‖ ≤ c ^ n := (norm_pow_le S n).trans (by gcongr)
    have hcn : c ^ n ≤ c ^ (n + 1) := pow_le_pow_right₀ hc (Nat.le_succ n)
    calc ‖S ^ (n + 1) - T ^ (n + 1)‖
        ≤ ‖S ^ n‖ * ‖S - T‖ + ‖S ^ n - T ^ n‖ * ‖T‖ := by
          rw [e]; exact (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ c ^ (n + 1) * ‖S - T‖ + (n * c ^ n * ‖S - T‖) * c := by
          gcongr
          exact hSn.trans hcn
      _ = ((n + 1 : ℕ) : ℝ) * c ^ (n + 1) * ‖S - T‖ := by push_cast; ring

/-- If `n (S n - 1)` and `n (T n - 1)` have the same limit, then `S n ^ n - T n ^ n` tends to `0`. -/
lemma tendsto_pow_sub_pow {S T : ℕ → 𝔸} {a : 𝔸}
    (hS : Tendsto (fun n : ℕ => (n : ℝ) • (S n - 1)) atTop (𝓝 a))
    (hT : Tendsto (fun n : ℕ => (n : ℝ) • (T n - 1)) atTop (𝓝 a)) :
    Tendsto (fun n => S n ^ n - T n ^ n) atTop (𝓝 0) := by
  set b : ℝ := ‖a‖ + 1 with hb
  have hb0 : 0 ≤ b := by positivity
  have small : ∀ {R : ℕ → 𝔸}, Tendsto (fun n : ℕ => (n : ℝ) • (R n - 1)) atTop (𝓝 a) →
      ∀ᶠ n : ℕ in atTop, ‖R n‖ ≤ Real.exp (b / n) := by
    intro R hR
    have h := hR.norm.eventually (gt_mem_nhds (show ‖a‖ < b by rw [hb]; linarith))
    filter_upwards [h, eventually_gt_atTop 0] with n hn hn0
    have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
    have h1 : ‖R n - 1‖ ≤ b / n := by
      rw [norm_smul, Real.norm_of_nonneg hn0'.le] at hn
      rw [le_div_iff₀ hn0', mul_comm]
      exact hn.le
    calc ‖R n‖ = ‖(R n - 1) + 1‖ := by rw [sub_add_cancel]
      _ ≤ ‖R n - 1‖ + 1 := (norm_add_le _ _).trans (by rw [norm_one])
      _ ≤ b / n + 1 := by linarith
      _ ≤ Real.exp (b / n) := Real.add_one_le_exp _
  have hdiff : Tendsto (fun n : ℕ => Real.exp b * ‖(n : ℝ) • (S n - 1) - (n : ℝ) • (T n - 1)‖)
      atTop (𝓝 0) := by
    simpa using ((hS.sub hT).norm).const_mul (Real.exp b)
  refine squeeze_zero_norm' ?_ hdiff
  filter_upwards [small hS, small hT, eventually_gt_atTop 0] with n hSn hTn hn0
  have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hc : (1 : ℝ) ≤ Real.exp (b / n) := Real.one_le_exp (by positivity)
  have hpow : Real.exp (b / n) ^ n = Real.exp b := by
    rw [← Real.exp_nat_mul]; congr 1; field_simp
  calc ‖S n ^ n - T n ^ n‖ ≤ n * Real.exp (b / n) ^ n * ‖S n - T n‖ :=
        norm_pow_sub_pow_le hc hSn hTn n
    _ = Real.exp b * ‖(n : ℝ) • (S n - 1) - (n : ℝ) • (T n - 1)‖ := by
        rw [hpow, ← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_of_nonneg hn0'.le]
        ring

/-- If `f` has derivative `a` at `0` and `f 0 = 1`, then `n (f (1 / n) - 1)` tends to `a`. -/
lemma tendsto_smul_sub_one_of_hasDerivAt {f : ℝ → 𝔸} {a : 𝔸} (hf : HasDerivAt f a 0)
    (h0 : f 0 = 1) :
    Tendsto (fun n : ℕ => (n : ℝ) • (f ((n : ℝ)⁻¹) - 1)) atTop (𝓝 a) := by
  have h := hf.tendsto_slope_zero_right.comp
    (tendsto_inv_atTop_nhdsGT_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine h.congr fun n => ?_
  simp only [Function.comp_apply, zero_add, inv_inv, h0]

omit [NormOneClass 𝔸] in
/-- The derivative of `exp (u a)` at `u = 0`. -/
lemma hasDerivAt_exp_smul_zero [CompleteSpace 𝔸] (a : 𝔸) :
    HasDerivAt (fun u : ℝ => NormedSpace.exp (u • a)) a 0 := by
  have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) a 0
  rwa [zero_smul, NormedSpace.exp_zero, one_mul] at h

/-- The Lie product formula in a Banach algebra. -/
lemma tendsto_exp_mul_exp_pow_of_complete [CompleteSpace 𝔸] (a b : 𝔸) :
    Tendsto (fun n : ℕ => (NormedSpace.exp ((n : ℝ)⁻¹ • a) * NormedSpace.exp ((n : ℝ)⁻¹ • b)) ^ n)
      atTop (𝓝 (NormedSpace.exp (a + b))) := by
  have hS := tendsto_smul_sub_one_of_hasDerivAt (hasDerivAt_exp_smul_zero (a + b)) (by simp)
  have hT := tendsto_smul_sub_one_of_hasDerivAt
    (f := fun u : ℝ => NormedSpace.exp (u • a) * NormedSpace.exp (u • b)) (a := a + b)
    (((hasDerivAt_exp_smul_zero a).mul (hasDerivAt_exp_smul_zero b)).congr_deriv (by simp)) (by simp)
  have h := (tendsto_pow_sub_pow hS hT).const_sub (NormedSpace.exp (a + b))
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn0
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast hn0.ne'
  have e : NormedSpace.exp ((n : ℝ)⁻¹ • (a + b)) ^ n = NormedSpace.exp (a + b) := by
    letI : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
    rw [← NormedSpace.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hn, one_smul]
  change NormedSpace.exp (a + b) - (NormedSpace.exp ((n : ℝ)⁻¹ • (a + b)) ^ n -
    (NormedSpace.exp ((n : ℝ)⁻¹ • a) * NormedSpace.exp ((n : ℝ)⁻¹ • b)) ^ n) = _
  rw [e, sub_sub_cancel]

end LieProduct

set_option backward.isDefEq.respectTransparency false in
open scoped Matrix.Norms.Operator in
/-- **The Lie product formula** for real matrices. -/
theorem tendsto_exp_mul_exp_pow [Nonempty X] (A B : Matrix X X ℝ) :
    Tendsto (fun n : ℕ => (NormedSpace.exp ((n : ℝ)⁻¹ • A) * NormedSpace.exp ((n : ℝ)⁻¹ • B)) ^ n)
      atTop (𝓝 (NormedSpace.exp (A + B))) :=
  tendsto_exp_mul_exp_pow_of_complete A B

/-! ### Golden-Thompson -/

open scoped Matrix.Norms.Operator in
/-- **The Golden-Thompson inequality** for real symmetric matrices. -/
theorem trace_exp_add_le {A B : Matrix X X ℝ} (hA : A.IsSymm) (hB : B.IsSymm) :
    trace (NormedSpace.exp (A + B)) ≤ trace (NormedSpace.exp A * NormedSpace.exp B) := by
  rcases isEmpty_or_nonempty X with hX | hX
  · simp [Matrix.trace]
  have hseq : Tendsto (fun r : ℕ => 2 ^ r) atTop (atTop : Filter ℕ) :=
    tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  have hlim := (tendsto_exp_mul_exp_pow A B).comp hseq
  have htr : Continuous fun M : Matrix X X ℝ => trace M := continuous_id.matrix_trace
  have h := (htr.tendsto _).comp hlim
  refine le_of_tendsto h (Eventually.of_forall fun r => ?_)
  have hn : ((2 ^ r : ℕ) : ℝ) ≠ 0 := by positivity
  have e : ∀ C : Matrix X X ℝ,
      NormedSpace.exp (((2 ^ r : ℕ) : ℝ)⁻¹ • C) ^ 2 ^ r = NormedSpace.exp C := by
    intro C
    rw [← Matrix.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hn, one_smul]
  have hs : ∀ {C : Matrix X X ℝ}, C.IsSymm →
      (NormedSpace.exp (((2 ^ r : ℕ) : ℝ)⁻¹ • C)).IsSymm := fun hC => (hC.smul _).exp
  have h := trace_mul_pow_le r (hs hA) (hs hB)
  rw [e A, e B] at h
  exact h

end FullDeckCutoff
