import GroupApproximation.Growth.Sign.Classes
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-!
# The Banach space of functions that differ from a multiple of `a` by something summable

A pair `e = (c, φ)`, `c` a number and `φ` in `ℓ¹`, stands for every function `f` with
`ν * f = c * (ν * a) + φ` (`Rep ν a e f`).  An operator `A` on functions for which `ν * A a` is summable
and which acts on summable functions has a counterpart `T` on such pairs (`Lift`, `exists_lift`), and
`exp (t T)` is the counterpart of `flow A t` (`Lift.rep_exp`).  The adjoint operator acts on bounded
functions, and `∑ B * flow R t f = ∑ (flow R' t B) * f` (`tsum_mul_flow`).
-/

set_option autoImplicit false

open NormedSpace
open scoped Nat ENNReal

namespace GroupApproximation.Growth.Sign

variable {X : Type*}

/-! ### Summable functions as a Banach space -/

/-- The summable functions on `X`, with the sum of the absolute values as norm. -/
abbrev L1 (X : Type*) := lp (fun _ : X => ℝ) 1

theorem memℓp_one {f : X → ℝ} (hf : Summable f) : Memℓp (E := fun _ : X => ℝ) f 1 := by
  refine (memℓp_gen_iff (by rw [ENNReal.toReal_one]; exact one_pos)).2 ?_
  simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs]
  exact hf.abs

/-- A summable function as a point of `L1 X`. -/
noncomputable def toL1 (f : X → ℝ) (hf : Summable f) : L1 X :=
  ⟨f, memℓp_one hf⟩

theorem toL1_apply (f : X → ℝ) (hf : Summable f) (h : X) : toL1 f hf h = f h := rfl

theorem summable_L1 (φ : L1 X) : Summable fun h => φ h := by
  have h1 := (memℓp_gen_iff (p := (1 : ℝ≥0∞)) (by rw [ENNReal.toReal_one]; exact one_pos)).1
    (lp.memℓp φ)
  simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs] at h1
  exact summable_abs_iff.1 h1

theorem norm_L1 (φ : L1 X) : ‖φ‖ = ∑' h, |φ h| := by
  have h1 := lp.norm_eq_tsum_rpow (p := (1 : ℝ≥0∞)) (by rw [ENNReal.toReal_one]; exact one_pos) φ
  simpa only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs, div_one] using h1

/-- Evaluation at a point. -/
noncomputable def evalL1 (h : X) : L1 X →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun φ => φ h
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } 1 fun φ => by
    rw [one_mul]
    exact lp.norm_apply_le_norm one_ne_zero φ h

theorem evalL1_apply (h : X) (φ : L1 X) : evalL1 h φ = φ h := rfl

theorem summable_bdd_mul_L1 {B : X → ℝ} (hB : Bdd B) (φ : L1 X) : Summable fun h => B h * φ h := by
  obtain ⟨M, hM⟩ := hB
  refine Summable.of_norm_bounded ((summable_L1 φ).abs.mul_left M) fun h => ?_
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right (hM h) (abs_nonneg _)

/-- The sum of `B * φ` for a bounded function `B`. -/
noncomputable def pair (B : X → ℝ) (hB : Bdd B) : L1 X →L[ℝ] ℝ :=
  LinearMap.mkContinuousOfExistsBound
    { toFun := fun φ => ∑' h, B h * φ h
      map_add' := fun φ ψ => by
        rw [← (summable_bdd_mul_L1 hB φ).tsum_add (summable_bdd_mul_L1 hB ψ)]
        exact tsum_congr fun h => mul_add _ _ _
      map_smul' := fun c φ => by
        rw [RingHom.id_apply, smul_eq_mul, ← tsum_mul_left]
        exact tsum_congr fun h => mul_left_comm _ _ _ } (by
    obtain ⟨M, hM⟩ := id hB
    refine ⟨M, fun φ => ?_⟩
    have h1 : Summable fun h => ‖B h * φ h‖ := by
      simp only [Real.norm_eq_abs]
      exact (summable_bdd_mul_L1 hB φ).abs
    have h2 : ∀ h, ‖B h * φ h‖ ≤ M * |φ h| := fun h => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hM h) (abs_nonneg _)
    calc ‖∑' h, B h * φ h‖ ≤ ∑' h, ‖B h * φ h‖ := norm_tsum_le_tsum_norm h1
      _ ≤ ∑' h, M * |φ h| := h1.tsum_le_tsum h2 ((summable_L1 φ).abs.mul_left M)
      _ = M * ‖φ‖ := by rw [tsum_mul_left, norm_L1])

theorem pair_apply (B : X → ℝ) (hB : Bdd B) (φ : L1 X) : pair B hB φ = ∑' h, B h * φ h := rfl

/-! ### Pairs and the functions they stand for -/

/-- Pairs of a number and a summable function. -/
abbrev Pairs (X : Type*) := ℝ × L1 X

/-- `e = (c, φ)` stands for `f`: `ν * f = c * (ν * a) + φ`. -/
def Rep (ν a : X → ℝ) (e : Pairs X) (f : X → ℝ) : Prop :=
  ∀ h, ν h * f h = e.1 * (ν h * a h) + e.2 h

/-- `T` is the counterpart of the operator `A`; its values have first coordinate `0`. -/
structure Lift (ν a : X → ℝ) (T : Pairs X →L[ℝ] Pairs X) (A : Op X) : Prop where
  fst : ∀ e, (T e).1 = 0
  rep : ∀ e f, Rep ν a e f → Rep ν a (T e) (A f)

/-- `T` is the counterpart of the multiplication by `H`; it keeps the first coordinate. -/
structure MulLift (ν a : X → ℝ) (T : Pairs X →L[ℝ] Pairs X) (H : X → ℝ) : Prop where
  fst : ∀ e, (T e).1 = e.1
  rep : ∀ e f, Rep ν a e f → Rep ν a (T e) (H * f)

/-- The operator `(c, φ) ↦ (γ * c, c * ψ + T φ)`. -/
noncomputable def block (γ : ℝ) (ψ : L1 X) (T : L1 X →L[ℝ] L1 X) : Pairs X →L[ℝ] Pairs X :=
  (γ • ContinuousLinearMap.fst ℝ ℝ (L1 X)).prod
    ((ContinuousLinearMap.fst ℝ ℝ (L1 X)).smulRight ψ + T.comp (ContinuousLinearMap.snd ℝ ℝ (L1 X)))

theorem block_fst (γ : ℝ) (ψ : L1 X) (T : L1 X →L[ℝ] L1 X) (e : Pairs X) :
    (block γ ψ T e).1 = γ * e.1 := rfl

theorem block_snd (γ : ℝ) (ψ : L1 X) (T : L1 X →L[ℝ] L1 X) (e : Pairs X) (h : X) :
    (block γ ψ T e).2 h = e.1 * ψ h + T e.2 h := rfl

/-- An operator that acts on `ν`-summable functions acts on `L1 X`, and the function `f` may be changed
where `ν` vanishes. -/
theorem exists_op {ν : X → ℝ} {A : Op X}
    (hA : ∃ C, ∀ f, (Summable fun h => ν h * f h) →
      (Summable fun h => ν h * A f h) ∧ ∑' h, |ν h * A f h| ≤ C * ∑' h, |ν h * f h|) :
    ∃ T : L1 X →L[ℝ] L1 X, ∀ (φ : L1 X) (f : X → ℝ), (∀ h, ν h * f h = φ h) →
      ∀ h, ν h * A f h = T φ h := by
  obtain ⟨C, hC⟩ := hA
  -- functions that vanish where `ν` does not are sent to such functions
  have hzero : ∀ f : X → ℝ, (∀ h, ν h * f h = 0) → ∀ h, ν h * A f h = 0 := by
    intro f hf h
    have h0 : Summable fun h => ν h * f h := by
      simp only [hf]
      exact summable_zero
    obtain ⟨h1, h2⟩ := hC f h0
    have h3 : ∑' h, |ν h * f h| = 0 := by
      simp only [hf, abs_zero, tsum_zero]
    rw [h3, mul_zero] at h2
    have h4 := (h1.abs.le_tsum h fun j _ => abs_nonneg _).trans h2
    exact abs_nonpos_iff.1 h4
  have hdiff : ∀ f g : X → ℝ, (∀ h, ν h * f h = ν h * g h) → ∀ h, ν h * A f h = ν h * A g h := by
    intro f g hfg h
    have h1 := hzero (f - g) (fun h => by rw [Pi.sub_apply, mul_sub, hfg h, sub_self]) h
    rw [map_sub, Pi.sub_apply, mul_sub] at h1
    exact sub_eq_zero.1 h1
  -- the function `φ / ν`, and `0` where `ν` is `0`
  let cut : L1 X → X → ℝ := fun φ h => (ν h)⁻¹ * φ h
  have hcut1 : ∀ (φ : L1 X) (h : X), ν h ≠ 0 → ν h * cut φ h = φ h := fun φ h hν =>
    mul_inv_cancel_left₀ hν (φ h)
  have hcut2 : ∀ (φ : L1 X) (h : X), |ν h * cut φ h| ≤ |φ h| := by
    intro φ h
    by_cases hν : ν h = 0
    · rw [hν, zero_mul, abs_zero]
      exact abs_nonneg _
    · rw [hcut1 φ h hν]
  have hcut : ∀ φ : L1 X, Summable fun h => ν h * cut φ h := by
    intro φ
    refine Summable.of_norm_bounded (summable_L1 φ).abs fun h => ?_
    rw [Real.norm_eq_abs]
    exact hcut2 φ h
  have hle : ∀ φ : L1 X, ∑' h, |ν h * cut φ h| ≤ ∑' h, |φ h| := fun φ =>
    (hcut φ).abs.tsum_le_tsum (hcut2 φ) (summable_L1 φ).abs
  have hadd : ∀ φ ψ : L1 X, cut (φ + ψ) = cut φ + cut ψ := fun φ ψ => funext fun h => mul_add _ _ _
  have hsmul : ∀ (c : ℝ) (φ : L1 X), cut (c • φ) = c • cut φ := fun c φ =>
    funext fun h => mul_left_comm _ _ _
  let T : L1 X →ₗ[ℝ] L1 X :=
    { toFun := fun φ => toL1 (fun h => ν h * A (cut φ) h) (hC _ (hcut φ)).1
      map_add' := fun φ ψ => lp.ext (funext fun h => by
        change ν h * A (cut (φ + ψ)) h = ν h * A (cut φ) h + ν h * A (cut ψ) h
        rw [hadd, map_add, Pi.add_apply, mul_add])
      map_smul' := fun c φ => lp.ext (funext fun h => by
        change ν h * A (cut (c • φ)) h = c * (ν h * A (cut φ) h)
        rw [hsmul, map_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm]) }
  have hT : ∃ C, ∀ φ, ‖T φ‖ ≤ C * ‖φ‖ := by
    refine ⟨|C|, fun φ => ?_⟩
    have h1 : ‖T φ‖ = ∑' h, |ν h * A (cut φ) h| := norm_L1 (T φ)
    rw [h1, norm_L1 φ]
    refine (hC _ (hcut φ)).2.trans ?_
    exact mul_le_mul (le_abs_self C) (hle φ) (tsum_nonneg fun h => abs_nonneg _) (abs_nonneg C)
  refine ⟨T.mkContinuousOfExistsBound hT, fun φ f hf h => ?_⟩
  change ν h * A f h = ν h * A (cut φ) h
  refine hdiff f (cut φ) (fun g => ?_) h
  by_cases hν : ν g = 0
  · rw [hν, zero_mul, zero_mul]
  · rw [hf g, hcut1 φ g hν]

/-- Every operator that acts on summable functions and sends `a` to a summable function has a
counterpart. -/
theorem exists_lift {ν a : X → ℝ} {A : Op X}
    (hA : ∃ C, ∀ f, (Summable fun h => ν h * f h) →
      (Summable fun h => ν h * A f h) ∧ ∑' h, |ν h * A f h| ≤ C * ∑' h, |ν h * f h|)
    (ha : Summable fun h => ν h * A a h) : ∃ T, Lift ν a T A := by
  obtain ⟨T, hT⟩ := exists_op hA
  refine ⟨block 0 (toL1 _ ha) T, fun e => ?_, fun e f hf h => ?_⟩
  · rw [block_fst, zero_mul]
  · have h1 := hT e.2 (f - e.1 • a) (fun h => by
      rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, hf h]
      ring) h
    rw [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub] at h1
    rw [block_fst, block_snd, ← h1, toL1_apply]
    ring

/-- The multiplication by a factor has a counterpart. -/
theorem exists_mulLift {ν a H : X → ℝ} (hH : Factor ν a H) : ∃ T, MulLift ν a T H := by
  obtain ⟨hb, hs⟩ := hH
  have hop : ∃ C, ∀ φ : L1 X, ∑' h, |H h * φ h| ≤ C * ∑' h, |φ h| := by
    obtain ⟨M, hM⟩ := id hb
    refine ⟨M, fun φ => ?_⟩
    rw [← tsum_mul_left]
    refine (summable_bdd_mul_L1 hb φ).abs.tsum_le_tsum (fun h => ?_) ((summable_L1 φ).abs.mul_left M)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hM h) (abs_nonneg _)
  let T : L1 X →ₗ[ℝ] L1 X :=
    { toFun := fun φ => toL1 (fun h => H h * φ h) (summable_bdd_mul_L1 hb φ)
      map_add' := fun φ ψ => lp.ext (funext fun h => mul_add _ _ _)
      map_smul' := fun c φ => lp.ext (funext fun h => mul_left_comm _ _ _) }
  have hT : ∃ C, ∀ φ, ‖T φ‖ ≤ C * ‖φ‖ := by
    obtain ⟨C, hC⟩ := hop
    refine ⟨C, fun φ => ?_⟩
    have h1 : ‖T φ‖ = ∑' h, |H h * φ h| := norm_L1 (T φ)
    rw [h1, norm_L1 φ]
    exact hC φ
  refine ⟨block 1 (toL1 _ hs) (T.mkContinuousOfExistsBound hT), fun e => ?_, fun e f hf h => ?_⟩
  · rw [block_fst, one_mul]
  · have h1 : T.mkContinuousOfExistsBound hT e.2 h = H h * e.2 h := rfl
    rw [block_fst, block_snd, h1, toL1_apply, Pi.mul_apply, mul_left_comm, hf h]
    ring

/-- The value at `e` of the exponential, as a series. -/
theorem hasSum_exp_apply {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (T : Pairs X →L[ℝ] Pairs X) (t : ℝ) (e : Pairs X) (L : Pairs X →L[ℝ] Y) :
    HasSum (fun n : ℕ => (t ^ n / n !) • L ((T ^ n) e)) (L (exp (t • T) e)) := by
  have h1 := (L.comp (ContinuousLinearMap.apply ℝ (Pairs X) e)).hasSum
    (exp_series_hasSum_exp' (𝕂 := ℝ) (t • T))
  have e1 : (fun n : ℕ => (t ^ n / n !) • L ((T ^ n) e)) = fun n : ℕ =>
      (L.comp (ContinuousLinearMap.apply ℝ (Pairs X) e)) (((n ! : ℝ)⁻¹) • (t • T) ^ n) := by
    funext n
    have h2 : (L.comp (ContinuousLinearMap.apply ℝ (Pairs X) e)) (T ^ n) = L ((T ^ n) e) := rfl
    rw [smul_pow, smul_smul, map_smul, div_eq_inv_mul, h2]
  rw [e1]
  exact h1

namespace Lift

variable {ν a : X → ℝ} {T S : Pairs X →L[ℝ] Pairs X} {A B : Op X}

theorem add (hT : Lift ν a T A) (hS : Lift ν a S B) : Lift ν a (T + S) (A + B) where
  fst e := by
    change (T e).1 + (S e).1 = 0
    rw [hT.fst, hS.fst, add_zero]
  rep e f hf h := by
    have h1 := hT.rep e f hf h
    have h2 := hS.rep e f hf h
    change ν h * (A f h + B f h) = ((T e).1 + (S e).1) * (ν h * a h) + ((T e).2 h + (S e).2 h)
    rw [mul_add, h1, h2]
    ring

theorem smul (hT : Lift ν a T A) (c : ℝ) : Lift ν a (c • T) (c • A) where
  fst e := by
    change c * (T e).1 = 0
    rw [hT.fst, mul_zero]
  rep e f hf h := by
    have h1 := hT.rep e f hf h
    change ν h * (c * A f h) = c * (T e).1 * (ν h * a h) + c * (T e).2 h
    rw [mul_left_comm, h1]
    ring

theorem zero : Lift ν a (0 : Pairs X →L[ℝ] Pairs X) (0 : Op X) where
  fst _ := rfl
  rep e f _ h := by
    change ν h * 0 = 0 * (ν h * a h) + 0
    ring

theorem sum {ι : Type*} (s : Finset ι) {T : ι → Pairs X →L[ℝ] Pairs X} {A : ι → Op X}
    (h : ∀ i, Lift ν a (T i) (A i)) : Lift ν a (∑ i ∈ s, T i) (∑ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i).add ih

theorem rep_pow (hT : Lift ν a T A) {e : Pairs X} {f : X → ℝ} (hf : Rep ν a e f) (n : ℕ) :
    Rep ν a ((T ^ n) e) ((A ^ n) f) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    exact hf
  | succ n ih =>
    rw [pow_succ', pow_succ']
    exact hT.rep _ _ ih

theorem fst_exp (hT : Lift ν a T A) (t : ℝ) (e : Pairs X) : (exp (t • T) e).1 = e.1 := by
  have h1 := hasSum_exp_apply T t e (ContinuousLinearMap.fst ℝ ℝ (L1 X))
  have h2 : HasSum (fun n : ℕ => (t ^ n / n !) • (ContinuousLinearMap.fst ℝ ℝ (L1 X)) ((T ^ n) e))
      ((t ^ 0 / (0 ! : ℕ)) • (ContinuousLinearMap.fst ℝ ℝ (L1 X)) ((T ^ 0) e)) := by
    refine hasSum_single 0 fun n hn => ?_
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h3 : (ContinuousLinearMap.fst ℝ ℝ (L1 X)) ((T ^ (m + 1)) e) = 0 := by
      rw [pow_succ']
      exact hT.fst _
    rw [h3, smul_zero]
  have h4 := h1.unique h2
  rw [pow_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul] at h4
  exact h4

/-- `exp (t T)` is the counterpart of `flow A t`. -/
theorem rep_exp (hT : Lift ν a T A) (t : ℝ) {e : Pairs X} {f : X → ℝ} (hf : Rep ν a e f) :
    Rep ν a (exp (t • T) e) (flow A t f) := by
  intro h
  let L : Pairs X →L[ℝ] ℝ := (ν h * a h) • ContinuousLinearMap.fst ℝ ℝ (L1 X) +
    (evalL1 h).comp (ContinuousLinearMap.snd ℝ ℝ (L1 X))
  have hL : ∀ e : Pairs X, L e = e.1 * (ν h * a h) + e.2 h := fun e => by
    change (ν h * a h) * e.1 + e.2 h = _
    rw [mul_comm]
  have h1 := hasSum_exp_apply T t e L
  rw [← hL, ← h1.tsum_eq, flow, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [hL, ← hT.rep_pow hf n h, smul_eq_mul, mul_left_comm]

end Lift

/-! ### The adjoint operator on bounded functions -/

section Adjoint

variable {ν : X → ℝ} {A A' : Op X}

theorem pow_bdd (hA : Dual ν A A') {B : X → ℝ} (hB : Bdd B) :
    ∃ C M : ℝ, 0 ≤ C ∧ 0 ≤ M ∧ ∀ (n : ℕ) (h : X), |(A' ^ n) B h| ≤ C ^ n * M := by
  obtain ⟨C, hC⟩ := hA.bdd
  obtain ⟨M, hM⟩ := hB
  refine ⟨|C|, |M|, abs_nonneg C, abs_nonneg M, fun n => ?_⟩
  induction n with
  | zero =>
    intro h
    rw [pow_zero, pow_zero, one_mul]
    exact (hM h).trans (le_abs_self M)
  | succ n ih =>
    intro h
    rw [pow_succ' A' n]
    refine (hC _ _ ih h).trans ?_
    rw [pow_succ' (|C|) n, mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_abs_self C)
      (mul_nonneg (pow_nonneg (abs_nonneg C) n) (abs_nonneg M))

theorem Dual.bdd_apply (hA : Dual ν A A') {B : X → ℝ} (hB : Bdd B) : Bdd (A' B) := by
  obtain ⟨C, hC⟩ := hA.bdd
  obtain ⟨M, hM⟩ := hB
  exact ⟨C * M, hC B M hM⟩

theorem bdd_flow (hA : Dual ν A A') {B : X → ℝ} (hB : Bdd B) (t : ℝ) : Bdd (flow A' t B) := by
  obtain ⟨C, M, hC, hM, hb⟩ := pow_bdd hA hB
  have hs : Summable fun n : ℕ => (|t| * C) ^ n / n ! * M :=
    (Real.summable_pow_div_factorial (|t| * C)).mul_right M
  have hle : ∀ h n, ‖t ^ n / n ! * (A' ^ n) B h‖ ≤ (|t| * C) ^ n / n ! * M := by
    intro h n
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast]
    calc |t| ^ n / n ! * |(A' ^ n) B h| ≤ |t| ^ n / n ! * (C ^ n * M) :=
          mul_le_mul_of_nonneg_left (hb n h)
            (div_nonneg (pow_nonneg (abs_nonneg t) n) (Nat.cast_nonneg _))
      _ = (|t| * C) ^ n / n ! * M := by rw [mul_pow]; ring
  refine ⟨∑' n : ℕ, (|t| * C) ^ n / n ! * M, fun h => ?_⟩
  have h1 : Summable fun n : ℕ => ‖t ^ n / n ! * (A' ^ n) B h‖ :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) (hle h) hs
  exact (norm_tsum_le_tsum_norm h1).trans (h1.tsum_le_tsum (hle h) hs)

/-- `∑ B * A^n f = ∑ (A'^n B) * f`. -/
theorem tsum_mul_pow (hA : Dual ν A A') (n : ℕ) : ∀ {B f : X → ℝ}, Bdd B →
    (Summable fun h => ν h * f h) → (Summable fun h => ν h * (A ^ n) f h) ∧
      ∑' h, ν h * (B h * (A ^ n) f h) = ∑' h, ν h * ((A' ^ n) B h * f h) := by
  induction n with
  | zero =>
    intro B f _ hf
    rw [pow_zero, pow_zero]
    exact ⟨hf, rfl⟩
  | succ n ih =>
    intro B f hB hf
    obtain ⟨C, hC⟩ := hA.sum
    have h1 := (ih hB hf).1
    have h2 : (A ^ (n + 1)) f = A ((A ^ n) f) := by
      rw [pow_succ', Module.End.mul_apply]
    have h3 : (A' ^ (n + 1)) B = (A' ^ n) (A' B) := by
      rw [pow_succ, Module.End.mul_apply]
    rw [h2, h3]
    exact ⟨(hC _ h1).1, (hA.pairing _ _ h1 hB).trans (ih (hA.bdd_apply hB) hf).2⟩

/-- **The adjoint semigroup**: `∑ B * e^(t A) f = ∑ (e^(t A') B) * f`. -/
theorem tsum_mul_flow (hA : Dual ν A A') {a : X → ℝ} {T : Pairs X →L[ℝ] Pairs X}
    (hT : Lift ν a T A) {B : X → ℝ} (hB : Bdd B) (t : ℝ) {e : Pairs X} (he : e.1 = 0)
    {f : X → ℝ} (hf : Rep ν a e f) :
    ∑' h, B h * (exp (t • T) e).2 h = ∑' h, flow A' t B h * e.2 h := by
  have hf' : ∀ h, ν h * f h = e.2 h := fun h => by
    rw [hf h, he, zero_mul, zero_add]
  have hfs : Summable fun h => ν h * f h := by
    simp only [hf']
    exact summable_L1 e.2
  have hpow : ∀ (n : ℕ) (h : X), ((T ^ n) e).2 h = ν h * (A ^ n) f h := by
    intro n h
    have h1 : ((T ^ n) e).1 = 0 := by
      cases n with
      | zero =>
        rw [pow_zero]
        exact he
      | succ n =>
        rw [pow_succ']
        exact hT.fst _
    rw [hT.rep_pow hf n h, h1, zero_mul, zero_add]
  have hterm : ∀ n : ℕ, ∑' h, B h * ((T ^ n) e).2 h = ∑' h, (A' ^ n) B h * e.2 h := by
    intro n
    have h1 := (tsum_mul_pow hA n hB hfs).2
    calc ∑' h, B h * ((T ^ n) e).2 h = ∑' h, ν h * (B h * (A ^ n) f h) :=
          tsum_congr fun h => by rw [hpow, mul_left_comm]
      _ = ∑' h, ν h * ((A' ^ n) B h * f h) := h1
      _ = ∑' h, (A' ^ n) B h * e.2 h :=
          tsum_congr fun h => by rw [mul_left_comm, hf']
  have h1 : ∑' n : ℕ, t ^ n / n ! * ∑' h, (A' ^ n) B h * e.2 h =
      ∑' h, B h * (exp (t • T) e).2 h := by
    have h2 := (hasSum_exp_apply T t e
      ((pair B hB).comp (ContinuousLinearMap.snd ℝ ℝ (L1 X)))).tsum_eq
    rw [← h2.trans (pair_apply B hB (exp (t • T) e).2)]
    refine tsum_congr fun n => ?_
    rw [← hterm n]
    rfl
  obtain ⟨C, M, -, -, hb⟩ := pow_bdd hA hB
  have hK : Summable (Function.uncurry fun (n : ℕ) (h : X) =>
      t ^ n / n ! * ((A' ^ n) B h * e.2 h)) := by
    have h2 : Summable fun p : ℕ × X => (|t * C| ^ p.1 / (p.1)! * |M|) * |e.2 p.2| :=
      ((Real.summable_pow_div_factorial (|t * C|)).mul_right (|M|)).mul_of_nonneg
        (summable_L1 e.2).abs
        (fun n => mul_nonneg (div_nonneg (pow_nonneg (abs_nonneg _) n) (Nat.cast_nonneg _))
          (abs_nonneg M))
        fun h => abs_nonneg _
    refine Summable.of_norm_bounded h2 fun p => ?_
    obtain ⟨n, h⟩ := p
    change ‖t ^ n / n ! * ((A' ^ n) B h * e.2 h)‖ ≤ |t * C| ^ n / n ! * |M| * |e.2 h|
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_pow, Nat.abs_cast, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have h3 : |(A' ^ n) B h| ≤ |C| ^ n * |M| := by
      refine (hb n h).trans ((le_abs_self _).trans ?_)
      rw [abs_mul, abs_pow]
    calc |t| ^ n / n ! * |(A' ^ n) B h| ≤ |t| ^ n / n ! * (|C| ^ n * |M|) :=
          mul_le_mul_of_nonneg_left h3
            (div_nonneg (pow_nonneg (abs_nonneg t) n) (Nat.cast_nonneg _))
      _ = |t * C| ^ n / n ! * |M| := by rw [abs_mul, mul_pow]; ring
  have hcomm := hK.tsum_comm
  calc ∑' h, B h * (exp (t • T) e).2 h
      = ∑' n : ℕ, t ^ n / n ! * ∑' h, (A' ^ n) B h * e.2 h := h1.symm
    _ = ∑' n : ℕ, ∑' h, t ^ n / n ! * ((A' ^ n) B h * e.2 h) :=
        tsum_congr fun n => tsum_mul_left.symm
    _ = ∑' h, ∑' n : ℕ, t ^ n / n ! * ((A' ^ n) B h * e.2 h) := hcomm.symm
    _ = ∑' h, flow A' t B h * e.2 h := tsum_congr fun h => by
        rw [flow, ← tsum_mul_right]
        exact tsum_congr fun n => (mul_assoc _ _ _).symm

end Adjoint

end GroupApproximation.Growth.Sign
