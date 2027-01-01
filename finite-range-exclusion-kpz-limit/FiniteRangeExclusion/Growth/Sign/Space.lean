/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Sign.Classes
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-!
# The Banach space of functions that differ from a multiple of `a` by something summable

A pair `e = (c, u)`, `c` a number and `u` in `ℓ¹`, stands for every function `f` with
`ν * f = c * (ν * a) + u` (`Rep ν a e f`).  An operator `A` on functions for which `ν * A a` is summable
and which acts on summable functions has a counterpart `T` on such pairs (`Lift`, `exists_lift`), and
`exp (t T)` is the counterpart of `flow A t` (`Lift.rep_exp`).  The adjoint operator acts on bounded
functions, and `∑ B * flow R t f = ∑ (flow R' t B) * f` (`tsum_mul_flow`).
-/

@[expose] public section

set_option autoImplicit false

open NormedSpace
open scoped Nat ENNReal

namespace FiniteRangeExclusion.Growth.Sign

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

theorem summable_L1 (u : L1 X) : Summable fun h => u h := by
  have h1 := (memℓp_gen_iff (p := (1 : ℝ≥0∞)) (by rw [ENNReal.toReal_one]; exact one_pos)).1
    (lp.memℓp u)
  simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs] at h1
  exact summable_abs_iff.1 h1

theorem norm_L1 (u : L1 X) : ‖u‖ = ∑' h, |u h| := by
  have h1 := lp.norm_eq_tsum_rpow (p := (1 : ℝ≥0∞)) (by rw [ENNReal.toReal_one]; exact one_pos) u
  simpa only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs, div_one] using h1

/-- Evaluation at a point. -/
noncomputable def evalL1 (h : X) : L1 X →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun u => u h
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } 1 fun u => by
    rw [one_mul]
    exact lp.norm_apply_le_norm one_ne_zero u h

theorem evalL1_apply (h : X) (u : L1 X) : evalL1 h u = u h := rfl

theorem summable_bdd_mul_L1 {B : X → ℝ} (hB : Bdd B) (u : L1 X) : Summable fun h => B h * u h := by
  obtain ⟨M, hM⟩ := hB
  refine Summable.of_norm_bounded ((summable_L1 u).abs.mul_left M) fun h => ?_
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right (hM h) (abs_nonneg _)

/-- The sum of `B * u` for a bounded function `B`. -/
noncomputable def pair (B : X → ℝ) (hB : Bdd B) : L1 X →L[ℝ] ℝ :=
  LinearMap.mkContinuousOfExistsBound
    { toFun := fun u => ∑' h, B h * u h
      map_add' := fun u ψ => by
        rw [← (summable_bdd_mul_L1 hB u).tsum_add (summable_bdd_mul_L1 hB ψ)]
        exact tsum_congr fun h => mul_add _ _ _
      map_smul' := fun c u => by
        rw [RingHom.id_apply, smul_eq_mul, ← tsum_mul_left]
        exact tsum_congr fun h => mul_left_comm _ _ _ } (by
    obtain ⟨M, hM⟩ := id hB
    refine ⟨M, fun u => ?_⟩
    have h1 : Summable fun h => ‖B h * u h‖ := by
      simp only [Real.norm_eq_abs]
      exact (summable_bdd_mul_L1 hB u).abs
    have h2 : ∀ h, ‖B h * u h‖ ≤ M * |u h| := fun h => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hM h) (abs_nonneg _)
    calc ‖∑' h, B h * u h‖ ≤ ∑' h, ‖B h * u h‖ := norm_tsum_le_tsum_norm h1
      _ ≤ ∑' h, M * |u h| := h1.tsum_le_tsum h2 ((summable_L1 u).abs.mul_left M)
      _ = M * ‖u‖ := by rw [tsum_mul_left, norm_L1])

theorem pair_apply (B : X → ℝ) (hB : Bdd B) (u : L1 X) : pair B hB u = ∑' h, B h * u h := rfl

/-! ### Pairs and the functions they stand for -/

/-- Pairs of a number and a summable function. -/
abbrev Pairs (X : Type*) := ℝ × L1 X

/-- `e = (c, u)` stands for `f`: `ν * f = c * (ν * a) + u`. -/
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

/-- The operator `(c, u) ↦ (γ * c, c * ψ + T u)`. -/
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
    ∃ T : L1 X →L[ℝ] L1 X, ∀ (u : L1 X) (f : X → ℝ), (∀ h, ν h * f h = u h) →
      ∀ h, ν h * A f h = T u h := by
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
  -- the function `u / ν`, and `0` where `ν` is `0`
  let cut : L1 X → X → ℝ := fun u h => (ν h)⁻¹ * u h
  have hcut1 : ∀ (u : L1 X) (h : X), ν h ≠ 0 → ν h * cut u h = u h := fun u h hν =>
    mul_inv_cancel_left₀ hν (u h)
  have hcut2 : ∀ (u : L1 X) (h : X), |ν h * cut u h| ≤ |u h| := by
    intro u h
    by_cases hν : ν h = 0
    · rw [hν, zero_mul, abs_zero]
      exact abs_nonneg _
    · rw [hcut1 u h hν]
  have hcut : ∀ u : L1 X, Summable fun h => ν h * cut u h := by
    intro u
    refine Summable.of_norm_bounded (summable_L1 u).abs fun h => ?_
    rw [Real.norm_eq_abs]
    exact hcut2 u h
  have hle : ∀ u : L1 X, ∑' h, |ν h * cut u h| ≤ ∑' h, |u h| := fun u =>
    (hcut u).abs.tsum_le_tsum (hcut2 u) (summable_L1 u).abs
  have hadd : ∀ u ψ : L1 X, cut (u + ψ) = cut u + cut ψ := fun u ψ => funext fun h => mul_add _ _ _
  have hsmul : ∀ (c : ℝ) (u : L1 X), cut (c • u) = c • cut u := fun c u =>
    funext fun h => mul_left_comm _ _ _
  let T : L1 X →ₗ[ℝ] L1 X :=
    { toFun := fun u => toL1 (fun h => ν h * A (cut u) h) (hC _ (hcut u)).1
      map_add' := fun u ψ => lp.ext (funext fun h => by
        change ν h * A (cut (u + ψ)) h = ν h * A (cut u) h + ν h * A (cut ψ) h
        rw [hadd, map_add, Pi.add_apply, mul_add])
      map_smul' := fun c u => lp.ext (funext fun h => by
        change ν h * A (cut (c • u)) h = c * (ν h * A (cut u) h)
        rw [hsmul, map_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm]) }
  have hT : ∃ C, ∀ u, ‖T u‖ ≤ C * ‖u‖ := by
    refine ⟨|C|, fun u => ?_⟩
    have h1 : ‖T u‖ = ∑' h, |ν h * A (cut u) h| := norm_L1 (T u)
    rw [h1, norm_L1 u]
    refine (hC _ (hcut u)).2.trans ?_
    exact mul_le_mul (le_abs_self C) (hle u) (tsum_nonneg fun h => abs_nonneg _) (abs_nonneg C)
  refine ⟨T.mkContinuousOfExistsBound hT, fun u f hf h => ?_⟩
  change ν h * A f h = ν h * A (cut u) h
  refine hdiff f (cut u) (fun g => ?_) h
  by_cases hν : ν g = 0
  · rw [hν, zero_mul, zero_mul]
  · rw [hf g, hcut1 u g hν]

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
  have hop : ∃ C, ∀ u : L1 X, ∑' h, |H h * u h| ≤ C * ∑' h, |u h| := by
    obtain ⟨M, hM⟩ := id hb
    refine ⟨M, fun u => ?_⟩
    rw [← tsum_mul_left]
    refine (summable_bdd_mul_L1 hb u).abs.tsum_le_tsum (fun h => ?_) ((summable_L1 u).abs.mul_left M)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hM h) (abs_nonneg _)
  let T : L1 X →ₗ[ℝ] L1 X :=
    { toFun := fun u => toL1 (fun h => H h * u h) (summable_bdd_mul_L1 hb u)
      map_add' := fun u ψ => lp.ext (funext fun h => mul_add _ _ _)
      map_smul' := fun c u => lp.ext (funext fun h => mul_left_comm _ _ _) }
  have hT : ∃ C, ∀ u, ‖T u‖ ≤ C * ‖u‖ := by
    obtain ⟨C, hC⟩ := hop
    refine ⟨C, fun u => ?_⟩
    have h1 : ‖T u‖ = ∑' h, |H h * u h| := norm_L1 (T u)
    rw [h1, norm_L1 u]
    exact hC u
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

/-- The double series of `∑ B * e^(t A) f` converges absolutely. -/
theorem summable_series {b : ℕ → X → ℝ} {C M : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hb : ∀ n h, |b n h| ≤ C ^ n * M) (t : ℝ) {g : X → ℝ} (hg : Summable g) :
    Summable (Function.uncurry fun (n : ℕ) (h : X) => t ^ n / n ! * (b n h * g h)) := by
  have s1 : Summable fun n : ℕ => (|t| * C) ^ n / n ! * M :=
    (Real.summable_pow_div_factorial (|t| * C)).mul_right M
  have p1 : ∀ n : ℕ, 0 ≤ (|t| * C) ^ n / n ! * M := fun n =>
    mul_nonneg (div_nonneg (pow_nonneg (mul_nonneg (abs_nonneg t) hC) n) (Nat.cast_nonneg _)) hM
  have h2 := s1.mul_of_nonneg hg.abs p1 fun h => abs_nonneg (g h)
  refine Summable.of_norm_bounded h2 fun p => ?_
  obtain ⟨n, h⟩ := p
  change ‖t ^ n / n ! * (b n h * g h)‖ ≤ (|t| * C) ^ n / n ! * M * |g h|
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_pow, Nat.abs_cast, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  calc |t| ^ n / n ! * |b n h| ≤ |t| ^ n / n ! * (C ^ n * M) :=
        mul_le_mul_of_nonneg_left (hb n h)
          (div_nonneg (pow_nonneg (abs_nonneg t) n) (Nat.cast_nonneg _))
    _ = (|t| * C) ^ n / n ! * M := by
        rw [mul_pow]
        ring

/-- The sum of `B * (second coordinate of e^(t T) e)`, as a series. -/
theorem hasSum_pair_exp (T : Pairs X →L[ℝ] Pairs X) (t : ℝ) (e : Pairs X) {B : X → ℝ}
    (hB : Bdd B) :
    HasSum (fun n : ℕ => t ^ n / n ! * ∑' h, B h * ((T ^ n) e).2 h)
      (∑' h, B h * (exp (t • T) e).2 h) := by
  obtain ⟨L, hL⟩ : ∃ L : Pairs X →L[ℝ] ℝ, ∀ x, L x = ∑' h, B h * x.2 h :=
    ⟨(pair B hB).comp (ContinuousLinearMap.snd ℝ ℝ (L1 X)), fun _ => rfl⟩
  have h1 := hasSum_exp_apply T t e L
  simp only [hL, smul_eq_mul] at h1
  exact h1

/-- **The adjoint semigroup**: `∑ B * e^(t A) f = ∑ (e^(t A') B) * f`. -/
theorem tsum_mul_flow (hA : Dual ν A A') {a : X → ℝ} {T : Pairs X →L[ℝ] Pairs X}
    (hT : Lift ν a T A) {B : X → ℝ} (hB : Bdd B) (t : ℝ) {e : Pairs X} (he : e.1 = 0)
    {f : X → ℝ} (hf : Rep ν a e f) :
    ∑' h, B h * (exp (t • T) e).2 h = ∑' h, flow A' t B h * e.2 h := by
  obtain ⟨g, hg⟩ : ∃ g : X → ℝ, ∀ h, g h = e.2 h := ⟨fun h => e.2 h, fun _ => rfl⟩
  have hf' : ∀ h, ν h * f h = g h := fun h => by
    rw [hf h, he, zero_mul, zero_add, hg]
  have hgs : Summable g := (summable_L1 e.2).congr fun h => (hg h).symm
  have hfs : Summable fun h => ν h * f h := hgs.congr fun h => (hf' h).symm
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
  have hterm : ∀ n : ℕ, ∑' h, B h * ((T ^ n) e).2 h = ∑' h, (A' ^ n) B h * g h := by
    intro n
    have h1 := (tsum_mul_pow hA n hB hfs).2
    calc ∑' h, B h * ((T ^ n) e).2 h = ∑' h, ν h * (B h * (A ^ n) f h) :=
          tsum_congr fun h => by rw [hpow, mul_left_comm]
      _ = ∑' h, ν h * ((A' ^ n) B h * f h) := h1
      _ = ∑' h, (A' ^ n) B h * g h :=
          tsum_congr fun h => by rw [mul_left_comm, hf']
  have h1 := (hasSum_pair_exp T t e hB).tsum_eq
  simp only [hterm] at h1
  obtain ⟨C, M, hC, hM, hb⟩ := pow_bdd hA hB
  have hcomm := (summable_series hC hM hb t hgs).tsum_comm
  calc ∑' h, B h * (exp (t • T) e).2 h
      = ∑' n : ℕ, t ^ n / n ! * ∑' h, (A' ^ n) B h * g h := h1.symm
    _ = ∑' n : ℕ, ∑' h, t ^ n / n ! * ((A' ^ n) B h * g h) :=
        tsum_congr fun n => tsum_mul_left.symm
    _ = ∑' h, ∑' n : ℕ, t ^ n / n ! * ((A' ^ n) B h * g h) := hcomm.symm
    _ = ∑' h, flow A' t B h * e.2 h := tsum_congr fun h => by
        rw [flow, ← tsum_mul_right, hg]
        exact tsum_congr fun n => (mul_assoc _ _ _).symm

end Adjoint

end FiniteRangeExclusion.Growth.Sign
