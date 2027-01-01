/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Rings.Adjoint
public import FiniteRangeExclusion.Growth.Sign.Derivative
public import FiniteRangeExclusion.Growth.Sign.Interpolate

/-!
# Clocks as operators

* `flow_gen`: for bounded functions the semigroup `R.semi` of a family of clocks is the exponential
  series of its generator.  `flow_gen_add`: a constant `c` added to the generator gives the factor
  `exp (c * t)`.
* `dual_gen`: if `R'` is the adjoint of `R` for the weights `μ` up to the growth constant `c`, then the
  operators `R.gen` and `R'.gen + c` are adjoint to each other in the sense of `Dual`.
-/

@[expose] public section

set_option autoImplicit false

open Finset
open scoped Nat

namespace FiniteRangeExclusion.Growth.Sign

variable {Ω I I' : Type*} [Fintype I] [Fintype I'] {μ : Ω → ℝ} {R : Rings Ω I} {R' : Rings Ω I'}
  {c : ℝ}

theorem flow_gen {f : Ω → ℝ} (hf : R.Tame f) (t : ℝ) : flow R.gen t f = R.semi t f :=
  funext fun x => (Rings.hasSum_semi hf t x).tsum_eq

theorem flow_gen_add (c : ℝ) {f : Ω → ℝ} (hf : R.Tame f) (t : ℝ) :
    flow (R.gen + c • (1 : Op Ω)) t f = fun x => Real.exp (c * t) * R.semi t f x := by
  funext x
  obtain ⟨C, B, -, -, h⟩ := hf x
  have h1 := Rings.hasSum_exp_add (Rings.abs_gen_pow_le_nil h) (Rings.hasSum_semi hf t x) c
  rw [add_comm]
  exact h1.tsum_eq

theorem jump_nonneg (hR : R.Nonneg) (x y : Ω) : 0 ≤ R.jump x y := by
  unfold Rings.jump
  refine sum_nonneg fun i _ => ?_
  split_ifs
  · exact hR i
  · exact le_rfl

/-- One ring: the sum over all states that it can lead to. -/
theorem hasSum_jump (R : Rings Ω I) (f : Ω → ℝ) (x : Ω) :
    HasSum (fun y => R.jump x y * f y) (R.once f x) := by
  classical
  have h1 : ∀ i, HasSum (fun y => (if R.move i x = y then R.rate i else 0) * f y)
      (R.rate i * f (R.move i x)) := by
    intro i
    have h2 : HasSum (fun y => (if R.move i x = y then R.rate i else 0) * f y)
        ((if R.move i x = R.move i x then R.rate i else 0) * f (R.move i x)) :=
      hasSum_single (R.move i x) fun y hy => by rw [if_neg (Ne.symm hy), zero_mul]
    rwa [if_pos rfl] at h2
  have h3 := hasSum_sum (s := Finset.univ) fun i _ => h1 i
  refine h3.congr_fun fun y => ?_
  unfold Rings.jump
  rw [Finset.sum_mul]

/-- The joint sum over the state before and the state after one ring. -/
theorem summable_joint (h : Rings.IsAdjoint μ R R' c) (hμ : ∀ x, 0 ≤ μ x) (hR : R.Nonneg)
    {f : Ω → ℝ} (hf : Summable fun x => μ x * f x) :
    Summable fun p : Ω × Ω => μ p.2 * R.jump p.2 p.1 * f p.1 := by
  refine summable_abs_iff.1 ((summable_prod_of_nonneg
    (f := fun p : Ω × Ω => |μ p.2 * R.jump p.2 p.1 * f p.1|) fun p => abs_nonneg _).2 ⟨fun y => ?_, ?_⟩)
  · exact ((h.hasSum_inflow y).summable.mul_right (f y)).abs
  · refine (hf.abs.mul_left (c + R.total)).congr fun y => ?_
    have e1 : ∀ x, |μ x * R.jump x y * f y| = μ x * R.jump x y * |f y| := fun x => by
      rw [abs_mul, abs_of_nonneg (mul_nonneg (hμ x) (jump_nonneg hR x y))]
    have e2 := ((h.hasSum_inflow y).mul_right |f y|).tsum_eq
    change _ = ∑' x, |μ x * R.jump x y * f y|
    rw [tsum_congr e1, e2, abs_mul, abs_of_nonneg (hμ y), mul_assoc]

/-- One ring, forwards and backwards. -/
theorem hasSum_once (h : Rings.IsAdjoint μ R R' c) (hμ : ∀ x, 0 ≤ μ x) (hR : R.Nonneg)
    {f g : Ω → ℝ} (hf : Summable fun x => μ x * f x) (hg : Bdd g) :
    HasSum (fun x => μ x * (g x * R.once f x))
      (∑' y, μ y * ((R'.withIdle (R.total + c - R'.total)).once g y * f y)) := by
  obtain ⟨M, hM⟩ := hg
  have h1 : Summable fun p : Ω × Ω => g p.2 * (μ p.2 * R.jump p.2 p.1 * f p.1) := by
    refine Summable.of_norm_bounded ((summable_joint h hμ hR hf).abs.mul_left M) fun p => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hM p.2) (abs_nonneg _)
  have h2 : HasSum (fun y => μ y * ((R'.withIdle (R.total + c - R'.total)).once g y * f y))
      (∑' p : Ω × Ω, g p.2 * (μ p.2 * R.jump p.2 p.1 * f p.1)) := by
    refine h1.hasSum.prod_fiberwise fun y => ?_
    have h3 := (hasSum_jump (R'.withIdle (R.total + c - R'.total)) g y).mul_left (μ y * f y)
    have e : μ y * f y * (R'.withIdle (R.total + c - R'.total)).once g y =
        μ y * ((R'.withIdle (R.total + c - R'.total)).once g y * f y) := by ring
    rw [e] at h3
    refine h3.congr_fun fun x => ?_
    change g x * (μ x * R.jump x y * f y) = _
    rw [h.jump_withIdle x y]
    ring
  have h4 : HasSum (fun q : Ω × Ω => g q.1 * (μ q.1 * R.jump q.1 q.2 * f q.2))
      (∑' p : Ω × Ω, g p.2 * (μ p.2 * R.jump p.2 p.1 * f p.1)) :=
    (Equiv.prodComm Ω Ω).hasSum_iff.2 h1.hasSum
  rw [h2.tsum_eq]
  refine h4.prod_fiberwise fun x => ?_
  have h5 := (hasSum_jump R f x).mul_left (μ x * g x)
  rw [mul_assoc] at h5
  refine h5.congr_fun fun y => ?_
  change g x * (μ x * R.jump x y * f y) = _
  ring

theorem once_withIdle_one (R : Rings Ω I) (x : Ω) : R.once (fun _ => 1) x = R.total := by
  rw [Rings.once_apply]
  simp only [mul_one]
  rfl

theorem abs_once_le (R : Rings Ω I) {g : Ω → ℝ} {M : ℝ} (hg : ∀ x, |g x| ≤ M) (x : Ω) :
    |R.once g x| ≤ R.absTotal * M := by
  rw [Rings.once_apply]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have e : R.absTotal * M = ∑ i, |R.rate i| * M := Finset.sum_mul _ _ _
  rw [e]
  refine sum_le_sum fun i _ => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hg _) (abs_nonneg _)

theorem gen_eq_once (R : Rings Ω I) (f : Ω → ℝ) (x : Ω) :
    R.gen f x = R.once f x - R.total * f x := by
  have h1 : R.gen f x = -R.total * f x + R.once f x := by
    rw [Rings.gen_eq]
    rfl
  rw [h1]
  ring

/-- **The generators of a rule and of its adjoint.** -/
theorem dual_gen (h : Rings.IsAdjoint μ R R' c) (hμ : ∀ x, 0 ≤ μ x) (hR : R.Nonneg) :
    Dual μ R.gen (R'.gen + c • (1 : Op Ω)) where
  sum := by
    refine ⟨(R.total + c) + |R.total|, fun f hf => ?_⟩
    have h1 : Summable fun x => μ x * R.once f x := by
      have h2 := (hasSum_once h hμ hR hf bdd_one).summable
      simpa only [Pi.one_apply, one_mul] using h2
    have hs : Summable fun x => μ x * R.gen f x := by
      refine (h1.sub (hf.mul_left R.total)).congr fun x => ?_
      rw [gen_eq_once]
      ring
    refine ⟨hs, ?_⟩
    -- one ring, with absolute values
    have hf' : Summable fun x => μ x * |f x| := by
      refine hf.abs.congr fun x => ?_
      rw [abs_mul, abs_of_nonneg (hμ x)]
    have h3 := hasSum_once h hμ hR hf' bdd_one
    have h4 : ∀ x, |μ x * R.once f x| ≤ μ x * ((1 : Ω → ℝ) x * R.once (fun y => |f y|) x) := by
      intro x
      rw [abs_mul, abs_of_nonneg (hμ x), Pi.one_apply, one_mul]
      refine mul_le_mul_of_nonneg_left ?_ (hμ x)
      rw [Rings.once_apply, Rings.once_apply]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
      rw [abs_mul, abs_of_nonneg (hR i)]
    have h5 : ∑' y, μ y * ((R'.withIdle (R.total + c - R'.total)).once (1 : Ω → ℝ) y * |f y|) =
        (R.total + c) * ∑' y, |μ y * f y| := by
      rw [← tsum_mul_left]
      refine tsum_congr fun y => ?_
      have e : (R'.withIdle (R.total + c - R'.total)).once (1 : Ω → ℝ) y = R.total + c := by
        refine (once_withIdle_one _ y).trans ?_
        rw [Rings.total_withIdle]
        ring
      rw [e, abs_mul, abs_of_nonneg (hμ y)]
      ring
    calc ∑' x, |μ x * R.gen f x|
        ≤ ∑' x, (μ x * ((1 : Ω → ℝ) x * R.once (fun y => |f y|) x) + |R.total| * |μ x * f x|) := by
          refine hs.abs.tsum_le_tsum (fun x => ?_) (h3.summable.add (hf.abs.mul_left _))
          have e : μ x * R.gen f x = μ x * R.once f x + -(R.total * (μ x * f x)) := by
            rw [gen_eq_once]
            ring
          rw [e]
          refine (abs_add_le _ _).trans (add_le_add (h4 x) ?_)
          rw [abs_neg, abs_mul]
      _ = (R.total + c + |R.total|) * ∑' x, |μ x * f x| := by
          rw [h3.summable.tsum_add (hf.abs.mul_left _), h3.tsum_eq, h5, tsum_mul_left]
          ring
  bdd := by
    refine ⟨R'.absTotal + |R'.total| + |c|, fun g M hM x => ?_⟩
    have e : (R'.gen + c • (1 : Op Ω)) g x = R'.once g x + (-(R'.total * g x) + c * g x) := by
      change R'.gen g x + c * g x = _
      rw [gen_eq_once]
      ring
    rw [e]
    have k1 : |R'.total * g x| ≤ |R'.total| * M := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hM x) (abs_nonneg _)
    have k2 : |c * g x| ≤ |c| * M := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hM x) (abs_nonneg _)
    have k3 := abs_once_le R' hM x
    have k4 := abs_add_le (R'.once g x) (-(R'.total * g x) + c * g x)
    have k5 := abs_add_le (-(R'.total * g x)) (c * g x)
    rw [abs_neg] at k5
    calc _ ≤ R'.absTotal * M + (|R'.total| * M + |c| * M) := by linarith
      _ = (R'.absTotal + |R'.total| + |c|) * M := by ring
  pairing := by
    intro f g hf hg
    have h1 := hasSum_once h hμ hR hf hg
    have h2 := summable_bdd_mul hg hf
    obtain ⟨M, hM⟩ := hg
    have h3 : Summable fun y =>
        μ y * ((R'.withIdle (R.total + c - R'.total)).once g y * f y) :=
      summable_bdd_mul ⟨_, abs_once_le _ hM⟩ hf
    have e1 : ∀ x, μ x * (g x * R.gen f x) =
        μ x * (g x * R.once f x) - R.total * (μ x * (g x * f x)) := by
      intro x
      rw [gen_eq_once]
      ring
    have e2 : ∀ x, μ x * ((R'.gen + c • (1 : Op Ω)) g x * f x) =
        μ x * ((R'.withIdle (R.total + c - R'.total)).once g x * f x) -
          R.total * (μ x * (g x * f x)) := by
      intro x
      have k1 : (R'.gen + c • (1 : Op Ω)) g x = R'.gen g x + c * g x := rfl
      have k2 := gen_eq_once (R'.withIdle (R.total + c - R'.total)) g x
      rw [Rings.gen_withIdle, Rings.total_withIdle] at k2
      rw [k1, k2]
      ring
    rw [tsum_congr e1, tsum_congr e2, h1.summable.tsum_sub (h2.mul_left _),
      h3.tsum_sub (h2.mul_left _), h1.tsum_eq]

end FiniteRangeExclusion.Growth.Sign
