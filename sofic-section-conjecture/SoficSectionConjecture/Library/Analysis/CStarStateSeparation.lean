/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# States separate the points of a unital C⋆-algebra
-/

@[expose] public section

namespace GroupApproximation
namespace CStarState

open scoped ComplexOrder Pointwise

universe u

variable {A : Type u} [CStarAlgebra A] [Nontrivial A]

/-! ## The C⋆-identity bound for a selfadjoint element shifted by `it` -/

/-- For selfadjoint `x` and real `t`, the C⋆-identity gives
`‖x + it‖² ≤ ‖x‖² + t²`: the cross terms of `(x - it)(x + it)` cancel because
`it` is central. -/
theorem norm_sq_add_smul_I_le {x : A} (hx : IsSelfAdjoint x) (t : ℝ) :
    ‖x + ((t : ℂ) * Complex.I) • (1 : A)‖ ^ 2 ≤ ‖x‖ ^ 2 + t ^ 2 := by
  set c : ℂ := (t : ℂ) * Complex.I with hc
  have hstarc : star c = -c := by
    simp [hc, Complex.conj_ofReal, mul_comm]
  have hstar : star (x + c • (1 : A)) = x - c • (1 : A) := by
    rw [star_add, hx.star_eq, star_smul, star_one, hstarc, neg_smul,
      ← sub_eq_add_neg]
  have h1 : (c • (1 : A)) * x = c • x := by rw [smul_mul_assoc, one_mul]
  have h2 : x * (c • (1 : A)) = c • x := by rw [mul_smul_comm, mul_one]
  have h3 : (c • (1 : A)) * (c • (1 : A)) = (c * c) • (1 : A) := by
    rw [smul_mul_assoc, one_mul, smul_smul]
  have hcc : c * c = -((t : ℂ) ^ 2) := by
    rw [hc]
    ring_nf
    simp [Complex.I_sq]
  have hmul : star (x + c • (1 : A)) * (x + c • (1 : A))
      = x * x + ((t : ℂ) ^ 2) • (1 : A) := by
    have hmul' : star (x + c • (1 : A)) * (x + c • (1 : A))
        = x * x - (c * c) • (1 : A) := by
      rw [hstar, sub_mul, mul_add, mul_add, h1, h2, h3]
      abel
    rw [hmul', hcc, neg_smul, sub_neg_eq_add]
  have hnorm : ‖x + c • (1 : A)‖ ^ 2
      = ‖star (x + c • (1 : A)) * (x + c • (1 : A))‖ := by
    rw [CStarRing.norm_star_mul_self, sq]
  have hsmul : ‖((t : ℂ) ^ 2) • (1 : A)‖ = t ^ 2 := by
    rw [norm_smul, norm_one, mul_one]
    have hcast : ((t : ℂ) ^ 2) = (((t ^ 2 : ℝ)) : ℂ) := by push_cast; ring
    rw [hcast, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg t)]
  calc ‖x + c • (1 : A)‖ ^ 2
      = ‖star (x + c • (1 : A)) * (x + c • (1 : A))‖ := hnorm
    _ = ‖x * x + ((t : ℂ) ^ 2) • (1 : A)‖ := by rw [hmul]
    _ ≤ ‖x * x‖ + ‖((t : ℂ) ^ 2) • (1 : A)‖ := norm_add_le _ _
    _ ≤ ‖x‖ * ‖x‖ + t ^ 2 := by
        gcongr
        · exact norm_mul_le x x
        · rw [hsmul]
    _ = ‖x‖ ^ 2 + t ^ 2 := by ring

/-! ## Unital contractions are real on selfadjoint elements -/

/-- **A unital contraction takes real values on selfadjoint elements.**  The
half of positivity that needs nothing about the spectrum: if `(f x).im ≠ 0`,
then `|(f x).im + t| ≤ ‖x + it‖ ≤ √(‖x‖² + t²)` fails for a suitable real
`t`. -/
theorem im_apply_eq_zero_of_isSelfAdjoint (f : A →L[ℂ] ℂ) (hf1 : f 1 = 1)
    (hf : ‖f‖ ≤ 1) {x : A} (hx : IsSelfAdjoint x) : (f x).im = 0 := by
  have key : ∀ t : ℝ, ((f x).im + t) ^ 2 ≤ ‖x‖ ^ 2 + t ^ 2 := by
    intro t
    have hz := norm_sq_add_smul_I_le hx t
    set z : A := x + ((t : ℂ) * Complex.I) • (1 : A) with hzdef
    have hfz : f z = f x + (t : ℂ) * Complex.I := by
      rw [hzdef, map_add, map_smul, hf1, smul_eq_mul, mul_one]
    have him : (f z).im = (f x).im + t := by
      rw [hfz]
      simp
    have h1 : |(f z).im| ≤ ‖f z‖ := Complex.abs_im_le_norm _
    have h2 : ‖f z‖ ≤ ‖z‖ := by
      calc ‖f z‖ ≤ ‖f‖ * ‖z‖ := f.le_opNorm z
        _ ≤ 1 * ‖z‖ := by gcongr
        _ = ‖z‖ := one_mul _
    have h3 : ((f x).im + t) ^ 2 ≤ ‖z‖ ^ 2 := by
      rw [← him]
      calc (f z).im ^ 2 = |(f z).im| ^ 2 := (sq_abs _).symm
        _ ≤ ‖f z‖ ^ 2 := by gcongr
        _ ≤ ‖z‖ ^ 2 := by gcongr
    exact h3.trans hz
  by_contra him
  have hkey : ∀ t : ℝ, (f x).im ^ 2 + 2 * (f x).im * t ≤ ‖x‖ ^ 2 := by
    intro t
    have := key t
    nlinarith [this]
  have := hkey (‖x‖ ^ 2 / (2 * (f x).im))
  have h2im : 2 * (f x).im ≠ 0 := by
    intro h
    exact him (by linarith [mul_eq_zero.mp h |>.resolve_left two_ne_zero])
  rw [mul_div_cancel₀ _ h2im] at this
  have him2 : 0 < (f x).im ^ 2 := by positivity
  linarith

/-! ## Spectral values are attained by unital contractions -/

/-! ## The norm of `star a * a` is in its spectrum -/

/-! ## The norm-attaining state -/

/-! ## Kadison positivity, order-free -/

/-- A unital contraction is nonnegative on selfadjoint elements with
nonnegative real spectrum: `‖y - ‖y‖·1‖ ≤ ‖y‖` because the shifted spectrum
lies in `[-‖y‖, 0]`, so `|f y - ‖y‖| ≤ ‖y‖` and the real part of `f y` is
nonnegative. -/
theorem re_apply_nonneg_of_spectrum_nonneg (f : A →L[ℂ] ℂ) (hf1 : f 1 = 1)
    (hf : ‖f‖ ≤ 1) {y : A} (hy : IsSelfAdjoint y)
    (hspec : ∀ s ∈ spectrum ℝ y, 0 ≤ s) : 0 ≤ (f y).re := by
  set r : ℝ := ‖y‖ with hr
  set w : A := y - ((r : ℂ)) • (1 : A) with hw
  have hwsa : IsSelfAdjoint w := by
    rw [hw]
    refine hy.sub ?_
    have : IsSelfAdjoint ((r : ℂ) • (1 : A)) := by
      rw [IsSelfAdjoint, star_smul, star_one, Complex.star_def,
        Complex.conj_ofReal]
    exact this
  -- Every spectral value of `w` has modulus at most `r`.
  have hwspec : ∀ z ∈ spectrum ℂ w, ‖z‖ ≤ r := by
    intro z hz
    have hshift : spectrum ℂ w = spectrum ℂ y - ({(r : ℂ)} : Set ℂ) := by
      rw [hw, ← Algebra.algebraMap_eq_smul_one (R := ℂ) (A := A) (r : ℂ)]
      exact (spectrum.sub_singleton_eq y (r : ℂ)).symm
    rw [hshift] at hz
    obtain ⟨u, hu, v, hv, huv⟩ := hz
    rw [Set.mem_singleton_iff] at hv
    subst hv
    have hure : u = u.re := hy.mem_spectrum_eq_re hu
    have hurange : 0 ≤ u.re ∧ u.re ≤ r := by
      constructor
      · refine hspec u.re ?_
        apply spectrum.of_algebraMap_mem ℂ
        show ((u.re : ℝ) : ℂ) ∈ spectrum ℂ y
        rw [← hure]; exact hu
      · have := spectrum.norm_le_norm_of_mem hu
        rw [hure, Complex.norm_real] at this
        exact (abs_le.mp (this.trans_eq rfl)).2
    rw [← huv, hure]
    show ‖((u.re : ℂ)) - ((r : ℂ))‖ ≤ r
    have : ((u.re : ℂ)) - ((r : ℂ)) = (((u.re - r : ℝ)) : ℂ) := by
      push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> [linarith [hurange.2]; linarith [hurange.1, norm_nonneg y]]
  -- Hence `‖w‖ ≤ r`, by attainment of the spectral radius.
  have hwnorm : ‖w‖ ≤ r := by
    obtain ⟨z, hz, hznorm⟩ :=
      spectrum.exists_nnnorm_eq_spectralRadius_of_nonempty
        (spectrum.nonempty w)
    have := hwsa.spectralRadius_eq_nnnorm
    rw [this] at hznorm
    have hzw : ‖z‖ = ‖w‖ := by
      have h : ‖z‖₊ = ‖w‖₊ := ENNReal.coe_injective hznorm
      exact congrArg NNReal.toReal h
    rw [← hzw]
    exact hwspec z hz
  -- Push through `f` and take real parts.
  have hfw : f w = f y - (r : ℂ) := by
    rw [hw, map_sub, map_smul, hf1, smul_eq_mul, mul_one]
  have hbound : ‖f w‖ ≤ r := by
    calc ‖f w‖ ≤ ‖f‖ * ‖w‖ := f.le_opNorm w
      _ ≤ 1 * r := by
          have h0r : (0:ℝ) ≤ r := norm_nonneg y
          exact mul_le_mul hf hwnorm (norm_nonneg w) zero_le_one
      _ = r := one_mul r
  have hre : |(f w).re| ≤ r := (Complex.abs_re_le_norm _).trans hbound
  have hwre : (f w).re = (f y).re - r := by
    rw [hfw]
    simp
  rw [hwre, abs_le] at hre
  linarith [hre.1]

/-- **A unital contraction is a state**: it is nonnegative on every element
of the form `star x * x`, with real value.  No order on `A` is used. -/
theorem state_apply_star_mul_self_nonneg (f : A →L[ℂ] ℂ) (hf1 : f 1 = 1)
    (hf : ‖f‖ ≤ 1) (x : A) :
    0 ≤ (f (star x * x)).re ∧ (f (star x * x)).im = 0 := by
  refine ⟨?_, ?_⟩
  · exact re_apply_nonneg_of_spectrum_nonneg f hf1 hf
      (IsSelfAdjoint.star_mul_self x)
      (spectrum_star_mul_self_nonneg)
  · exact im_apply_eq_zero_of_isSelfAdjoint f hf1 hf
      (IsSelfAdjoint.star_mul_self x)

end CStarState
end GroupApproximation
