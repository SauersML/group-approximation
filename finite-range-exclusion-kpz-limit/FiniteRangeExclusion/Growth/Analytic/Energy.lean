/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Analytic.Statement
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# The energy of a kernel whose rows and columns sum to zero

Let `q` be a real kernel on a set of states, with `∑ |q x y| ≤ c` for all rows and columns.  By the
Schur test it is an operator on `ℓ²` of norm at most `c`.  If all rows and columns have the sum `0`,
then the real part of `⟨G, q G⟩` is minus half the sum of `q x y * |G y - G x| ^ 2`
(`Balanced.exists_operator`): expand the square, and the two sums with only one value of `G` vanish.
Symmetry is not needed.
-/

@[expose] public section

set_option autoImplicit false

namespace FiniteRangeExclusion.Growth.Analytic

variable {Ω : Type*}

/-- The squares of an element of `ℓ²` are summable. -/
theorem summable_norm_sq (G : lp (fun _ : Ω ↦ ℂ) 2) : Summable fun x ↦ ‖G x‖ ^ 2 := by
  have h := (lp.memℓp G).summable (by norm_num)
  simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat] using h

/-- The square of the norm in `ℓ²`. -/
theorem norm_sq_eq_tsum (G : lp (fun _ : Ω ↦ ℂ) 2) : ‖G‖ ^ 2 = ∑' x, ‖G x‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) G
  simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat] using h

/-- The square of a difference, with the inner product of the two numbers. -/
theorem norm_sub_sq_eq (a b : ℂ) :
    ‖b - a‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 - 2 * (inner ℂ a b).re := by
  have h : ‖a - b‖ ^ 2 = ‖a‖ ^ 2 - 2 * (inner ℂ a b).re + ‖b‖ ^ 2 := norm_sub_sq (𝕜 := ℂ) a b
  rw [norm_sub_rev b a, h]
  ring

/-- The norm of a real multiple. -/
theorem norm_ofReal_mul (a : ℝ) (z : ℂ) : ‖(a : ℂ) * z‖ = |a| * ‖z‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]

namespace Balanced

variable {q : Ω → Ω → ℝ} {c : ℝ}

/-- Rows and columns may be exchanged. -/
theorem transpose (h : Balanced q c) : Balanced (fun x y ↦ q y x) c :=
  ⟨h.pos, h.col, h.row, h.col_le, h.row_le⟩

/-- The sum of `|q x y| * w x`. -/
theorem abs_mul_fst (h : Balanced q c) {w : Ω → ℝ} (hw0 : ∀ x, 0 ≤ w x) (hw : Summable w) :
    Summable (fun p : Ω × Ω ↦ |q p.1 p.2| * w p.1) ∧
      ∑' p : Ω × Ω, |q p.1 p.2| * w p.1 ≤ c * ∑' x, w x := by
  have h0 : ∀ p : Ω × Ω, 0 ≤ |q p.1 p.2| * w p.1 := fun p ↦ mul_nonneg (abs_nonneg _) (hw0 _)
  have h1 : ∀ x, ∑' y, |q x y| * w x ≤ c * w x := fun x ↦ by
    rw [tsum_mul_right]
    exact mul_le_mul_of_nonneg_right (h.row_le x) (hw0 x)
  have h2 : Summable fun x ↦ ∑' y, |q x y| * w x :=
    Summable.of_nonneg_of_le (fun x ↦ tsum_nonneg fun y ↦ h0 (x, y)) h1 (hw.mul_left c)
  have h3 : Summable fun p : Ω × Ω ↦ |q p.1 p.2| * w p.1 :=
    (summable_prod_of_nonneg (f := fun p : Ω × Ω ↦ |q p.1 p.2| * w p.1) h0).2
      ⟨fun x ↦ (h.row x).summable.abs.mul_right (w x), h2⟩
  exact ⟨h3, h3.tsum_prod.trans_le
    ((Summable.tsum_le_tsum h1 h2 (hw.mul_left c)).trans_eq tsum_mul_left)⟩

/-- The sum of `|q x y| * w y`. -/
theorem abs_mul_snd (h : Balanced q c) {w : Ω → ℝ} (hw0 : ∀ x, 0 ≤ w x) (hw : Summable w) :
    Summable (fun p : Ω × Ω ↦ |q p.1 p.2| * w p.2) ∧
      ∑' p : Ω × Ω, |q p.1 p.2| * w p.2 ≤ c * ∑' x, w x := by
  obtain ⟨h1, h2⟩ := h.transpose.abs_mul_fst hw0 hw
  exact ⟨(Equiv.prodComm Ω Ω).summable_iff.1 h1,
    ((Equiv.prodComm Ω Ω).tsum_eq fun p : Ω × Ω ↦ |q p.1 p.2| * w p.2).symm.trans_le h2⟩

/-- The sum of `q x y * w x` vanishes. -/
theorem hasSum_mul_fst (h : Balanced q c) {w : Ω → ℝ} (hw0 : ∀ x, 0 ≤ w x) (hw : Summable w) :
    HasSum (fun p : Ω × Ω ↦ q p.1 p.2 * w p.1) 0 := by
  have hs : Summable fun p : Ω × Ω ↦ q p.1 p.2 * w p.1 := by
    refine Summable.of_norm_bounded (h.abs_mul_fst hw0 hw).1 fun p ↦ le_of_eq ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw0 p.1)]
  have h1 : ∀ x, ∑' y, q x y * w x = 0 := fun x ↦ by
    rw [tsum_mul_right, (h.row x).tsum_eq, zero_mul]
  exact hs.hasSum_iff.2 (hs.tsum_prod.trans ((tsum_congr h1).trans tsum_zero))

/-- The sum of `q x y * w y` vanishes. -/
theorem hasSum_mul_snd (h : Balanced q c) {w : Ω → ℝ} (hw0 : ∀ x, 0 ≤ w x) (hw : Summable w) :
    HasSum (fun p : Ω × Ω ↦ q p.1 p.2 * w p.2) 0 :=
  (Equiv.prodComm Ω Ω).hasSum_iff.1 (h.transpose.hasSum_mul_fst hw0 hw)

/-- The energy of a square summable function. -/
theorem energy (h : Balanced q c) {G : Ω → ℂ} (hG : Summable fun x ↦ ‖G x‖ ^ 2) :
    Summable (fun p : Ω × Ω ↦ q p.1 p.2 * ‖G p.2 - G p.1‖ ^ 2) ∧
      Summable (fun p : Ω × Ω ↦ (q p.1 p.2 : ℂ) * inner ℂ (G p.1) (G p.2)) ∧
      (∑' p : Ω × Ω, (q p.1 p.2 : ℂ) * inner ℂ (G p.1) (G p.2)).re =
        -(1 / 2 * ∑' p : Ω × Ω, q p.1 p.2 * ‖G p.2 - G p.1‖ ^ 2) := by
  have h0 : ∀ x, 0 ≤ ‖G x‖ ^ 2 := fun x ↦ sq_nonneg _
  have hI : Summable fun p : Ω × Ω ↦ (q p.1 p.2 : ℂ) * inner ℂ (G p.1) (G p.2) := by
    refine Summable.of_norm_bounded ((h.abs_mul_fst h0 hG).1.add (h.abs_mul_snd h0 hG).1)
      fun p ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← mul_add]
    refine mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans ?_) (abs_nonneg _)
    nlinarith [sq_nonneg (‖G p.1‖ - ‖G p.2‖), sq_nonneg ‖G p.1‖, sq_nonneg ‖G p.2‖]
  have hd := ((h.hasSum_mul_fst h0 hG).add (h.hasSum_mul_snd h0 hG)).sub
    ((Complex.hasSum_re hI.hasSum).mul_left 2)
  have e : (fun p : Ω × Ω ↦ q p.1 p.2 * ‖G p.2 - G p.1‖ ^ 2) = fun p : Ω × Ω ↦
      q p.1 p.2 * ‖G p.1‖ ^ 2 + q p.1 p.2 * ‖G p.2‖ ^ 2 -
        2 * ((q p.1 p.2 : ℂ) * inner ℂ (G p.1) (G p.2)).re := by
    funext p
    rw [norm_sub_sq_eq, Complex.re_ofReal_mul]
    ring
  have hE : HasSum (fun p : Ω × Ω ↦ q p.1 p.2 * ‖G p.2 - G p.1‖ ^ 2)
      (0 + 0 - 2 * (∑' p : Ω × Ω, (q p.1 p.2 : ℂ) * inner ℂ (G p.1) (G p.2)).re) := by
    rw [e]
    exact hd
  refine ⟨hE.summable, hI, ?_⟩
  rw [hE.tsum_eq]
  ring

/-- For each row, the sum of `|q x y| * |G y|` is finite. -/
theorem summable_abs_row (h : Balanced q c) {G : Ω → ℂ} (hG : Summable fun x ↦ ‖G x‖ ^ 2) (x : Ω) :
    Summable fun y ↦ |q x y| * ‖G y‖ := by
  have h1 : Summable fun y ↦ |q x y| * ‖G y‖ ^ 2 :=
    (h.abs_mul_snd (fun y ↦ sq_nonneg ‖G y‖) hG).1.prod_factor x
  refine Summable.of_nonneg_of_le (fun y ↦ mul_nonneg (abs_nonneg _) (norm_nonneg _)) (fun y ↦ ?_)
    (h1.add (h.row x).summable.abs)
  have h2 : ‖G y‖ ≤ ‖G y‖ ^ 2 + 1 := by nlinarith [sq_nonneg (‖G y‖ - 1), sq_nonneg ‖G y‖]
  calc |q x y| * ‖G y‖ ≤ |q x y| * (‖G y‖ ^ 2 + 1) := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    _ = |q x y| * ‖G y‖ ^ 2 + |q x y| := by ring

/-- For each row, the sum that defines the operator converges. -/
theorem summable_row (h : Balanced q c) {G : Ω → ℂ} (hG : Summable fun x ↦ ‖G x‖ ^ 2) (x : Ω) :
    Summable fun y ↦ (q x y : ℂ) * G y := by
  refine Summable.of_norm ?_
  simp only [norm_ofReal_mul]
  exact h.summable_abs_row hG x

/-- The Cauchy-Schwarz inequality for one row. -/
theorem norm_row_sq_le (h : Balanced q c) {G : Ω → ℂ} (hG : Summable fun x ↦ ‖G x‖ ^ 2) (x : Ω) :
    ‖∑' y, (q x y : ℂ) * G y‖ ^ 2 ≤ c * ∑' y, |q x y| * ‖G y‖ ^ 2 := by
  have h1 := h.summable_abs_row hG x
  have h2 : Summable fun y ↦ |q x y| * ‖G y‖ ^ 2 :=
    (h.abs_mul_snd (fun y ↦ sq_nonneg ‖G y‖) hG).1.prod_factor x
  have h3 : Summable fun y ↦ |q x y| := (h.row x).summable.abs
  obtain ⟨s, hs⟩ : ∃ s, HasSum (fun y ↦ |q x y| * ‖G y‖) s := ⟨_, h1.hasSum⟩
  have hle : ‖∑' y, (q x y : ℂ) * G y‖ ≤ s := by
    have h4 : Summable fun y ↦ ‖(q x y : ℂ) * G y‖ := by
      simp only [norm_ofReal_mul]
      exact h1
    have h5 := norm_tsum_le_tsum_norm h4
    simp only [norm_ofReal_mul] at h5
    rwa [hs.tsum_eq] at h5
  have hsum := ((h2.hasSum.mul_left (c ^ 2)).sub (hs.mul_left (2 * c * s))).add
    (h3.hasSum.mul_left (s ^ 2))
  have hpos : 0 ≤ c ^ 2 * (∑' y, |q x y| * ‖G y‖ ^ 2) - 2 * c * s * s + s ^ 2 * ∑' y, |q x y| := by
    refine hsum.nonneg fun y ↦ ?_
    have e : c ^ 2 * (|q x y| * ‖G y‖ ^ 2) - 2 * c * s * (|q x y| * ‖G y‖) + s ^ 2 * |q x y| =
        |q x y| * (c * ‖G y‖ - s) ^ 2 := by ring
    exact (mul_nonneg (abs_nonneg (q x y)) (sq_nonneg (c * ‖G y‖ - s))).trans_eq e.symm
  have h6 : ‖∑' y, (q x y : ℂ) * G y‖ ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
  have h7 : s ^ 2 * ∑' y, |q x y| ≤ s ^ 2 * c :=
    mul_le_mul_of_nonneg_left (h.row_le x) (sq_nonneg _)
  have h8 : c * s ^ 2 ≤ c * (c * ∑' y, |q x y| * ‖G y‖ ^ 2) := by nlinarith [hpos, h7]
  exact h6.trans (le_of_mul_le_mul_left h8 h.pos)

/-- The operator maps `ℓ²` to `ℓ²`. -/
theorem memℓp_apply (h : Balanced q c) (G : lp (fun _ : Ω ↦ ℂ) 2) :
    Memℓp (fun x ↦ ∑' y, (q x y : ℂ) * G y) 2 := by
  have h2 := (h.abs_mul_snd (fun y ↦ sq_nonneg ‖G y‖) (summable_norm_sq G)).1
  have h1 : Summable fun x ↦ ‖∑' y, (q x y : ℂ) * G y‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun x ↦ sq_nonneg _) (fun x ↦ h.norm_row_sq_le (summable_norm_sq G) x)
      (h2.prod.mul_left c)
  refine memℓp_gen ?_
  simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat] using h1

/-- The kernel as a linear map of `ℓ²`. -/
noncomputable def toLinear (h : Balanced q c) :
    lp (fun _ : Ω ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : Ω ↦ ℂ) 2 where
  toFun G := ⟨fun x ↦ ∑' y, (q x y : ℂ) * G y, h.memℓp_apply G⟩
  map_add' F G := by
    refine lp.ext (funext fun x ↦ ?_)
    change ∑' y, (q x y : ℂ) * (F y + G y) =
      ∑' y, (q x y : ℂ) * F y + ∑' y, (q x y : ℂ) * G y
    rw [← (h.summable_row (summable_norm_sq F) x).tsum_add (h.summable_row (summable_norm_sq G) x)]
    exact tsum_congr fun y ↦ mul_add _ _ _
  map_smul' a G := by
    refine lp.ext (funext fun x ↦ ?_)
    change ∑' y, (q x y : ℂ) * (a * G y) = a * ∑' y, (q x y : ℂ) * G y
    rw [← tsum_mul_left]
    exact tsum_congr fun y ↦ mul_left_comm _ _ _

/-- The Schur test. -/
theorem norm_toLinear_le (h : Balanced q c) (G : lp (fun _ : Ω ↦ ℂ) 2) :
    ‖h.toLinear G‖ ≤ c * ‖G‖ := by
  have hG := summable_norm_sq G
  obtain ⟨h2, h3⟩ := h.abs_mul_snd (fun y ↦ sq_nonneg ‖G y‖) hG
  have h1 : ‖h.toLinear G‖ ^ 2 ≤ (c * ‖G‖) ^ 2 := by
    calc ‖h.toLinear G‖ ^ 2 = ∑' x, ‖h.toLinear G x‖ ^ 2 := norm_sq_eq_tsum _
      _ ≤ ∑' x, c * ∑' y, |q x y| * ‖G y‖ ^ 2 :=
        Summable.tsum_le_tsum (fun x ↦ h.norm_row_sq_le hG x) (summable_norm_sq (h.toLinear G))
          (h2.prod.mul_left c)
      _ = c * ∑' x, ∑' y, |q x y| * ‖G y‖ ^ 2 := tsum_mul_left
      _ = c * ∑' p : Ω × Ω, |q p.1 p.2| * ‖G p.2‖ ^ 2 := congrArg (c * ·) h2.tsum_prod.symm
      _ ≤ c * (c * ∑' x, ‖G x‖ ^ 2) := mul_le_mul_of_nonneg_left h3 h.pos.le
      _ = (c * ‖G‖) ^ 2 := by rw [mul_pow, norm_sq_eq_tsum G]; ring
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg h.pos.le (norm_nonneg _))).1 h1

/-- **A balanced kernel is a bounded operator on `ℓ²`**, and its quadratic form has the real part
minus the energy. -/
theorem exists_operator (h : Balanced q c) :
    ∃ Q : lp (fun _ : Ω ↦ ℂ) 2 →L[ℂ] lp (fun _ : Ω ↦ ℂ) 2, ‖Q‖ ≤ c ∧
      (∀ G x, Q G x = ∑' y, (q x y : ℂ) * G y) ∧
      ∀ G, Summable (fun p : Ω × Ω ↦ q p.1 p.2 * ‖G p.2 - G p.1‖ ^ 2) ∧
        (inner ℂ G (Q G)).re = -(1 / 2 * ∑' p : Ω × Ω, q p.1 p.2 * ‖G p.2 - G p.1‖ ^ 2) := by
  refine ⟨h.toLinear.mkContinuous c h.norm_toLinear_le,
    LinearMap.mkContinuous_norm_le _ h.pos.le _, fun G x ↦ rfl, fun G ↦ ?_⟩
  obtain ⟨h1, h2, h3⟩ := h.energy (summable_norm_sq G)
  refine ⟨h1, ?_⟩
  have h4 : inner ℂ G (h.toLinear G) =
      ∑' p : Ω × Ω, (q p.1 p.2 : ℂ) * inner ℂ (G p.1) (G p.2) := by
    refine (lp.inner_eq_tsum G (h.toLinear G)).trans
      ((tsum_congr fun x ↦ ?_).trans h2.tsum_prod.symm)
    have h5 := (innerSL ℂ (G x)).map_tsum (h.summable_row (summable_norm_sq G) x)
    refine h5.trans (tsum_congr fun y ↦ ?_)
    exact inner_smul_right (𝕜 := ℂ) (G x) (G y) (q x y : ℂ)
  change (inner ℂ G (h.toLinear G)).re = _
  rw [h4]
  exact h3

end Balanced

end FiniteRangeExclusion.Growth.Analytic
