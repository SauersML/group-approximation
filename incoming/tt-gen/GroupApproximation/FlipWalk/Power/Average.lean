import GroupApproximation.FlipWalk.Power.Mean

/-!
# Mean values of real functions

`av f` is the mean value of `f` over random trees, as a number in `[0, ∞]`, for a real function `f`;
negative values of `f` count as 0. `avTo L f` is the part that comes from the trees with at most `L`
nodes. The theorem `avTo_succ_le_of_step` is the basic induction for real functions.
-/

set_option autoImplicit false

namespace GroupApproximation.FlipWalk.Power

open scoped BinaryTree ENNReal

/-- The mean value of a real function. -/
noncomputable def av (f : BinaryTree Unit → ℝ) : ℝ≥0∞ := mean fun t => ENNReal.ofReal (f t)

/-- The part of the mean value that comes from the trees with at most `L` nodes. -/
noncomputable def avTo (L : ℕ) (f : BinaryTree Unit → ℝ) : ℝ≥0∞ :=
  meanTo L fun t => ENNReal.ofReal (f t)

theorem av_mono {f g : BinaryTree Unit → ℝ} (h : ∀ t, f t ≤ g t) : av f ≤ av g :=
  mean_mono fun t => ENNReal.ofReal_le_ofReal (h t)

theorem av_congr {f g : BinaryTree Unit → ℝ} (h : ∀ t, f t = g t) : av f = av g :=
  congrArg av (funext h)

theorem avTo_mono (L : ℕ) {f g : BinaryTree Unit → ℝ} (h : ∀ t, f t ≤ g t) :
    avTo L f ≤ avTo L g :=
  meanTo_mono L fun t => ENNReal.ofReal_le_ofReal (h t)

theorem avTo_le_av (L : ℕ) (f : BinaryTree Unit → ℝ) : avTo L f ≤ av f := meanTo_le_mean L _

theorem av_le_of_avTo {f : BinaryTree Unit → ℝ} {c : ℝ≥0∞} (h : ∀ L, avTo L f ≤ c) : av f ≤ c :=
  mean_le_of_meanTo h

theorem av_const (c : ℝ) : av (fun _ => c) = ENNReal.ofReal c := mean_const _

theorem av_const_mul {c : ℝ} (hc : 0 ≤ c) (f : BinaryTree Unit → ℝ) :
    av (fun t => c * f t) = ENNReal.ofReal c * av f := by
  rw [av, av, ← mean_mul_left]
  exact mean_congr fun t => ENNReal.ofReal_mul hc

theorem avTo_const_mul (L : ℕ) {c : ℝ} (hc : 0 ≤ c) (f : BinaryTree Unit → ℝ) :
    avTo L (fun t => c * f t) = ENNReal.ofReal c * avTo L f := by
  rw [avTo, avTo, ← meanTo_mul_left]
  exact congrArg (meanTo L) (funext fun t => ENNReal.ofReal_mul hc)

theorem av_add {f g : BinaryTree Unit → ℝ} (hf : ∀ t, 0 ≤ f t) (hg : ∀ t, 0 ≤ g t) :
    av (fun t => f t + g t) = av f + av g := by
  rw [av, av, av, ← mean_add]
  exact mean_congr fun t => ENNReal.ofReal_add (hf t) (hg t)

theorem avTo_add_le (L : ℕ) (f g : BinaryTree Unit → ℝ) :
    avTo L (fun t => f t + g t) ≤ avTo L f + avTo L g := by
  rw [avTo, avTo, avTo, ← meanTo_add]
  exact meanTo_mono L fun t => ENNReal.ofReal_add_le

theorem avTo_sum (L : ℕ) {ι : Type*} (s : Finset ι) {f : ι → BinaryTree Unit → ℝ}
    (hf : ∀ i ∈ s, ∀ t, 0 ≤ f i t) :
    avTo L (fun t => ∑ i ∈ s, f i t) = ∑ i ∈ s, avTo L (f i) := by
  have h : ∀ t, ENNReal.ofReal (∑ i ∈ s, f i t) = ∑ i ∈ s, ENNReal.ofReal (f i t) := fun t =>
    ENNReal.ofReal_sum_of_nonneg fun i hi => hf i hi t
  rw [avTo, funext h, meanTo_sum]
  rfl

theorem inv_two_eq : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal 2⁻¹ := by
  rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]

theorem avTo_zero_le {f : BinaryTree Unit → ℝ} {y : ℝ} (h : 2⁻¹ * f .nil ≤ y) :
    avTo 0 f ≤ ENNReal.ofReal y := by
  refine (meanTo_zero_le _).trans ?_
  rw [inv_two_eq, ← ENNReal.ofReal_mul (inv_nonneg.2 two_pos.le)]
  exact ENNReal.ofReal_le_ofReal h

/-- **The basic induction,** for real functions. -/
theorem avTo_succ_le_of_step {f u : BinaryTree Unit → ℝ} {v y : ℝ} {L : ℕ}
    (hf0 : ∀ t, 0 ≤ f t) (hu0 : ∀ t, 0 ≤ u t) (hv : 0 ≤ v) (hy0 : 0 ≤ y)
    (hf : ∀ a b, f (a △ b) ≤ f a * u b + u a * f b + f a * f b)
    (hu : avTo L u ≤ ENNReal.ofReal v)
    (hy : 2⁻¹ * f .nil + (v * y + 2⁻¹ * (y * y)) ≤ y)
    (h : avTo L f ≤ ENNReal.ofReal y) : avTo (L + 1) f ≤ ENNReal.ofReal y := by
  have h2 : (0 : ℝ) ≤ 2⁻¹ := inv_nonneg.2 two_pos.le
  refine meanTo_succ_le_of_step (u := fun t => ENNReal.ofReal (u t)) (fun a b => ?_) hu ?_ h
  · change ENNReal.ofReal (f (a △ b)) ≤ ENNReal.ofReal (f a) * ENNReal.ofReal (u b) +
      ENNReal.ofReal (u a) * ENNReal.ofReal (f b) + ENNReal.ofReal (f a) * ENNReal.ofReal (f b)
    rw [← ENNReal.ofReal_mul (hf0 a), ← ENNReal.ofReal_mul (hu0 a), ← ENNReal.ofReal_mul (hf0 a),
      ← ENNReal.ofReal_add (mul_nonneg (hf0 a) (hu0 b)) (mul_nonneg (hu0 a) (hf0 b)),
      ← ENNReal.ofReal_add (add_nonneg (mul_nonneg (hf0 a) (hu0 b)) (mul_nonneg (hu0 a) (hf0 b)))
        (mul_nonneg (hf0 a) (hf0 b))]
    exact ENNReal.ofReal_le_ofReal (hf a b)
  · rw [inv_two_eq, ← ENNReal.ofReal_mul h2, ← ENNReal.ofReal_mul hv, ← ENNReal.ofReal_mul hy0,
      ← ENNReal.ofReal_mul h2, ← ENNReal.ofReal_add (mul_nonneg hv hy0)
        (mul_nonneg h2 (mul_nonneg hy0 hy0)),
      ← ENNReal.ofReal_add (mul_nonneg h2 (hf0 _))
        (add_nonneg (mul_nonneg hv hy0) (mul_nonneg h2 (mul_nonneg hy0 hy0)))]
    exact ENNReal.ofReal_le_ofReal hy

/-- The same for a function that grows at a new root by at most `f a * u b + u a * f b`. -/
theorem avTo_succ_le_linear {f u : BinaryTree Unit → ℝ} {v y : ℝ} {L : ℕ}
    (hf0 : ∀ t, 0 ≤ f t) (hu0 : ∀ t, 0 ≤ u t) (hv : 0 ≤ v) (hy0 : 0 ≤ y)
    (hf : ∀ a b, f (a △ b) ≤ f a * u b + u a * f b)
    (hu : avTo L u ≤ ENNReal.ofReal v) (hy : 2⁻¹ * f .nil + v * y ≤ y)
    (h : avTo L f ≤ ENNReal.ofReal y) : avTo (L + 1) f ≤ ENNReal.ofReal y := by
  have h0 : (0 : ℝ) ≤ 2⁻¹ := inv_nonneg.2 two_pos.le
  have h1 : (meanTo L fun a => meanTo L fun b => ENNReal.ofReal (f (a △ b))) ≤
      avTo L f * avTo L u + avTo L u * avTo L f := by
    rw [avTo, avTo, ← meanTo_prod, ← meanTo_prod, ← meanTo_add]
    refine meanTo_mono L fun a => ?_
    rw [← meanTo_add]
    refine meanTo_mono L fun b => ?_
    rw [← ENNReal.ofReal_mul (hf0 a), ← ENNReal.ofReal_mul (hu0 a),
      ← ENNReal.ofReal_add (mul_nonneg (hf0 a) (hu0 b)) (mul_nonneg (hu0 a) (hf0 b))]
    exact ENNReal.ofReal_le_ofReal (hf a b)
  have h2 : avTo L f * avTo L u + avTo L u * avTo L f ≤
      ENNReal.ofReal y * ENNReal.ofReal v + ENNReal.ofReal v * ENNReal.ofReal y :=
    add_le_add (mul_le_mul' h hu) (mul_le_mul' hu h)
  calc avTo (L + 1) f ≤ 2⁻¹ * ENNReal.ofReal (f .nil) +
        2⁻¹ * (ENNReal.ofReal y * ENNReal.ofReal v + ENNReal.ofReal v * ENNReal.ofReal y) :=
        (meanTo_succ_le L _).trans (add_le_add le_rfl (mul_le_mul' le_rfl (h1.trans h2)))
    _ = 2⁻¹ * ENNReal.ofReal (f .nil) + (2⁻¹ + 2⁻¹) * (ENNReal.ofReal v * ENNReal.ofReal y) := by
        ring
    _ = ENNReal.ofReal (2⁻¹ * f .nil + v * y) := by
        rw [ENNReal.inv_two_add_inv_two, one_mul, inv_two_eq, ← ENNReal.ofReal_mul h0,
          ← ENNReal.ofReal_mul hv,
          ← ENNReal.ofReal_add (mul_nonneg h0 (hf0 _)) (mul_nonneg hv hy0)]
    _ ≤ ENNReal.ofReal y := ENNReal.ofReal_le_ofReal hy

/-- A bound for `f` from a bound for `g`, if `f ≤ c * g`. -/
theorem av_le_mul {f g : BinaryTree Unit → ℝ} {c b : ℝ} (hc : 0 ≤ c) (h : ∀ t, f t ≤ c * g t)
    (hg : av g ≤ ENNReal.ofReal b) : av f ≤ ENNReal.ofReal (c * b) := by
  refine (av_mono h).trans ?_
  rw [av_const_mul hc, ENNReal.ofReal_mul hc]
  exact mul_le_mul' le_rfl hg

theorem le_ofReal_sub {A : ℝ≥0∞} {B q : ℝ} (hq : 0 ≤ q) (hB : 0 ≤ B)
    (h : A + ENNReal.ofReal q ≤ ENNReal.ofReal B) : A ≤ ENNReal.ofReal (B - q) := by
  have hA : A ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_self_add.trans h)
  rw [← ENNReal.ofReal_toReal hA, ← ENNReal.ofReal_add ENNReal.toReal_nonneg hq,
    ENNReal.ofReal_le_ofReal_iff hB] at h
  rw [← ENNReal.ofReal_toReal hA]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end GroupApproximation.FlipWalk.Power
