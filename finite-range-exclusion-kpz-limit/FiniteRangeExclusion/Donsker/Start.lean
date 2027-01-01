/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Donsker.Law
public import FiniteRangeExclusion.Donsker.Measurable
public import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# From fixed starts to random starts

`randomStart_of_everyStart : ExclusionEveryStartStatement → ExclusionRandomStartStatement`.
The proof is the extended continuous mapping theorem; the configurations that approximate a given
start are built by a walk that follows a Lipschitz regularisation of it.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal BoundedContinuousFunction

namespace FiniteRangeExclusion.Donsker

open FiniteRangeExclusion

/-! ## Configurations that approximate a start -/

/-- The walk that starts at `a` and takes a step up if it is not above the next target. -/
noncomputable def follow (τ : ℕ → ℝ) (a : ℤ) : ℕ → ℤ
  | 0 => a
  | k + 1 => follow τ a k + if (follow τ a k : ℝ) ≤ τ (k + 1) then 1 else -1

theorem abs_follow_sub_le {τ : ℕ → ℝ} {a : ℤ} (h0 : |(a : ℝ) - τ 0| ≤ 2)
    (hτ : ∀ k, |τ (k + 1) - τ k| ≤ 1 / 2) (k : ℕ) : |(follow τ a k : ℝ) - τ k| ≤ 2 := by
  induction k with
  | zero => exact h0
  | succ k ih =>
    have h1 := abs_le.1 ih
    have h2 := abs_le.1 (hτ k)
    rw [abs_le]
    by_cases h : (follow τ a k : ℝ) ≤ τ (k + 1)
    · have e : follow τ a (k + 1) = follow τ a k + 1 := by rw [follow, if_pos h]
      rw [e]
      push_cast
      constructor <;> linarith [h2.1, h2.2]
    · have e : follow τ a (k + 1) = follow τ a k + -1 := by rw [follow, if_neg h]
      rw [e]
      push_cast
      constructor <;> linarith [h2.1, h2.2, not_le.1 h]

/-- The two-sided walk that follows `τ`. -/
noncomputable def follow₂ (τ : ℤ → ℝ) (a : ℤ) (m : ℤ) : ℤ :=
  if 0 ≤ m then follow (fun k => τ k) a m.toNat else follow (fun k => τ (-k)) a (-m).toNat

theorem follow₂_natCast (τ : ℤ → ℝ) (a : ℤ) (k : ℕ) :
    follow₂ τ a k = follow (fun k => τ k) a k := by
  rw [follow₂, if_pos (Int.natCast_nonneg k), Int.toNat_natCast]

theorem follow₂_neg (τ : ℤ → ℝ) (a : ℤ) (k : ℕ) :
    follow₂ τ a (-k) = follow (fun k => τ (-k)) a k := by
  rcases k with _ | k
  · simp [follow₂, follow]
  · rw [follow₂, if_neg (by omega), neg_neg, Int.toNat_natCast]

theorem abs_follow_step (τ : ℕ → ℝ) (a : ℤ) (k : ℕ) :
    follow τ a (k + 1) - follow τ a k = 1 ∨ follow τ a (k + 1) - follow τ a k = -1 := by
  rw [follow, add_sub_cancel_left]
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem follow₂_step (τ : ℤ → ℝ) (a m : ℤ) :
    follow₂ τ a (m + 1) - follow₂ τ a m = 1 ∨ follow₂ τ a (m + 1) - follow₂ τ a m = -1 := by
  rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
  · rw [← Nat.cast_add_one, follow₂_natCast, follow₂_natCast]
    exact abs_follow_step _ _ _
  rcases k with _ | k
  · have := abs_follow_step (fun k => τ k) a 0
    rw [← follow₂_natCast, ← follow₂_natCast] at this
    simpa using this
  · have e : -((k + 1 : ℕ) : ℤ) + 1 = -(k : ℤ) := by push_cast; ring
    rw [e, follow₂_neg, follow₂_neg]
    have := abs_follow_step (fun k => τ (-k)) a k
    omega

theorem abs_follow₂_sub_le {τ : ℤ → ℝ} {a : ℤ} (h0 : |(a : ℝ) - τ 0| ≤ 2)
    (hτ : ∀ m, |τ (m + 1) - τ m| ≤ 1 / 2) (m : ℤ) : |(follow₂ τ a m : ℝ) - τ m| ≤ 2 := by
  rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
  · rw [follow₂_natCast]
    refine abs_follow_sub_le (τ := fun k => τ k) (by simpa using h0) (fun j => ?_) k
    simpa only [Nat.cast_add_one] using hτ j
  · rw [follow₂_neg]
    refine abs_follow_sub_le (τ := fun k => τ (-k)) (by simpa using h0) (fun j => ?_) k
    have := hτ (-((j + 1 : ℕ) : ℤ))
    have e : -((j + 1 : ℕ) : ℤ) + 1 = -(j : ℤ) := by push_cast; ring
    rw [e, abs_sub_comm] at this
    exact this

/-- The configuration with the heights `H`. -/
def configOf (H : ℤ → ℤ) : Config := fun y => decide (H (y + 1) - H y = -1)

theorem heightOf_cast (η : Config) (a x : ℤ) :
    (heightOf η a x : ℝ) = a + walk (fun y => (stepOf (η y) : ℝ)) x := by
  unfold heightOf walk
  split
  · push_cast
    ring
  · push_cast
    ring

theorem heightOf_configOf {H : ℤ → ℤ}
    (hH : ∀ m, H (m + 1) - H m = 1 ∨ H (m + 1) - H m = -1) (m : ℤ) :
    heightOf (configOf H) (H 0) m = H m := by
  have step : ∀ y, (stepOf (configOf H y) : ℝ) = (H (y + 1) : ℝ) - H y := by
    intro y
    have : stepOf (configOf H y) = H (y + 1) - H y := by
      unfold stepOf configOf
      rcases hH y with h | h <;> simp [h]
    rw [this]
    push_cast
    ring
  set f : ℤ → ℝ := fun m => walk (fun y => (stepOf (configOf H y) : ℝ)) m - ((H m : ℝ) - H 0)
    with hf
  have per : ∀ m, f (m + 1) = f m := by
    intro m
    simp only [hf, walk_add_one, step]
    ring
  have zero : ∀ m, f m = 0 := by
    intro m
    have f0 : f 0 = 0 := by simp [hf]
    induction m using Int.induction_on with
    | zero => exact f0
    | succ i ih => rw [per, ih]
    | pred i ih =>
      have := per (-(i : ℤ) - 1)
      rw [sub_add_cancel] at this
      rw [← this, ih]
  have : (heightOf (configOf H) (H 0) m : ℝ) = H m := by
    rw [heightOf_cast]
    have := zero m
    simp only [hf] at this
    linarith
  exact_mod_cast this

/-- The inf-convolution with `K |x|`. -/
noncomputable def lipReg (K : ℝ) (h : ℝ → ℝ) (x : ℝ) : ℝ := ⨅ y, h y + K * |x - y|

section LipReg

variable {h : ℝ → ℝ} {A K : ℝ}

theorem bddBelow_lipReg (hA : 0 ≤ A) (hg : ∀ x, |h x| ≤ A * (1 + |x|)) (hK : A ≤ K) (x : ℝ) :
    ∀ y, -(A * (1 + |x|)) ≤ h y + K * |x - y| := by
  intro y
  have h1 := (abs_le.1 (hg y)).1
  have h2 : |y| ≤ |x| + |x - y| := by
    have := abs_sub_abs_le_abs_sub y x
    rw [abs_sub_comm y x] at this
    linarith
  have h3 := mul_le_mul_of_nonneg_left h2 hA
  have h4 := mul_le_mul_of_nonneg_right hK (abs_nonneg (x - y))
  nlinarith

theorem lipReg_le (hA : 0 ≤ A) (hg : ∀ x, |h x| ≤ A * (1 + |x|)) (hK : A ≤ K) (x : ℝ) :
    lipReg K h x ≤ h x := by
  have bdd : BddBelow (range fun y => h y + K * |x - y|) :=
    ⟨-(A * (1 + |x|)), by rintro _ ⟨y, rfl⟩; exact bddBelow_lipReg hA hg hK x y⟩
  have := ciInf_le bdd x
  simpa [lipReg] using this

theorem abs_lipReg_le (hA : 0 ≤ A) (hg : ∀ x, |h x| ≤ A * (1 + |x|)) (hK : A ≤ K) (x : ℝ) :
    |lipReg K h x| ≤ A * (1 + |x|) :=
  abs_le.2 ⟨le_ciInf (bddBelow_lipReg hA hg hK x),
    (lipReg_le hA hg hK x).trans (le_abs_self _ |>.trans (hg x))⟩

theorem abs_lipReg_sub_le (hA : 0 ≤ A) (hg : ∀ x, |h x| ≤ A * (1 + |x|)) (hK : A ≤ K)
    (x x' : ℝ) : |lipReg K h x - lipReg K h x'| ≤ K * |x - x'| := by
  have key : ∀ u v : ℝ, lipReg K h u - K * |u - v| ≤ lipReg K h v := by
    intro u v
    refine le_ciInf fun y => ?_
    have bdd : BddBelow (range fun y => h y + K * |u - y|) :=
      ⟨-(A * (1 + |u|)), by rintro _ ⟨z, rfl⟩; exact bddBelow_lipReg hA hg hK u z⟩
    have h1 : lipReg K h u ≤ h y + K * |u - y| := ciInf_le bdd y
    have h2 := mul_le_mul_of_nonneg_left (abs_sub_le u v y) (hA.trans hK)
    rw [mul_add] at h2
    linarith
  have h1 := key x x'
  have h2 := key x' x
  rw [abs_sub_comm x' x] at h2
  rw [abs_le]
  constructor <;> linarith

theorem tendstoUniformlyOn_lipReg (hh : Continuous h) (hA : 0 ≤ A)
    (hg : ∀ x, |h x| ≤ A * (1 + |x|)) {ι : Type*} {l : Filter ι} {K : ι → ℝ}
    (hK : Tendsto K l atTop) (R : ℝ) :
    TendstoUniformlyOn (fun i => lipReg (K i) h) h l (Icc (-R) R) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have uc := (isCompact_Icc (a := -(R + 1)) (b := R + 1)).uniformContinuousOn_of_continuous
    hh.continuousOn
  obtain ⟨d, hd, huc⟩ := Metric.uniformContinuousOn_iff_le.1 uc (ε / 2) (half_pos hε)
  set d' := min d 1 with hd'
  have d'pos : 0 < d' := lt_min hd one_pos
  filter_upwards [hK.eventually_ge_atTop A,
    hK.eventually_ge_atTop (A + 2 * A * (1 + |R|) / d')] with i h1 h2 x hx
  have hxR : |x| ≤ |R| := abs_le.2 ⟨by linarith [hx.1, le_abs_self R],
    by linarith [hx.2, le_abs_self R]⟩
  have low : h x - ε / 2 ≤ lipReg (K i) h x := by
    refine le_ciInf fun y => ?_
    have K0 : 0 ≤ K i := hA.trans h1
    rcases le_or_gt |x - y| d' with hxy | hxy
    · have hx' : x ∈ Icc (-(R + 1)) (R + 1) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hd1 : |x - y| ≤ 1 := hxy.trans (min_le_right _ _)
      have := abs_le.1 hd1
      have hy' : y ∈ Icc (-(R + 1)) (R + 1) :=
        ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have := huc x hx' y hy' (by rw [Real.dist_eq]; exact hxy.trans (min_le_left _ _))
      rw [Real.dist_eq] at this
      have := (abs_le.1 this).2
      have := mul_nonneg K0 (abs_nonneg (x - y))
      linarith
    · have a1 := (abs_le.1 (hg y)).1
      have a2 := (abs_le.1 (hg x)).2
      have a3 : |y| ≤ |x| + |x - y| := by
        have := abs_sub_abs_le_abs_sub y x
        rw [abs_sub_comm y x] at this
        linarith
      have a4 := mul_le_mul_of_nonneg_left a3 hA
      have a5 : A * |x| ≤ A * |R| := mul_le_mul_of_nonneg_left hxR hA
      have a6 : 2 * A * (1 + |R|) ≤ (K i - A) * d' := by
        have := mul_le_mul_of_nonneg_right (show 2 * A * (1 + |R|) / d' ≤ K i - A by linarith)
          d'pos.le
        rwa [div_mul_cancel₀ _ d'pos.ne'] at this
      have a7 : (K i - A) * d' ≤ (K i - A) * |x - y| :=
        mul_le_mul_of_nonneg_left hxy.le (by linarith)
      nlinarith
  have up := lipReg_le hA hg h1 x
  rw [Real.dist_eq, abs_of_nonneg (by linarith)]
  linarith

end LipReg

/-- The scale `(T/2)^(2/3)`. -/
noncomputable def scale (T : ℝ) : ℝ := (T / 2) ^ (2 / 3 : ℝ)

theorem tendsto_scale : Tendsto scale atTop atTop :=
  (tendsto_rpow_atTop (by norm_num)).comp (tendsto_id.atTop_div_const two_pos)

theorem rescale_zero_eq {T : ℝ} (hT : 0 < T) (H : ℤ → ℤ) (X : ℝ) :
    rescale T 0 H X = (√(scale T))⁻¹ * linear (fun m => (H m : ℝ)) (2 * X * scale T) := by
  have e : (T / 2) ^ (-(1 / 3 : ℝ)) = (√(scale T))⁻¹ := by
    have T2 : 0 ≤ T / 2 := by positivity
    rw [scale, Real.sqrt_eq_rpow, ← Real.rpow_mul T2, ← Real.rpow_neg T2]
    norm_num
  unfold rescale
  rw [sub_zero, e]
  rfl

/-- Every continuous start of linear growth is a limit of rescaled height functions. -/
theorem exists_approx_config {h₀ : ℝ → ℝ} (hc : Continuous h₀) {A : ℝ} (hA : 0 ≤ A)
    (hg : ∀ x, |h₀ x| ≤ A * (1 + |x|)) :
    ∃ (η : ℝ → Config) (a : ℝ → ℤ), (∀ T, Even (a T)) ∧
      (∀ᶠ T in atTop, ∀ X,
        |rescale T 0 (heightOf (η T) (a T)) X| ≤ (A + 3) * (1 + |X|)) ∧
      ∀ R : ℝ, TendstoUniformlyOn (fun T => rescale T 0 (heightOf (η T) (a T))) h₀ atTop
        (Icc (-R) R) := by
  set K : ℝ → ℝ := fun T => √(scale T) with hK
  set τ : ℝ → ℤ → ℝ := fun T m => √(scale T) * lipReg (K T) h₀ (m / (2 * scale T)) with hτ
  set a : ℝ → ℤ := fun T => 2 * ⌊τ T 0 / 2⌋ with ha
  set H : ℝ → ℤ → ℤ := fun T => follow₂ (τ T) (a T) with hH
  have Ha : ∀ T, H T 0 = a T := fun T => by
    have := follow₂_natCast (τ T) (a T) 0
    simpa [follow] using this
  refine ⟨fun T => configOf (H T), a, fun T => even_two_mul _, ?_⟩
  have hts : Tendsto K atTop atTop := Real.tendsto_sqrt_atTop.comp tendsto_scale
  have good : ∀ᶠ T in atTop, 0 < T ∧ A ≤ K T ∧ 1 ≤ K T ∧ ∀ X,
      |rescale T 0 (heightOf (configOf (H T)) (a T)) X - lipReg (K T) h₀ X| ≤ 3 / K T := by
    filter_upwards [eventually_gt_atTop 0, hts.eventually_ge_atTop A,
      hts.eventually_ge_atTop 1] with T T0 hAK h1K
    refine ⟨T0, hAK, h1K, fun X => ?_⟩
    have n0 : 0 < scale T := Real.rpow_pos_of_pos (by positivity) _
    set n := scale T with hn
    have sn : 0 < √n := Real.sqrt_pos.2 n0
    have KT : K T = √n := rfl
    have nn : √n * √n = n := Real.mul_self_sqrt n0.le
    -- the target is `1/2`-Lipschitz
    set g : ℝ → ℝ := fun z => √n * lipReg (K T) h₀ (z / (2 * n)) with hgz
    have glip : ∀ z z', |g z - g z'| ≤ 1 / 2 * |z - z'| := by
      intro z z'
      have := abs_lipReg_sub_le hA hg hAK (z / (2 * n)) (z' / (2 * n))
      rw [← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * n)] at this
      simp only [hgz]
      rw [← mul_sub, abs_mul, abs_of_pos sn]
      refine (mul_le_mul_of_nonneg_left this sn.le).trans_eq ?_
      rw [KT]
      field_simp
      rw [Real.sq_sqrt n0.le]
      ring
    have τg : ∀ m : ℤ, τ T m = g m := fun m => rfl
    have τstep : ∀ m, |τ T (m + 1) - τ T m| ≤ 1 / 2 := by
      intro m
      rw [τg, τg]
      refine (glip _ _).trans_eq ?_
      push_cast
      rw [add_sub_cancel_left, abs_one, mul_one]
    have a0 : |(a T : ℝ) - τ T 0| ≤ 2 := by
      have h1 := Int.floor_le (τ T 0 / 2)
      have h2 := Int.lt_floor_add_one (τ T 0 / 2)
      simp only [ha]
      push_cast
      rw [abs_le]
      constructor <;> linarith
    have near : ∀ m, |(H T m : ℝ) - τ T m| ≤ 2 := abs_follow₂_sub_le a0 τstep
    have heq : heightOf (configOf (H T)) (a T) = H T := by
      funext m
      rw [← Ha T]
      exact heightOf_configOf (follow₂_step _ _) m
    rw [heq, rescale_zero_eq T0, ← hn]
    set z := 2 * X * n with hz
    have e1 : |linear (fun m => (H T m : ℝ)) z - linear (τ T) z| ≤ 2 := by
      have hl : linear (fun m => (H T m : ℝ)) z - linear (τ T) z =
          linear (fun m => (H T m : ℝ) - τ T m) z - 0 := by
        unfold linear
        ring
      rw [hl]
      exact abs_linear_sub_le _ _ _ _ (by simpa using near _) (by simpa using near _)
    have e2 : |linear (τ T) z - g z| ≤ 1 / 2 := by
      have h1 := Int.floor_le z
      have h2 := Int.lt_floor_add_one z
      refine abs_linear_sub_le _ _ _ _ ?_ ?_
      · rw [τg]
        refine (glip _ _).trans ?_
        have : |(⌊z⌋ : ℝ) - z| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
        linarith
      · rw [τg]
        refine (glip _ _).trans ?_
        push_cast
        have : |(⌊z⌋ : ℝ) + 1 - z| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
        linarith
    have gz : g z = √n * lipReg (K T) h₀ X := by
      simp only [hgz, hz]
      congr 2
      field_simp
    have e3 : |linear (fun m => (H T m : ℝ)) z - √n * lipReg (K T) h₀ X| ≤ 3 := by
      have := abs_sub_le (linear (fun m => (H T m : ℝ)) z) (linear (τ T) z) (g z)
      rw [gz] at this e2
      linarith
    have e4 : (√n)⁻¹ * linear (fun m => (H T m : ℝ)) z - lipReg (K T) h₀ X =
        (√n)⁻¹ * (linear (fun m => (H T m : ℝ)) z - √n * lipReg (K T) h₀ X) := by
      rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ sn.ne', one_mul]
    rw [e4, abs_mul, abs_of_pos (inv_pos.2 sn), KT, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left e3 (inv_nonneg.2 sn.le)
  refine ⟨good.mono fun T ⟨_, hAK, h1K, h⟩ X => ?_, fun R => ?_⟩
  · have h1 := h X
    have h2 := abs_lipReg_le hA hg hAK X
    have h3 : 3 / K T ≤ 3 := div_le_self (by norm_num) h1K
    have h4 := abs_sub_abs_le_abs_sub (rescale T 0 (heightOf (configOf (H T)) (a T)) X)
      (lipReg (K T) h₀ X)
    nlinarith [abs_nonneg X]
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have u := Metric.tendstoUniformlyOn_iff.1
      (tendstoUniformlyOn_lipReg hc hA hg hts R) (ε / 2) (half_pos hε)
    have small : Tendsto (fun T => 3 / K T) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hts
    filter_upwards [good, u, small.eventually_lt_const (half_pos hε)] with T hT hu hs X hX
    have h1 := hu X hX
    have h2 := hT.2.2.2 X
    rw [Real.dist_eq] at h1 ⊢
    have := abs_sub_le (h₀ X) (lipReg (K T) h₀ X)
      (rescale T 0 (heightOf (configOf (H T)) (a T)) X)
    rw [abs_sub_comm (lipReg (K T) h₀ X)] at this
    linarith

/-! ## The limit functional -/

theorem abs_chainMean_le (κ : ℝ → Kernel C(ℝ, ℝ) C(ℝ, ℝ)) {M : ℝ} :
    ∀ (n : ℕ) (d : Fin n → ℝ), (∀ i, IsMarkovKernel (κ (d i))) → ∀ (h : C(ℝ, ℝ))
      (F : (Fin n → C(ℝ, ℝ)) → ℝ), (∀ r, |F r| ≤ M) → |chainMean κ n d h F| ≤ M := by
  intro n
  induction n with
  | zero => exact fun d _ h F hF => hF _
  | succ n ih =>
    intro d hd h F hF
    have := hd 0
    have := norm_integral_le_of_norm_le_const (μ := κ (d 0) h) (C := M)
      (f := fun g => chainMean κ n (Fin.tail d) g fun r => F (Fin.cons g r))
      (ae_of_all _ fun g => ih (Fin.tail d) (fun i => hd i.succ) g _ fun r => hF _)
    simpa [chainMean] using this

theorem stronglyMeasurable_chainMean (κ : ℝ → Kernel C(ℝ, ℝ) C(ℝ, ℝ)) :
    ∀ (n : ℕ) (d : Fin n → ℝ), (∀ i, IsMarkovKernel (κ (d i))) →
      ∀ {A : Type} [MeasurableSpace A] (H : A → C(ℝ, ℝ)), Measurable H →
      ∀ (F : A × (Fin n → C(ℝ, ℝ)) → ℝ), Measurable F →
      StronglyMeasurable fun a => chainMean κ n d (H a) fun r => F (a, r) := by
  intro n
  induction n with
  | zero =>
    intro d _ A _ H _ F hF
    exact (hF.comp (measurable_id.prodMk measurable_const)).stronglyMeasurable
  | succ n ih =>
    intro d hd A _ H hH F hF
    have := hd 0
    set F' : (A × C(ℝ, ℝ)) × (Fin n → C(ℝ, ℝ)) → ℝ :=
      fun p => F (p.1.1, Fin.cons p.1.2 p.2) with hF'
    have mF' : Measurable F' := by
      refine hF.comp (measurable_fst.fst.prodMk (measurable_pi_iff.2 fun i => ?_))
      induction i using Fin.cases with
      | zero => simpa only [Fin.cons_zero] using measurable_fst.snd
      | succ i =>
        simp only [Fin.cons_succ]
        exact (measurable_pi_apply i).comp measurable_snd
    have inner := ih (Fin.tail d) (fun i => hd i.succ) (A := A × C(ℝ, ℝ)) Prod.snd
      measurable_snd F' mF'
    exact StronglyMeasurable.integral_kernel_prod_right' (κ := (κ (d 0)).comap H hH) inner

/-! ## Random starts from fixed starts -/

theorem isProbabilityMeasure_clockLaw (ι : Type) : IsProbabilityMeasure (clockLaw ι) := by
  have := isProbabilityMeasure_expMeasure one_pos
  unfold clockLaw
  infer_instance

theorem measurable_heightOf_state (p : ℤ →₀ ℝ≥0) (t : ℝ) (x : ℤ) :
    Measurable fun q : (Config × ℤ) × Marks ℤ =>
      (heightOf (state (exclusion p) q.2 t q.1.1).1
        (q.1.2 + 2 * (state (exclusion p) q.2 t q.1.1).2) x : ℝ) := by
  have ms : Measurable fun q : (Config × ℤ) × Marks ℤ =>
      state (exclusion p) q.2 t q.1.1 :=
    measurable_state_comp (exclusion p) (measurable_rate_exclusion p) t
      (f := fun q : (Config × ℤ) × Marks ℤ => q.1.1) (g := fun q => q.2)
      measurable_fst.fst measurable_snd
  have mstep : ∀ y : ℤ, Measurable fun q : (Config × ℤ) × Marks ℤ =>
      (stepOf ((state (exclusion p) q.2 t q.1.1).1 y) : ℝ) := fun y =>
    (measurable_of_finite (fun b : Bool => (stepOf b : ℝ))).comp
      ((measurable_pi_apply y).comp ms.fst)
  have ma : Measurable fun q : (Config × ℤ) × Marks ℤ =>
      ((q.1.2 + 2 * (state (exclusion p) q.2 t q.1.1).2 : ℤ) : ℝ) :=
    (measurable_of_countable (Int.cast : ℤ → ℝ)).comp
      (measurable_fst.snd.add (ms.snd.const_mul 2))
  simp only [heightOf_cast]
  refine ma.add ?_
  unfold walk
  split
  · exact Finset.measurable_fun_sum _ fun y _ => mstep y
  · exact (Finset.measurable_fun_sum _ fun y _ => mstep y).neg

theorem measurable_scaledHeight (p : ℤ →₀ ℝ≥0) (d T t X : ℝ) :
    Measurable fun q : (Config × ℤ) × Marks ℤ =>
      scaledHeight (exclusion p) d T q.2 q.1.1 q.1.2 t X := by
  unfold scaledHeight rescale interp
  have m := fun x => measurable_heightOf_state p (t * T / d) x
  exact (((m _).add (((m _).sub (m _)).const_mul _)).sub_const _).const_mul _

open scoped Classical in
/-- **Random starts follow from fixed starts.** -/
theorem randomStart_of_everyStart (H : ExclusionEveryStartStatement) :
    ExclusionRandomStartStatement := by
  intro p hp hgen μ hμ hev W hW Ω _ P _ G hG hlaw κ hκ m n t ht0 htm τ X F
  have := isProbabilityMeasure_clockLaw ℤ
  -- the kernels of the chain are Markov
  have hd : ∀ i : Fin m, IsMarkovKernel (κ (increments t i)) := by
    intro i
    refine (hκ _ ?_).markov
    unfold increments
    rcases i with ⟨i, hi⟩
    rcases i with _ | i
    · simpa using ht0 ⟨0, hi⟩
    · have e : (⟨i + 1, hi⟩ : Fin m).castSucc =
          (⟨i, Nat.lt_of_succ_lt hi⟩ : Fin m).succ := rfl
      rw [e, Fin.cons_succ]
      exact sub_pos.2 (htm (Fin.mk_lt_mk.2 (Nat.lt_succ_self i)))
  set F' : (Fin (m + 1) → C(ℝ, ℝ)) → ℝ := fun r => F fun i => r (τ i).succ (X i) with hF'
  set g₀ : (ℝ →ᵇ ℝ) → ℝ := fun w => pathMeanFrom κ t (weightedStart w) F' with hg₀
  have g₀b : ∀ w, |g₀ w| ≤ ‖F‖ := by
    intro w
    refine abs_chainMean_le κ m _ hd _ _ fun r => ?_
    rw [← Real.norm_eq_abs]
    exact F.norm_coe_le_norm _
  have cstart : Continuous weightedStart := by
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    change Continuous fun q : (ℝ →ᵇ ℝ) × ℝ => -((1 + |q.2|) * q.1 q.2)
    exact ((continuous_const.add continuous_snd.abs).mul continuous_eval).neg
  have g₀m : AEStronglyMeasurable (fun ω => g₀ (G ω)) P := by
    have mF : Measurable fun q : C(ℝ, ℝ) × (Fin m → C(ℝ, ℝ)) => F' (Fin.cons q.1 q.2) := by
      have mc : Measurable fun q : C(ℝ, ℝ) × (Fin m → C(ℝ, ℝ)) =>
          (Fin.cons q.1 q.2 : Fin (m + 1) → C(ℝ, ℝ)) := by
        refine measurable_pi_iff.2 fun i => ?_
        induction i using Fin.cases with
        | zero => simpa only [Fin.cons_zero] using measurable_fst
        | succ i =>
          simp only [Fin.cons_succ]
          exact (measurable_pi_apply i).comp measurable_snd
      have mF' : Measurable F' :=
        F.continuous.measurable.comp (measurable_pi_iff.2 fun i =>
          (continuous_eval_const (X i)).measurable.comp (measurable_pi_apply _))
      exact mF'.comp mc
    have sm := stronglyMeasurable_chainMean κ m (increments t) hd (A := C(ℝ, ℝ)) id
      measurable_id _ mF
    have ws : AEStronglyMeasurable (fun ω => weightedStart (G ω)) P :=
      cstart.comp_aestronglyMeasurable hG
    exact (sm.measurable.comp_aemeasurable ws.aemeasurable).aestronglyMeasurable
  -- the conditional expectations given the start
  set obs : ℝ → (Config × ℤ) × Marks ℤ → ℝ := fun T q => F fun i =>
    -scaledHeight (exclusion p) (drift p) T q.2 q.1.1 q.1.2 (t (τ i)) (X i) with hobs
  have mobs : ∀ T, Measurable (obs T) := fun T =>
    F.continuous.measurable.comp (measurable_pi_iff.2 fun i =>
      (measurable_scaledHeight p _ _ _ _).neg)
  set gT : ℝ → Config × ℤ → ℝ := fun T s => ∫ ω, obs T (s, ω) ∂(clockLaw ℤ) with hgT
  have mgT : ∀ T, StronglyMeasurable (gT T) := fun T =>
    (mobs T).stronglyMeasurable.integral_prod_right'
  have gTb : ∀ T s, |gT T s| ≤ ‖F‖ := by
    intro T s
    have := norm_integral_le_of_norm_le_const (μ := clockLaw ℤ) (C := ‖F‖)
      (f := fun ω => obs T (s, ω)) (ae_of_all _ fun ω => F.norm_coe_le_norm _)
    simpa using this
  -- odd heights do not occur
  set e : Config × ℤ → Config × ℤ := fun s => if Even s.2 then s else (s.1, 0) with he
  have me : Measurable e := by
    refine Measurable.ite ?_ measurable_id (measurable_fst.prodMk measurable_const)
    exact measurable_snd (MeasurableSet.of_discrete (s := {k : ℤ | Even k}))
  have even_e : ∀ s, Even (e s).2 := by
    intro s
    simp only [he]
    split
    · assumption
    · exact Even.zero
  have ae_e : ∀ T, ∀ᵐ s ∂(μ T), e s = s := fun T =>
    (hev T).mono fun s hs => if_pos hs
  have main : Tendsto (fun T => ∫ s, gT T (e s) ∂(μ T)) atTop
      (𝓝 (∫ ω, g₀ (G ω) ∂P)) := by
    refine tendsto_integral_of_continuous_convergence (E := ℝ →ᵇ ℝ)
      (μ := μ) (φ := fun T s => W T (e s)) (g := fun T s => gT T (e s)) (g₀ := g₀)
      (M := ‖F‖) (fun T s => gTb T _) (fun T => ((mgT T).comp_measurable me).aestronglyMeasurable)
      (fun Φ => ?_) (fun x ε hε => ?_) hG g₀m g₀b
    · refine (hlaw Φ).congr fun T => lintegral_congr_ae ?_
      filter_upwards [ae_e T] with s hs
      rw [hs]
    -- continuous convergence, by contradiction
    by_contra hcon
    push Not at hcon
    have bad : ∀ (k : ℕ) (b : ℝ), ∃ T, b ≤ T ∧ ∃ s, dist (W T (e s)) x < 1 / (k + 1) ∧
        ε < |gT T (e s) - g₀ x| := by
      intro k b
      have := hcon (1 / (k + 1)) (by positivity)
      rw [frequently_atTop] at this
      exact this b
    choose Tb hTb sb hsb using bad
    let Ts : ℕ → ℝ := Nat.rec (Tb 0 0) fun k T => Tb (k + 1) (T + 1)
    let ss : ℕ → Config × ℤ := fun k =>
      Nat.casesOn k (e (sb 0 0)) fun k => e (sb (k + 1) (Ts k + 1))
    have hss : ∀ k, dist (W (Ts k) (ss k)) x < 1 / (k + 1) ∧
        ε < |gT (Ts k) (ss k) - g₀ x| ∧ Even (ss k).2 := by
      intro k
      rcases k with _ | k
      · exact ⟨(hsb 0 0).1, (hsb 0 0).2, even_e _⟩
      · exact ⟨(hsb (k + 1) (Ts k + 1)).1, (hsb (k + 1) (Ts k + 1)).2, even_e _⟩
    have step : ∀ k, Ts k + 1 ≤ Ts (k + 1) := fun k => hTb (k + 1) (Ts k + 1)
    have mono : StrictMono Ts := strictMono_nat_of_lt_succ fun k =>
      lt_of_lt_of_le (lt_add_one _) (step k)
    have grow : ∀ k : ℕ, Ts 0 + k ≤ Ts k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        push_cast
        linarith [step k]
    have Tsinf : Tendsto Ts atTop atTop :=
      tendsto_atTop_mono grow (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)
    -- the start `x` and configurations near it
    set h₀ : C(ℝ, ℝ) := ⟨fun y => (1 + |y|) * x y,
      (continuous_const.add continuous_abs).mul x.continuous⟩ with hh₀
    have growth : ∀ y, |h₀ y| ≤ ‖x‖ * (1 + |y|) := by
      intro y
      have w : (0 : ℝ) ≤ 1 + |y| := by positivity
      change |(1 + |y|) * x y| ≤ _
      rw [abs_mul, abs_of_nonneg w, mul_comm]
      exact mul_le_mul_of_nonneg_right (by rw [← Real.norm_eq_abs]; exact x.norm_coe_le_norm y) w
    obtain ⟨η, a, aeven, abound, aconv⟩ :=
      exists_approx_config h₀.continuous (norm_nonneg x) growth
    classical
    have dec : ∀ T : ℝ, Decidable (∃ k, Ts k = T) := fun _ => Classical.propDecidable _
    set s' : ℝ → Config × ℤ := fun T : ℝ =>
      if h : ∃ k, Ts k = T then ss h.choose else (η T, a T) with hs'
    have s'T : ∀ k, s' (Ts k) = ss k := by
      intro k
      have h : ∃ j, Ts j = Ts k := ⟨k, rfl⟩
      simp only [hs', dif_pos h]
      rw [mono.injective h.choose_spec]
    have s'cases : ∀ T, (∃ k, Ts k = T ∧ s' T = ss k) ∨ s' T = (η T, a T) := by
      intro T
      rcases em (∃ k, Ts k = T) with h | h
      · refine Or.inl ⟨h.choose, h.choose_spec, ?_⟩
        exact dif_pos h
      · exact Or.inr (dif_neg h)
    -- at the chosen times the rescaled height is near `h₀`
    have near : ∀ k y, |rescale (Ts k) 0 (heightOf (ss k).1 (ss k).2) y - h₀ y| ≤
        (1 / (k + 1)) * (1 + |y|) := by
      intro k y
      have w : (0 : ℝ) < 1 + |y| := by positivity
      have h1 := (BoundedContinuousFunction.dist_coe_le_dist y).trans (hss k).1.le
      rw [hW, Real.dist_eq] at h1
      have e1 : rescale (Ts k) 0 (heightOf (ss k).1 (ss k).2) y - h₀ y =
          (rescale (Ts k) 0 (heightOf (ss k).1 (ss k).2) y / (1 + |y|) - x y) * (1 + |y|) := by
        rw [sub_mul, div_mul_cancel₀ _ w.ne', mul_comm (x y)]
        rfl
      rw [e1, abs_mul, abs_of_pos w]
      exact mul_le_mul_of_nonneg_right h1 w.le
    have late : ∀ N : ℕ, ∀ᶠ T in atTop, ∀ k, Ts k = T → N ≤ k := by
      intro N
      filter_upwards [eventually_gt_atTop (Ts N)] with T hT k hk
      exact (mono.lt_iff_lt.1 (hk ▸ hT)).le
    have conv := H p hp hgen (fun T => (s' T).1) (fun T => (s' T).2) (fun T => by
        rcases s'cases T with ⟨k, -, h⟩ | h
        · rw [h]
          exact (hss k).2.2
        · rw [h]
          exact aeven T) (‖x‖ + 3) (by
        filter_upwards [abound] with T hT y
        rcases s'cases T with ⟨k, hk, h⟩ | h
        swap
        · rw [h]
          exact hT y
        rw [h, ← hk]
        have h1 := near k y
        have h2 := growth y
        have h3 : (1 : ℝ) / (k + 1) ≤ 1 :=
          div_le_one_of_le₀ (le_add_of_nonneg_left k.cast_nonneg) (by positivity)
        have h4 := mul_le_mul_of_nonneg_right h3 (show (0 : ℝ) ≤ 1 + |y| by positivity)
        have h5 := abs_sub_abs_le_abs_sub (rescale (Ts k) 0 (heightOf (ss k).1 (ss k).2) y)
          (h₀ y)
        nlinarith [abs_nonneg y]) h₀ (fun R => by
        rw [Metric.tendstoUniformlyOn_iff]
        intro d dpos
        have R0 : (0 : ℝ) < 1 + |R| := by positivity
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt (div_pos dpos R0)
        filter_upwards [Metric.tendstoUniformlyOn_iff.1 (aconv R) d dpos, late N] with T hT hl y hy
        rcases s'cases T with ⟨k, hk, h⟩ | h
        swap
        · rw [h]
          exact hT y hy
        have hyR : |y| ≤ |R| := abs_le.2 ⟨by linarith [hy.1, le_abs_self R],
          by linarith [hy.2, le_abs_self R]⟩
        rw [h, ← hk, Real.dist_eq, abs_sub_comm]
        refine lt_of_le_of_lt (near k y) ?_
        have h1 : (1 : ℝ) / (k + 1) ≤ 1 / (N + 1) := Nat.one_div_le_one_div (hl k hk)
        calc 1 / ((k : ℝ) + 1) * (1 + |y|) ≤ 1 / (N + 1) * (1 + |R|) :=
              mul_le_mul h1 (by linarith) (by positivity) (by positivity)
          _ < d / (1 + |R|) * (1 + |R|) := mul_lt_mul_of_pos_right hN R0
          _ = d := div_mul_cancel₀ _ R0.ne') κ hκ m n t ht0 htm τ X F
    have neg : -h₀ = weightedStart x := by
      ext y
      rfl
    rw [neg] at conv
    have conv' : Tendsto (fun k => gT (Ts k) (ss k)) atTop (𝓝 (g₀ x)) := by
      refine (conv.comp Tsinf).congr fun k => ?_
      simp only [Function.comp_apply, hgT, hobs, s'T k]
    obtain ⟨k, hk⟩ := (Metric.tendsto_nhds.1 conv' ε hε).exists
    rw [Real.dist_eq] at hk
    exact absurd (hss k).2.1 (not_lt.2 hk.le)
  refine main.congr fun T => ?_
  have iobs : Integrable (obs T) ((μ T).prod (clockLaw ℤ)) := by
    have := hμ T
    exact Integrable.of_bound (mobs T).aestronglyMeasurable ‖F‖
      (ae_of_all _ fun q => F.norm_coe_le_norm _)
  have := hμ T
  rw [show (∫ w, F (fun i => -scaledHeight (exclusion p) (drift p) T w.2 w.1.1 w.1.2 (t (τ i))
      (X i)) ∂((μ T).prod (clockLaw ℤ))) = ∫ w, obs T w ∂((μ T).prod (clockLaw ℤ)) from rfl,
    integral_prod _ iobs]
  refine integral_congr_ae ?_
  filter_upwards [ae_e T] with s hs
  rw [hs]

end FiniteRangeExclusion.Donsker
