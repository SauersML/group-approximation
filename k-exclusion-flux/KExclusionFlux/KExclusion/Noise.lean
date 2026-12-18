/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import KExclusionFlux.Growth.Rings.Noise
public import KExclusionFlux.KExclusion.Influence
public import KExclusionFlux.KExclusion.Tails

/-!
# Noise and covariances of the heights in K-exclusion

Finitely many bonds `s` have clocks, and the start `h` is admissible.  `meanInfluence K s q r y z h`
is the mean raise at `z` at the time `q + r` that is due to an additional ring of the bond `y` at
the time `q`.  At the time `T`:

* `meanInfluence_mem`, `sum_meanInfluence`: the mean influences lie between zero and one, and over
  all bonds they add up to the mean raise.
* `mul_le_moment_two`: if at every time the squares of the mean influences on the height at `z` add
  up to at least `c`, then its variance is at least `T * c`.
* `integral_sq_sum_meanInfluence_le`, `mul_sq_div_le_moment_two`: if at every time a few bonds
  together have a large influence on the height at `z`, then its variance is large.
* `covariance_mem`, `covariance_le_mul`: the covariance of two heights lies between zero and the
  integral over the times of the sum over the bonds of the smaller one of the two mean influences.
* `cube_mul_nonneg`, `cube_mul_le_integral`, `cube_mul_le_mul`: for the third power of one
  deviation times the other deviation, the same with the square root of the smaller one of the two
  mean influences, and with the factor `3 * √(mean of (|deviation| + 1) ^ 4)`.
* `moment_two_le`, `moment_four_le`: if this sum of square roots is at most `c` at every time, then
  the second and fourth moment at `z` are at most a constant times those of `g z' - g z - a`, for
  any number `a`, plus an error with the factor `T * c`.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory

namespace KExclusionFlux.KExclusion

open Growth Growth.Rings

variable {K : ℝ} {s : Finset ℤ} {h : ℤ → ℝ}

/-- The covariance of the heights at `z` and `z'` at the time `t`, for the start `h`. -/
noncomputable def covariance (K : ℝ) (s : Finset ℤ) (t : ℝ) (z z' : ℤ) (h : ℤ → ℝ) : ℝ :=
  (box K s).semi t (fun g ↦ (g z - meanHeight K s t z h) * (g z' - meanHeight K s t z' h)) h

theorem continuous_meanInfluence (K : ℝ) {y : ℤ} (hy : y ∈ s) (T : ℝ) (z : ℤ) (h : ℤ → ℝ) :
    Continuous fun q ↦ meanInfluence K s q (T - q) y z h :=
  continuous_meanGain (tame_height K s z) T ⟨y, hy⟩ h

/-! ### The rule on the admissible heights -/

theorem coe_run_admissibleBox (hK : 0 ≤ K) (s : Finset ℤ) (g : {h | Admissible K h})
    (l : List s) :
    (((admissibleBox hK s).run g l : {h | Admissible K h}) : ℤ → ℝ) =
      after K (l.map Subtype.val) g :=
  (coe_run_restrict _ _ _ g l).trans (run_box K s l g)

theorem unitRaise_admissibleBox (hK : 0 ≤ K) (s : Finset ℤ) (z : ℤ) :
    (admissibleBox hK s).UnitRaise fun g ↦ (g : ℤ → ℝ) z := by
  have h1 : ∀ (i : s) (g : {h | Admissible K h}) (l : List s),
      (((admissibleBox hK s).run ((admissibleBox hK s).move i g) l :
        {h | Admissible K h}) : ℤ → ℝ) = after K (l.map Subtype.val) (ringAt K i g) :=
    fun i g l ↦ coe_run_admissibleBox hK s _ l
  constructor
  · intro i g l
    have h2 : after K (l.map Subtype.val) g z ≤ after K (l.map Subtype.val) (ringAt K i g) z :=
      after_mono _ (Admissible.le_ringAt g.2 i) z
    exact ((congrFun (coe_run_admissibleBox hK s g l) z).trans_le h2).trans_eq
      (congrFun (h1 i g l) z).symm
  · intro i g l
    have h2 := after_ringAt_le K (l.map Subtype.val) i g z
    exact ((congrFun (h1 i g l) z).trans_le h2).trans_eq
      (congrArg (· + 1) (congrFun (coe_run_admissibleBox hK s g l) z).symm)

theorem meanGain_admissibleBox (hK : 0 ≤ K) (s : Finset ℤ) (q r : ℝ) (z : ℤ) (i : s)
    (h : {h | Admissible K h}) :
    (admissibleBox hK s).meanGain q r (fun g ↦ (g : ℤ → ℝ) z) i h =
      meanInfluence K s q r i z h := by
  have e : ∀ g, (admissibleBox hK s).semi r (fun g ↦ (g : ℤ → ℝ) z) g = meanHeight K s r z g :=
    fun g ↦ semi_admissibleBox hK s r (fun g ↦ g z) g
  have h1 : (admissibleBox hK s).gain r (fun g ↦ (g : ℤ → ℝ) z) i =
      fun g : {h | Admissible K h} ↦
        meanHeight K s r z (ringAt K i g) - meanHeight K s r z g := by
    funext g
    exact congrArg₂ (fun a b : ℝ ↦ a - b) (e ((admissibleBox hK s).move i g)) (e g)
  have h2 := semi_admissibleBox hK s q
    (fun g ↦ meanHeight K s r z (ringAt K i g) - meanHeight K s r z g) h
  exact (congrArg (fun F ↦ (admissibleBox hK s).semi q F h) h1).trans h2

/-- **A mean influence lies between zero and one.** -/
theorem meanInfluence_mem (hh : Admissible K h) (hK : 0 ≤ K) {q r : ℝ} (hq : 0 ≤ q) (hr : 0 ≤ r)
    {y : ℤ} (hy : y ∈ s) (z : ℤ) :
    0 ≤ meanInfluence K s q r y z h ∧ meanInfluence K s q r y z h ≤ 1 := by
  have e := meanGain_admissibleBox hK s q r z ⟨y, hy⟩ ⟨h, hh⟩
  have h1 := unitRaise_admissibleBox hK s z
  have h2 := h1.meanGain_nonneg (fun _ ↦ zero_le_one) (tame_admissibleBox hK s z) hq hr ⟨y, hy⟩
    ⟨h, hh⟩
  have h3 := h1.meanGain_le_one (fun _ ↦ zero_le_one) (tame_admissibleBox hK s z) hq hr ⟨y, hy⟩
    ⟨h, hh⟩
  exact ⟨h2.trans_eq e, e.symm.trans_le h3⟩

/-- **The mean influences add up to the mean raise.** -/
theorem sum_meanInfluence (K : ℝ) (s : Finset ℤ) (q r : ℝ) (z : ℤ) (h : ℤ → ℝ) :
    ∑ y ∈ s, meanInfluence K s q r y z h = meanRaise K s (q + r) z h := by
  have h1 := semi_finsetSum (R := box K s) s
    (f := fun y g ↦ meanHeight K s r z (ringAt K y g) - meanHeight K s r z g)
    (fun y hy ↦ tame_meanHeight_ringAt K s r hy z) q h
  have e : (fun g ↦ ∑ y ∈ s, (meanHeight K s r z (ringAt K y g) - meanHeight K s r z g)) =
      meanRaise K s r z := funext fun g ↦ sum_meanHeight_ringAt K s r z g
  have h2 : (box K s).semi q (meanRaise K s r z) h = meanRaise K s (q + r) z h :=
    (congrFun (semi_add (tame_height K s z).gen q r) h).symm
  exact h1.symm.trans ((congrArg (fun F ↦ (box K s).semi q F h) e).trans h2)

/-- The same up to the time `T`. -/
theorem sum_meanInfluence_sub (K : ℝ) (s : Finset ℤ) (q T : ℝ) (z : ℤ) (h : ℤ → ℝ) :
    ∑ y ∈ s, meanInfluence K s q (T - q) y z h = meanRaise K s T z h := by
  rw [sum_meanInfluence, add_sub_cancel]

/-- A sum over the clocks, each with the rate one. -/
theorem sum_rate_admissibleBox (hK : 0 ≤ K) (s : Finset ℤ) (F : ℤ → ℝ) :
    ∑ i : s, (admissibleBox hK s).rate i * F i = ∑ y ∈ s, F y := by
  refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) (Finset.sum_coe_sort s F)
  exact one_mul _

/-- A sum over some of the clocks, each with the rate one. -/
theorem sum_rate_subset (hK : 0 ≤ K) {B : Finset ℤ} (hB : B ⊆ s) (F : ℤ → ℝ) :
    ∑ i ∈ B.subtype (· ∈ s), (admissibleBox hK s).rate i * F i = ∑ y ∈ B, F y := by
  refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    (Finset.sum_subtype_of_mem F fun _ hy ↦ hB hy)
  exact one_mul _

theorem sum_rate_card (hK : 0 ≤ K) {B : Finset ℤ} (hB : B ⊆ s) :
    ∑ i ∈ B.subtype (· ∈ s), (admissibleBox hK s).rate i = B.card := by
  have h1 := sum_rate_subset hK hB fun _ ↦ 1
  simpa only [mul_one, Finset.sum_const, nsmul_eq_mul] using h1

/-- The mean influences of some of the bonds. -/
theorem sum_meanGain_subset (hK : 0 ≤ K) (hh : Admissible K h) {B : Finset ℤ} (hB : B ⊆ s)
    (q r : ℝ) (z : ℤ) :
    ∑ i ∈ B.subtype (· ∈ s), (admissibleBox hK s).rate i *
        (admissibleBox hK s).meanGain q r (fun g ↦ (g : ℤ → ℝ) z) i ⟨h, hh⟩ =
      ∑ y ∈ B, meanInfluence K s q r y z h := by
  refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    (sum_rate_subset hK hB fun y ↦ meanInfluence K s q r y z h)
  exact congrArg ((admissibleBox hK s).rate i * ·) (meanGain_admissibleBox hK s q r z i ⟨h, hh⟩)

/-- The covariance, with the rule on the admissible heights. -/
theorem covariance_eq (hK : 0 ≤ K) (hh : Admissible K h) (s : Finset ℤ) (T : ℝ) (z z' : ℤ) :
    (admissibleBox hK s).semi T (fun g ↦
      ((g : ℤ → ℝ) z - (admissibleBox hK s).semi T (fun g ↦ (g : ℤ → ℝ) z) ⟨h, hh⟩) *
        ((g : ℤ → ℝ) z' - (admissibleBox hK s).semi T (fun g ↦ (g : ℤ → ℝ) z') ⟨h, hh⟩))
          ⟨h, hh⟩ = covariance K s T z z' h := by
  rw [semi_admissibleBox hK s T (fun g ↦ g z) ⟨h, hh⟩,
    semi_admissibleBox hK s T (fun g ↦ g z') ⟨h, hh⟩]
  exact semi_admissibleBox hK s T (fun g ↦ (g z - meanHeight K s T z h) *
    (g z' - meanHeight K s T z' h)) ⟨h, hh⟩

/-- The covariance of a height with itself is its variance. -/
theorem covariance_self (K : ℝ) (s : Finset ℤ) (T : ℝ) (z : ℤ) (h : ℤ → ℝ) :
    covariance K s T z z h = moment K s 2 T z h := by
  have e : (fun g : ℤ → ℝ ↦ (g z - meanHeight K s T z h) * (g z - meanHeight K s T z h)) =
      fun g ↦ |g z - meanHeight K s T z h| ^ 2 :=
    funext fun _ ↦ ((sq_abs _).trans (sq _)).symm
  unfold covariance moment
  rw [e]

/-! ### The variance from below -/

/-- **The variance from below, with squares.** -/
theorem mul_le_moment_two (hh : Admissible K h) (hK : 0 ≤ K) {z : ℤ} {T c : ℝ} (hT : 0 ≤ T)
    (hc : ∀ q ∈ Set.Icc 0 T, c ≤ ∑ y ∈ s, meanInfluence K s q (T - q) y z h ^ 2) :
    T * c ≤ moment K s 2 T z h := by
  rw [← covariance_self, ← covariance_eq hK hh]
  refine mul_le_variance (fun _ ↦ zero_le_one) (tame_admissibleBox hK s z) hT
    fun q hq ↦ (hc q hq).trans_eq ?_
  refine Eq.trans (sum_rate_admissibleBox hK s fun y ↦
    meanInfluence K s q (T - q) y z h ^ 2).symm (Finset.sum_congr rfl fun i _ ↦ ?_)
  exact congrArg (fun r ↦ (admissibleBox hK s).rate i * r ^ 2)
    (meanGain_admissibleBox hK s q (T - q) z i ⟨h, hh⟩).symm

/-- **The variance from below.**  The set `B q` of bonds can depend on the time `q` in any way.  But
if the integrand is not measurable for this choice, then the integral is zero by convention, and the
bound says nothing.  `mul_sq_div_le_moment_two` asks for a bound at every time instead and does not
have this problem. -/
theorem integral_sq_sum_meanInfluence_le (hh : Admissible K h) (hK : 0 ≤ K) (z : ℤ) {T : ℝ}
    (hT : 0 ≤ T) {B : ℝ → Finset ℤ} (hB : ∀ q, B q ⊆ s) :
    ∫ q in (0 : ℝ)..T, (∑ y ∈ B q, meanInfluence K s q (T - q) y z h) ^ 2 / (B q).card ≤
      moment K s 2 T z h := by
  have h1 := integral_sq_sum_meanGain_le (R := admissibleBox hK s) (fun _ ↦ zero_le_one)
    (tame_admissibleBox hK s z) hT (fun q ↦ (B q).subtype (· ∈ s)) ⟨h, hh⟩
  refine (le_of_eq (intervalIntegral.integral_congr fun q _ ↦ ?_)).trans
    (h1.trans_eq ((covariance_eq hK hh s T z z).trans (covariance_self K s T z h)))
  exact (congrArg₂ (fun a b : ℝ ↦ a ^ 2 / b) (sum_meanGain_subset hK hh (hB q) q (T - q) z)
    (sum_rate_card hK (hB q))).symm

/-- **The variance from below, with constants.**  If at every time up to `T` at most `N` bonds have
together at least the mean influence `a` on the height at `z`, then the variance of this height at
the time `T` is at least `T * a ^ 2 / N`. -/
theorem mul_sq_div_le_moment_two (hh : Admissible K h) (hK : 0 ≤ K) {z : ℤ} {T a N : ℝ}
    (hT : 0 ≤ T) (ha : 0 ≤ a) (hN : 0 < N)
    (hB : ∀ q ∈ Set.Icc 0 T, ∃ B ⊆ s, (B.card : ℝ) ≤ N ∧
      a ≤ ∑ y ∈ B, meanInfluence K s q (T - q) y z h) :
    T * (a ^ 2 / N) ≤ moment K s 2 T z h := by
  rw [← covariance_self, ← covariance_eq hK hh]
  refine mul_sq_div_le_variance (fun _ ↦ zero_le_one) (tame_admissibleBox hK s z) hT ha hN
    fun q hq ↦ ?_
  obtain ⟨B, hBs, h1, h2⟩ := hB q hq
  exact ⟨B.subtype (· ∈ s), (sum_rate_card hK hBs).trans_le h1,
    h2.trans_eq (sum_meanGain_subset hK hh hBs q (T - q) z).symm⟩

/-! ### Covariances from above -/

/-- **The covariance of two heights.** -/
theorem covariance_mem (hh : Admissible K h) (hK : 0 ≤ K) (z z' : ℤ) {T : ℝ} (hT : 0 ≤ T) :
    0 ≤ covariance K s T z z' h ∧ covariance K s T z z' h ≤
      ∫ q in (0 : ℝ)..T, ∑ y ∈ s,
        min (meanInfluence K s q (T - q) y z h) (meanInfluence K s q (T - q) y z' h) := by
  have h1 := covariance_le_integral (R := admissibleBox hK s) (fun _ ↦ zero_le_one)
    (tame_admissibleBox hK s z) (tame_admissibleBox hK s z') (unitRaise_admissibleBox hK s z)
    (unitRaise_admissibleBox hK s z') hT ⟨h, hh⟩
  have h2 := covariance_eq hK hh s T z z'
  refine ⟨h1.1.trans_eq h2,
    (h2.symm.trans_le h1.2).trans (le_of_eq (intervalIntegral.integral_congr fun q _ ↦ ?_))⟩
  refine Eq.trans ?_ (sum_rate_admissibleBox hK s fun y ↦
    min (meanInfluence K s q (T - q) y z h) (meanInfluence K s q (T - q) y z' h))
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact congrArg ((admissibleBox hK s).rate i * ·) (congrArg₂ min
    (meanGain_admissibleBox hK s q (T - q) z i ⟨h, hh⟩)
    (meanGain_admissibleBox hK s q (T - q) z' i ⟨h, hh⟩))

/-- An integral over the times up to `T` is at most `T` times a bound for all times. -/
theorem integral_le_mul {F : ℝ → ℝ} (hF : Continuous F) {T m : ℝ} (hT : 0 ≤ T)
    (hm : ∀ q ∈ Set.Icc 0 T, F q ≤ m) : ∫ q in (0 : ℝ)..T, F q ≤ T * m := by
  have h1 : ∫ q in (0 : ℝ)..T, F q ≤ ∫ _ in (0 : ℝ)..T, m :=
    intervalIntegral.integral_mono_on hT (hF.intervalIntegrable 0 T)
      (continuous_const.intervalIntegrable 0 T) hm
  rwa [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1

theorem continuous_min_meanInfluence (K : ℝ) {y : ℤ} (hy : y ∈ s) (T : ℝ) (z z' : ℤ)
    (h : ℤ → ℝ) : Continuous fun q ↦
      min (meanInfluence K s q (T - q) y z h) (meanInfluence K s q (T - q) y z' h) :=
  (continuous_meanInfluence K hy T z h).min (continuous_meanInfluence K hy T z' h)

/-- **The covariance of two heights, with a bound for all times.** -/
theorem covariance_le_mul (hh : Admissible K h) (hK : 0 ≤ K) {z z' : ℤ} {T m : ℝ} (hT : 0 ≤ T)
    (hm : ∀ q ∈ Set.Icc 0 T, ∑ y ∈ s,
      min (meanInfluence K s q (T - q) y z h) (meanInfluence K s q (T - q) y z' h) ≤ m) :
    covariance K s T z z' h ≤ T * m :=
  (covariance_mem hh hK z z' hT).2.trans (integral_le_mul
    (continuous_finsetSum _ fun _ hy ↦ continuous_min_meanInfluence K hy T z z' h) hT hm)

/-! ### Third powers -/

/-- **The third power of one deviation times another deviation.** -/
theorem cube_mul_le_integral (hh : Admissible K h) (hK : 0 ≤ K) (z z' : ℤ) {T : ℝ} (hT : 0 ≤ T) :
    (box K s).semi T (fun g ↦ (g z - meanHeight K s T z h) ^ 3 *
        (g z' - meanHeight K s T z' h)) h ≤
      3 * Real.sqrt ((box K s).semi T (fun g ↦ (|g z - meanHeight K s T z h| + 1) ^ 4) h) *
        ∫ q in (0 : ℝ)..T, ∑ y ∈ s, Real.sqrt
          (min (meanInfluence K s q (T - q) y z h) (meanInfluence K s q (T - q) y z' h)) := by
  have h1 := semi_cube_mul_le_integral (R := admissibleBox hK s) (fun _ ↦ zero_le_one)
    (tame_admissibleBox hK s z) (tame_admissibleBox hK s z') (unitRaise_admissibleBox hK s z)
    (unitRaise_admissibleBox hK s z') hT ⟨h, hh⟩
  rw [semi_admissibleBox hK s T (fun g ↦ g z) ⟨h, hh⟩,
    semi_admissibleBox hK s T (fun g ↦ g z') ⟨h, hh⟩] at h1
  have h2 := semi_admissibleBox hK s T (fun g ↦ (g z - meanHeight K s T z h) ^ 3 *
    (g z' - meanHeight K s T z' h)) ⟨h, hh⟩
  have h3 := semi_admissibleBox hK s T
    (fun g ↦ (|g z - meanHeight K s T z h| + 1) ^ 4) ⟨h, hh⟩
  have h4 : ∀ q : ℝ, ∑ i : s, (admissibleBox hK s).rate i * Real.sqrt (min
      ((admissibleBox hK s).meanGain q (T - q) (fun g ↦ (g : ℤ → ℝ) z) i ⟨h, hh⟩)
      ((admissibleBox hK s).meanGain q (T - q) (fun g ↦ (g : ℤ → ℝ) z') i ⟨h, hh⟩)) =
      ∑ y ∈ s, Real.sqrt
        (min (meanInfluence K s q (T - q) y z h) (meanInfluence K s q (T - q) y z' h)) := by
    intro q
    refine Eq.trans ?_ (sum_rate_admissibleBox hK s fun y ↦ Real.sqrt
      (min (meanInfluence K s q (T - q) y z h) (meanInfluence K s q (T - q) y z' h)))
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact congrArg (fun r ↦ (admissibleBox hK s).rate i * Real.sqrt r) (congrArg₂ min
      (meanGain_admissibleBox hK s q (T - q) z i ⟨h, hh⟩)
      (meanGain_admissibleBox hK s q (T - q) z' i ⟨h, hh⟩))
  have h5 := intervalIntegral.integral_congr (μ := volume) (a := 0) (b := T) fun q _ ↦ h4 q
  refine h2.symm.trans_le (h1.trans (le_of_eq ?_))
  exact congrArg₂ (fun a b : ℝ ↦ 3 * Real.sqrt a * b) h3 h5

/-- This mean is not negative. -/
theorem cube_mul_nonneg (hh : Admissible K h) (hK : 0 ≤ K) (z z' : ℤ) {T : ℝ} (hT : 0 ≤ T) :
    0 ≤ (box K s).semi T (fun g ↦ (g z - meanHeight K s T z h) ^ 3 *
      (g z' - meanHeight K s T z' h)) h := by
  have h1 := semi_cube_mul_nonneg (R := admissibleBox hK s) (fun _ ↦ zero_le_one)
    (tame_admissibleBox hK s z) (tame_admissibleBox hK s z') (unitRaise_admissibleBox hK s z)
    (unitRaise_admissibleBox hK s z') hT ⟨h, hh⟩
  rw [semi_admissibleBox hK s T (fun g ↦ g z) ⟨h, hh⟩,
    semi_admissibleBox hK s T (fun g ↦ g z') ⟨h, hh⟩] at h1
  exact h1.trans_eq (semi_admissibleBox hK s T (fun g ↦ (g z - meanHeight K s T z h) ^ 3 *
    (g z' - meanHeight K s T z' h)) ⟨h, hh⟩)

/-- **The same with a bound for all times.** -/
theorem cube_mul_le_mul (hh : Admissible K h) (hK : 0 ≤ K) {z z' : ℤ} {T m : ℝ} (hT : 0 ≤ T)
    (hm : ∀ q ∈ Set.Icc 0 T, ∑ y ∈ s, Real.sqrt
      (min (meanInfluence K s q (T - q) y z h) (meanInfluence K s q (T - q) y z' h)) ≤ m) :
    (box K s).semi T (fun g ↦ (g z - meanHeight K s T z h) ^ 3 *
        (g z' - meanHeight K s T z' h)) h ≤
      3 * Real.sqrt ((box K s).semi T (fun g ↦ (|g z - meanHeight K s T z h| + 1) ^ 4) h) *
        (T * m) := by
  refine (cube_mul_le_integral hh hK z z' hT).trans (mul_le_mul_of_nonneg_left (integral_le_mul
    (continuous_finsetSum _ fun _ hy ↦ Real.continuous_sqrt.comp
      (continuous_min_meanInfluence K hy T z z' h)) hT hm) (by positivity))

/-! ### Moments at one place from the difference to another place -/

theorem le_sqrt_self {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : u ≤ Real.sqrt u :=
  (le_abs_self u).trans
    (Real.abs_le_sqrt ((sq u).trans_le (mul_le_of_le_one_right h0 h1)))

/-- **The variance at `z` from the difference of the heights at `z` and `z'`.** -/
theorem moment_two_le (hh : Admissible K h) (hK : 0 ≤ K) {z z' : ℤ} {T c : ℝ} (hT : 0 ≤ T)
    (hc : ∀ q ∈ Set.Icc 0 T, ∑ y ∈ s, Real.sqrt
      (min (meanInfluence K s q (T - q) y z h) (meanInfluence K s q (T - q) y z' h)) ≤ c)
    (a : ℝ) :
    moment K s 2 T z h ≤ (box K s).semi T (fun g ↦ |g z' - g z - a| ^ 2) h + 2 * T * c := by
  have h1 := semi_abs_sq_le (R := box K s) (box_nonneg K s) hT (tame_height K s z)
    (tame_height K s z') a h
  have h2 : covariance K s T z z' h ≤ T * c := by
    refine covariance_le_mul hh hK hT fun q hq ↦
      (Finset.sum_le_sum fun y hy ↦ ?_).trans (hc q hq)
    have h3 := meanInfluence_mem hh hK hq.1 (sub_nonneg.2 hq.2) hy z
    have h4 := meanInfluence_mem hh hK hq.1 (sub_nonneg.2 hq.2) hy z'
    exact le_sqrt_self (le_min h3.1 h4.1) ((min_le_left _ _).trans h3.2)
  have h5 : 2 * covariance K s T z z' h ≤ 2 * T * c := by linarith
  exact h1.trans (add_le_add (le_refl _) h5)

/-- The fourth moment is at most of the order of the square of the time. -/
theorem moment_four_le_sq (hh : Admissible K h) (hK : 0 ≤ K) (s : Finset ℤ) (z : ℤ) {T S : ℝ}
    (hT : 0 ≤ T) (hTS : T ≤ S) (hS : 1 ≤ S) : moment K s 4 T z h ≤ 144 * S ^ 2 := by
  have h1 := semi_abs_height_pow_le hh hK s z hT hTS hS 4
  have e1 : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
  have e2 : Real.sqrt S ^ 4 = S ^ 2 :=
    calc Real.sqrt S ^ 4 = (Real.sqrt S ^ 2) ^ 2 := by ring
      _ = S ^ 2 := by rw [Real.sq_sqrt (zero_le_one.trans hS)]
  rw [e1, e2] at h1
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg S))
  linarith [Real.exp_one_lt_three]

/-- **The fourth moment at `z` from the difference of the heights at `z` and `z'`.** -/
theorem moment_four_le (hh : Admissible K h) (hK : 0 ≤ K) {z z' : ℤ} {T S c : ℝ} (hT : 0 ≤ T)
    (hTS : T ≤ S) (hS : 1 ≤ S)
    (hc : ∀ q ∈ Set.Icc 0 T, ∑ y ∈ s, Real.sqrt
      (min (meanInfluence K s q (T - q) y z h) (meanInfluence K s q (T - q) y z' h)) ≤ c)
    (a : ℝ) :
    moment K s 4 T z h ≤
      16 * (box K s).semi T (fun g ↦ |g z' - g z - a| ^ 4) h + 420 * T * S * c := by
  have hc0 : 0 ≤ c := by
    refine le_trans ?_ (hc 0 ⟨le_rfl, hT⟩)
    exact Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _
  have h1 := semi_abs_pow_four_le (R := box K s) (box_nonneg K s) hT (tame_height K s z)
    (tame_height K s z') a h
  have h2 := cube_mul_le_mul hh hK hT hc
  have h3 : (box K s).semi T (fun g ↦ (|g z - meanHeight K s T z h| + 1) ^ 4) h ≤
      8 * moment K s 4 T z h + 8 :=
    semi_abs_add_one_pow_four_le (R := box K s) (box_nonneg K s) hT (tame_height K s z) _ h
  have h4 := moment_four_le_sq hh hK s z hT hTS hS
  have h5 : Real.sqrt ((box K s).semi T
      (fun g ↦ (|g z - meanHeight K s T z h| + 1) ^ 4) h) ≤ 35 * S := by
    refine Real.sqrt_le_iff.2 ⟨by linarith, h3.trans ?_⟩
    have h6 : 1 ≤ S ^ 2 := one_le_pow₀ hS
    have h7 : (35 * S) ^ 2 = 1225 * S ^ 2 := by ring
    rw [h7]
    linarith
  have h8 : (box K s).semi T (fun g ↦ (g z - meanHeight K s T z h) ^ 3 *
      (g z' - meanHeight K s T z' h)) h ≤ 3 * (35 * S) * (T * c) :=
    h2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h5 (by norm_num))
      (mul_nonneg hT hc0))
  have h9 : 4 * (box K s).semi T (fun g ↦ (g z - meanHeight K s T z h) ^ 3 *
      (g z' - meanHeight K s T z' h)) h ≤ 420 * T * S * c := by linarith
  exact h1.trans (add_le_add (le_refl _) h9)

end KExclusionFlux.KExclusion
