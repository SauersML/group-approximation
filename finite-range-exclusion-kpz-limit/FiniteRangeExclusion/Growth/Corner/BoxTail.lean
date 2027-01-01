/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Corner.BoxMap

/-!
# Corners in a box: masses

* `box_tail`: the mass of the fronts that are high, or low, at a site of the box.
* `corner_mean_one`: the corner is a probability.
* `converges`: the sums in the definition of `J` converge absolutely.
-/

@[expose] public section

set_option autoImplicit false

open scoped ENNReal

namespace FiniteRangeExclusion.Growth

namespace Corner

variable {n : ℕ} {p : ℤ}

/-! ### Upside down -/

/-- All heights change their sign. -/
def negate (h : Height n p) : Height n p where
  val i := -h.val i
  step i := by
    rw [neg_sub_neg, abs_sub_comm]
    exact h.step i
  parity := by
    change Even (-h.val 0 - p)
    have h1 := h.parity
    rw [Int.even_iff] at h1 ⊢
    omega

theorem negate_negate (h : Height n p) : negate (negate h) = h :=
  Height.ext (funext fun i ↦ neg_neg (h.val i))

/-- Turning height functions upside down is a bijection. -/
def negateEquiv (n : ℕ) (p : ℤ) : Height n p ≃ Height n p where
  toFun := negate
  invFun := negate
  left_inv := negate_negate
  right_inv := negate_negate

theorem weight_negate (a b : ℝ) (h : Height n p) :
    weight a b (negate h) = weight (-a) (-b) h := by
  change Real.exp (b * ((-h.val (Fin.last (n + 1)) : ℤ) : ℝ) - a * ((-h.val 0 : ℤ) : ℝ)) =
    Real.exp (-b * h.val (Fin.last (n + 1)) - -a * h.val 0)
  congr 1
  push_cast
  ring

theorem slice_neg (n : ℕ) (a b : ℝ) (y : Fin (n + 2)) : slice n (-a) (-b) y = slice n a b y := by
  rw [slice, slice, Real.cosh_neg, Real.cosh_neg]

theorem high_mass (n : ℕ) (p : ℤ) (a b M : ℝ) (y : Fin (n + 2)) (hab : b < a) :
    (∑' h : Height n p, if M ≤ (h.val y : ℝ) then ENNReal.ofReal (weight a b h) else 0) ≤
      ENNReal.ofReal ((1 + 1 / (2 * (a - b))) * Real.exp (-(a - b) * M) * slice n a b y) := by
  rw [← tsum_subtype_if (fun h : Height n p ↦ M ≤ (h.val y : ℝ)) fun h ↦
    ENNReal.ofReal (weight a b h)]
  exact tail_mass n p a b M y hab

theorem low_mass (n : ℕ) (p : ℤ) (a b M : ℝ) (y : Fin (n + 2)) (hab : a < b) :
    (∑' h : Height n p, if (h.val y : ℝ) ≤ M then ENNReal.ofReal (weight a b h) else 0) ≤
      ENNReal.ofReal ((1 + 1 / (2 * (b - a))) * Real.exp ((b - a) * M) * slice n a b y) := by
  have h1 := high_mass n p (-a) (-b) (-M) y (neg_lt_neg hab)
  rw [slice_neg, neg_sub_neg, neg_mul_neg] at h1
  refine le_of_eq_of_le ?_ h1
  rw [← (negateEquiv n p).tsum_eq]
  refine tsum_congr fun h ↦ ?_
  change (if ((-h.val y : ℤ) : ℝ) ≤ M then ENNReal.ofReal (weight a b (negate h)) else 0) = _
  rw [weight_negate]
  refine if_congr ?_ rfl rfl
  rw [Int.cast_neg]
  exact neg_le

/-! ### From the box to its sites -/

theorem weight_pos (a b : ℝ) (h : Height n p) : 0 < weight a b h :=
  Real.exp_pos _

theorem boxWeight_nonneg (N : ℕ) (a b : ℝ) (h : Front) : 0 ≤ boxWeight N a b h := by
  have ha := Real.cosh_pos a
  have hb := Real.cosh_pos b
  rw [boxWeight]
  split_ifs
  · positivity
  · exact le_rfl

theorem boxMass_if (L : ℕ) (a b : ℝ) (P : ℤ → Prop) [DecidablePred P] {y : ℤ}
    (h1 : -((L : ℤ) + 1) ≤ y) (h2 : y ≤ (L : ℤ) + 1) :
    boxMass (L + 1) a b (fun h ↦ if P (h y) then 1 else 0) =
      (∑' g : Height (2 * L + 1) ((L : ℤ) + 1), if P (g.val (site L y)) then
        ENNReal.ofReal (weight a b g) else 0) *
          ENNReal.ofReal (slice (2 * L + 1) a b (site L 0))⁻¹ := by
  rw [boxMass_eq, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun g ↦ ?_
  rw [toFront_inside g h1 h2]
  by_cases h : P (g.val (site L y))
  · rw [if_pos h, if_pos h, mul_one, div_eq_mul_inv, ENNReal.ofReal_mul (weight_pos a b g).le]
  · rw [if_neg h, if_neg h, mul_zero, ENNReal.ofReal_zero, zero_mul]

theorem slice_site_le (L : ℕ) (a b : ℝ) {y : ℤ} (h1 : -((L : ℤ) + 1) ≤ y) (h2 : y ≤ (L : ℤ) + 1) :
    slice (2 * L + 1) a b (site L y) * (slice (2 * L + 1) a b (site L 0))⁻¹ ≤
      Real.exp (|(y : ℝ)| * (a ^ 2 + b ^ 2) / 2) := by
  have h3 : ((site L y : ℕ) : ℤ) = y + ((L : ℤ) + 1) := by rw [site_val, clamp_inside h1 h2]
  have h4 : ((site L y : ℕ) : ℝ) = (y : ℝ) + ((L : ℝ) + 1) := by exact_mod_cast h3
  have h5 : ((site L 0 : ℕ) : ℝ) = (L : ℝ) + 1 := by
    rw [site_zero]
    push_cast
    ring
  have h6 : |((site L y : ℕ) : ℝ) - ((site L 0 : ℕ) : ℝ)| ≤ |(y : ℝ)| := by
    rw [h4, h5, add_sub_cancel_right]
  have h7 := slice_le (2 * L + 1) a b |(y : ℝ)| (site L 0) (site L y) h6
  have h8 := slice_pos a b (site L 0)
  rw [← div_eq_mul_inv, div_le_iff₀ h8]
  exact h7

/-- A bound for the mass at one site gives one for the box. -/
theorem box_of_sites (L : ℕ) (a b K : ℝ) (hK : 0 ≤ K) (P : ℤ → Prop) [DecidablePred P] {y : ℤ}
    (h1 : -((L : ℤ) + 1) ≤ y) (h2 : y ≤ (L : ℤ) + 1)
    (h : (∑' g : Height (2 * L + 1) ((L : ℤ) + 1), if P (g.val (site L y)) then
      ENNReal.ofReal (weight a b g) else 0) ≤
        ENNReal.ofReal (K * slice (2 * L + 1) a b (site L y))) :
    boxMass (L + 1) a b (fun h ↦ if P (h y) then 1 else 0) ≤
      ENNReal.ofReal (K * Real.exp (|(y : ℝ)| * (a ^ 2 + b ^ 2) / 2)) := by
  have h3 := (slice_pos a b (site L y)).le
  rw [boxMass_if L a b P h1 h2]
  calc (∑' g : Height (2 * L + 1) ((L : ℤ) + 1), if P (g.val (site L y)) then
        ENNReal.ofReal (weight a b g) else 0) *
          ENNReal.ofReal (slice (2 * L + 1) a b (site L 0))⁻¹ ≤
        ENNReal.ofReal (K * slice (2 * L + 1) a b (site L y)) *
          ENNReal.ofReal (slice (2 * L + 1) a b (site L 0))⁻¹ := by gcongr
    _ = ENNReal.ofReal (K * (slice (2 * L + 1) a b (site L y) *
          (slice (2 * L + 1) a b (site L 0))⁻¹)) := by
        rw [← ENNReal.ofReal_mul (mul_nonneg hK h3), mul_assoc]
    _ ≤ ENNReal.ofReal (K * Real.exp (|(y : ℝ)| * (a ^ 2 + b ^ 2) / 2)) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (slice_site_le L a b h1 h2) hK)

theorem box_tail : BoxTail := by
  intro N a b M y hN hy
  obtain ⟨L, rfl⟩ : ∃ L, N = L + 1 := ⟨N - 1, by omega⟩
  have hy' := abs_le.1 hy
  push_cast at hy'
  constructor
  · intro hab
    have hθ : 0 < a - b := sub_pos.2 hab
    exact box_of_sites L a b _ (by positivity) (fun q ↦ M ≤ (q : ℝ)) hy'.1 hy'.2
      (high_mass _ _ a b M _ hab)
  · intro hab
    have hθ : 0 < b - a := sub_pos.2 hab
    exact box_of_sites L a b _ (by positivity) (fun q ↦ (q : ℝ) ≤ M) hy'.1 hy'.2
      (low_mass _ _ a b M _ hab)

/-! ### From masses to sums of real numbers -/

theorem summable_of_mass {X : Type*} {f : X → ℝ} (h0 : ∀ x, 0 ≤ f x)
    (h : ∑' x, ENNReal.ofReal (f x) ≠ ∞) : Summable f := by
  have h1 : Summable fun x ↦ (ENNReal.ofReal (f x)).toReal := ENNReal.summable_toReal h
  have e : (fun x ↦ (ENNReal.ofReal (f x)).toReal) = f :=
    funext fun x ↦ ENNReal.toReal_ofReal (h0 x)
  rwa [e] at h1

theorem hasSum_of_mass {X : Type*} {f : X → ℝ} (h0 : ∀ x, 0 ≤ f x) {r : ℝ} (hr : 0 ≤ r)
    (h : ∑' x, ENNReal.ofReal (f x) = ENNReal.ofReal r) : HasSum f r := by
  have h1 : Summable f := summable_of_mass h0 (by rw [h]; exact ENNReal.ofReal_ne_top)
  have h2 : ENNReal.ofReal (∑' x, f x) = ENNReal.ofReal r := by
    rw [ENNReal.ofReal_tsum_of_nonneg h0 h1, h]
  have h3 := (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg h0) hr).1 h2
  rw [← h3]
  exact h1.hasSum

theorem corner_mean_one : CornerMeanOne := by
  intro N a b hN
  obtain ⟨L, rfl⟩ : ∃ L, N = L + 1 := ⟨N - 1, by omega⟩
  have pos := slice_pos a b (site L 0)
  have par : Even ((0 : ℤ) - ((L : ℤ) + 1) - ((site L 0 : ℕ) : ℤ)) := by
    rw [site_zero, Int.even_iff]
    omega
  have m1 : (∑' g : Height (2 * L + 1) ((L : ℤ) + 1), if g.val (site L 0) = 0 then
      ENNReal.ofReal (weight a b g) else 0) =
        ENNReal.ofReal (slice (2 * L + 1) a b (site L 0)) := by
    rw [← tsum_subtype_if (fun g : Height (2 * L + 1) ((L : ℤ) + 1) ↦ g.val (site L 0) = 0) fun g ↦
      ENNReal.ofReal (weight a b g), slice_mass _ _ 0 a b _ par, Int.cast_zero, mul_zero,
      Real.exp_zero, one_mul]
  have m2 := boxMass_if L a b (fun q ↦ q = 0) (y := 0) (by omega) (by omega)
  rw [m1, ← ENNReal.ofReal_mul pos.le, mul_inv_cancel₀ pos.ne'] at m2
  refine hasSum_of_mass (fun h ↦ ?_) zero_le_one ?_
  · split_ifs
    · exact boxWeight_nonneg _ a b h
    · exact le_rfl
  · rw [← m2, boxMass]
    refine tsum_congr fun h ↦ ?_
    by_cases h0 : h 0 = 0
    · rw [if_pos h0, if_pos h0, mul_one]
    · rw [if_neg h0, if_neg h0, mul_zero]

/-! ### Absolute convergence -/

/-- The sum of `exp (-|q| / 2)` over the integers `q` of one parity is finite. -/
theorem tsum_abs_ne_top (c : ℤ) :
    (∑' q : ℤ, if Even (q - c) then ENNReal.ofReal (Real.exp (-(|(q : ℝ)| / 2))) else 0) ≠ ∞ := by
  have h1 := tsum_parity_le (θ := 1 / 2) (by norm_num) 0 c
  have h2 := tsum_parity_le (θ := 1 / 2) (by norm_num) 0 (-c)
  rw [← (Equiv.neg ℤ).tsum_eq] at h2
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2
    ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1, ne_top_of_le_ne_top ENNReal.ofReal_ne_top h2⟩) ?_
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun q ↦ ?_
  by_cases hq : Even (q - c)
  · rw [if_pos hq]
    rcases le_total (0 : ℝ) q with h | h
    · rw [if_pos ⟨h, hq⟩, abs_of_nonneg h]
      refine le_trans (le_of_eq ?_) le_self_add
      congr 2
      ring
    · have h3 : (0 : ℝ) ≤ ((Equiv.neg ℤ q : ℤ) : ℝ) ∧ Even (Equiv.neg ℤ q - -c) := by
        rw [Equiv.neg_apply]
        constructor
        · push_cast
          linarith
        · rw [Int.even_iff] at hq ⊢
          omega
      rw [if_pos h3, abs_of_nonpos h, Equiv.neg_apply]
      refine le_trans (le_of_eq ?_) le_add_self
      congr 2
      push_cast
      ring
  · rw [if_neg hq]
    simp

/-- `exp (-|height at 0|)` has a finite mass, for slopes that are not too large. -/
theorem boxMass_exp_ne_top (L : ℕ) (a b : ℝ) (hab : |a - b| ≤ 1 / 2) :
    boxMass (L + 1) a b (fun h ↦ Real.exp (-|(h 0 : ℝ)|)) ≠ ∞ := by
  have pos := slice_pos a b (site L 0)
  refine ne_top_of_le_ne_top (tsum_abs_ne_top ((L : ℤ) + 1 + ((site L 0 : ℕ) : ℤ))) ?_
  rw [boxMass_eq, tsum_slices _ (site L 0)]
  refine ENNReal.tsum_le_tsum fun q ↦ ?_
  have par : q - ((L : ℤ) + 1) - ((site L 0 : ℕ) : ℤ) =
      q - ((L : ℤ) + 1 + ((site L 0 : ℕ) : ℤ)) := by
    ring
  by_cases hq : Even (q - ((L : ℤ) + 1 + ((site L 0 : ℕ) : ℤ)))
  · have e : ∀ h : {h : Height (2 * L + 1) ((L : ℤ) + 1) // h.val (site L 0) = q},
        ENNReal.ofReal (weight a b h.1 / slice (2 * L + 1) a b (site L 0) *
          Real.exp (-|(toFront L h.1 0 : ℝ)|)) = ENNReal.ofReal (weight a b h.1) *
            ENNReal.ofReal ((slice (2 * L + 1) a b (site L 0))⁻¹ * Real.exp (-|(q : ℝ)|)) := by
      intro h
      rw [toFront_inside h.1 (by omega) (by omega), h.2,
        ← ENNReal.ofReal_mul (weight_pos a b h.1).le, div_eq_mul_inv, mul_assoc]
    rw [if_pos hq, tsum_congr e, ENNReal.tsum_mul_right,
      slice_mass _ _ q a b _ (by rw [par]; exact hq),
      ← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le pos.le)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e1 : Real.exp (-(a - b) * q) * slice (2 * L + 1) a b (site L 0) *
        ((slice (2 * L + 1) a b (site L 0))⁻¹ * Real.exp (-|(q : ℝ)|)) =
        Real.exp (-(a - b) * q + -|(q : ℝ)|) := by
      rw [Real.exp_add, mul_assoc, mul_inv_cancel_left₀ pos.ne']
    rw [e1]
    refine Real.exp_le_exp.2 ?_
    have h1 : -(a - b) * q ≤ |a - b| * |(q : ℝ)| := by
      rw [← abs_mul, neg_mul]
      exact neg_le_abs _
    have h2 := mul_le_mul_of_nonneg_right hab (abs_nonneg (q : ℝ))
    linarith
  · rw [if_neg hq]
    refine le_of_eq (ENNReal.tsum_eq_zero.2 fun h ↦ absurd ?_ hq)
    have h1 := h.1.parity_at (site L 0)
    rwa [h.2, par] at h1

theorem rising_abs_sub_le {D : ℝ} {F : Front → ℝ} (hF : Rising D F) (h : Front) :
    |F h - isUp h| ≤ D * Real.exp (-|(h 0 : ℝ)|) := by
  by_cases h0 : 0 ≤ h 0
  · have h1 : (0 : ℝ) ≤ h 0 := by exact_mod_cast h0
    rw [isUp, if_pos h0, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (hF.le_one h)),
      abs_of_nonneg h1]
    exact hF.high h
  · have h1 : (h 0 : ℝ) ≤ 0 := by exact_mod_cast (not_le.1 h0).le
    rw [isUp, if_neg h0, sub_zero, abs_of_nonneg (hF.nonneg h), abs_of_nonpos h1, neg_neg]
    exact hF.low h

/-- The box of size `0` against the box of size `1`. -/
theorem boxWeight_zero_le (a b : ℝ) (h : Front) : boxWeight 0 a b h ≤
    Real.exp (|a| + |b|) * ((2 * Real.cosh a) ^ 1 * (2 * Real.cosh b) ^ 1) *
      boxWeight 1 a b h := by
  have ha := Real.cosh_pos a
  have hb := Real.cosh_pos b
  by_cases ht : Tidy 0 h
  · have ht1 : Tidy 1 h := fun x hx ↦ ht x (by push_cast at hx ⊢; omega)
    have h1 : h (((1 : ℕ) : ℤ)) = h 0 + 1 ∨ h (((1 : ℕ) : ℤ)) = h 0 - 1 := h.step 0
    have h2 : h (-((1 : ℕ) : ℤ)) = h 0 + 1 ∨ h (-((1 : ℕ) : ℤ)) = h 0 - 1 := h.step_left 0
    have h3 : b * (h 0 : ℝ) ≤ |b| + b * h (((1 : ℕ) : ℤ)) := by
      have p1 := le_abs_self b
      have p2 := neg_le_abs b
      rcases h1 with e | e <;> rw [e] <;> push_cast <;> linarith
    have h4 : -(a * (h 0 : ℝ)) ≤ |a| - a * h (-((1 : ℕ) : ℤ)) := by
      have p1 := le_abs_self a
      have p2 := neg_le_abs a
      rcases h2 with e | e <;> rw [e] <;> push_cast <;> linarith
    have e0 : boxWeight 0 a b h = Real.exp (b * h 0 - a * h 0) := by
      rw [boxWeight, if_pos ht, pow_zero, pow_zero, mul_one, div_one, Nat.cast_zero, neg_zero]
    have e1 : Real.exp (|a| + |b|) * ((2 * Real.cosh a) ^ 1 * (2 * Real.cosh b) ^ 1) *
        boxWeight 1 a b h = Real.exp (|a| + |b| + (b * h (((1 : ℕ) : ℤ)) -
          a * h (-((1 : ℕ) : ℤ)))) := by
      rw [boxWeight, if_pos ht1, Real.exp_add (|a| + |b|), mul_assoc, mul_div_cancel₀]
      positivity
    rw [e0, e1]
    exact Real.exp_le_exp.2 (by linarith)
  · have e0 : boxWeight 0 a b h = 0 := by rw [boxWeight, if_neg ht]
    rw [e0]
    exact mul_nonneg (by positivity) (boxWeight_nonneg 1 a b h)

theorem converges : Converges := by
  intro N a b D F hab hF
  have key : ∀ L : ℕ, Summable fun h ↦ boxWeight (L + 1) a b h * |F h - isUp h| := by
    intro L
    have h1 : Summable fun h : Front ↦ boxWeight (L + 1) a b h * Real.exp (-|(h 0 : ℝ)|) :=
      summable_of_mass (fun h ↦ mul_nonneg (boxWeight_nonneg _ a b h) (Real.exp_pos _).le)
        (boxMass_exp_ne_top L a b hab)
    refine Summable.of_nonneg_of_le
      (fun h ↦ mul_nonneg (boxWeight_nonneg _ a b h) (abs_nonneg _)) (fun h ↦ ?_) (h1.mul_left D)
    calc boxWeight (L + 1) a b h * |F h - isUp h| ≤
          boxWeight (L + 1) a b h * (D * Real.exp (-|(h 0 : ℝ)|)) :=
          mul_le_mul_of_nonneg_left (rising_abs_sub_le hF h) (boxWeight_nonneg _ a b h)
      _ = D * (boxWeight (L + 1) a b h * Real.exp (-|(h 0 : ℝ)|)) := by ring
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · refine Summable.of_nonneg_of_le (fun h ↦ mul_nonneg (boxWeight_nonneg _ a b h) (abs_nonneg _))
      (fun h ↦ ?_) ((key 0).mul_left
        (Real.exp (|a| + |b|) * ((2 * Real.cosh a) ^ 1 * (2 * Real.cosh b) ^ 1)))
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (boxWeight_zero_le a b h) (abs_nonneg _)
  · obtain ⟨L, rfl⟩ : ∃ L, N = L + 1 := ⟨N - 1, by omega⟩
    exact key L

end Corner

end FiniteRangeExclusion.Growth
