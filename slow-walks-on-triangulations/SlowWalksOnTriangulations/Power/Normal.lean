/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SlowWalksOnTriangulations.Power.Levels

/-!
# Mean values on all scales

For large `K` the functions `psi K θ k` have the mean value 1 and second moments of the order
`K ^ k`, and the mean number of leaves counted at the scale `K ^ (k + 1)` is at least
`K ^ (k + 1) / 10`. These statements are proved together, by induction on `k` (`level`): the
exponential moments up to the scale `k` need the lower bounds for the scales before it, and they give
the second moment, which in turn gives the lower bound for the scale `k`.

The numbers of leaves are counted through the sums `lsum` of `exp (-a * path / R)` over all leaves,
whose mean values satisfy a linear equation (`av_lsum`).
-/

@[expose] public section

set_option autoImplicit false

namespace SlowWalksOnTriangulations.Power

open Finset Real
open scoped BinaryTree ENNReal

section Tools

theorem exp_neg_add_le {x : ℝ} (hx : 0 ≤ x) : exp (-x) + x ≤ 1 + x ^ 2 / 2 := by
  have h1 := mul_le_mul_of_nonneg_left (quadratic_le_exp_of_nonneg hx) (exp_pos (-x)).le
  have h2 : exp (-x) * exp x = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  have h3 : 0 < 1 + x + x ^ 2 / 2 := by positivity
  have h4 : 1 ≤ (1 + x ^ 2 / 2 - x) * (1 + x + x ^ 2 / 2) := by
    have e : (1 + x ^ 2 / 2 - x) * (1 + x + x ^ 2 / 2) = 1 + (x ^ 2) ^ 2 / 4 := by ring
    rw [e]
    linarith [sq_nonneg (x ^ 2)]
  rw [h2] at h1
  linarith [le_of_mul_le_mul_right (h1.trans h4) h3]

theorem sq_le_exp {x : ℝ} (hx : 0 ≤ x) : x ^ 2 ≤ 2 * (exp x - 1) := by
  linarith [quadratic_le_exp_of_nonneg hx]

theorem sq_mix_le {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (a b : ℝ) :
    ((1 - θ) * a + θ * b) ^ 2 ≤ (1 - θ) * a ^ 2 + θ * b ^ 2 := by
  have h2 := mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h1)) (sq_nonneg (a - b))
  have e : (1 - θ) * a ^ 2 + θ * b ^ 2 - ((1 - θ) * a + θ * b) ^ 2 =
      θ * (1 - θ) * (a - b) ^ 2 := by ring
  linarith

theorem exp_neg_three_le : exp (-3) ≤ 1 / 16 := by
  have h1 : exp 3 = exp 1 ^ 3 := by
    rw [← exp_nat_mul]
    norm_num
  have h2 : (16 : ℝ) ≤ exp 3 := by
    rw [h1]
    refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 3)
    norm_num
  rw [exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num) h2

theorem path_nonneg {ψ : BinaryTree Unit → ℝ} (hψ : ∀ t, 0 ≤ ψ t) (t : BinaryTree Unit) :
    ∀ h, 0 ≤ path ψ t h := by
  induction t using BinaryTree.unitRecOn with
  | base => intro h; exact (path_nil ψ h).ge
  | ind x y ihx ihy =>
    intro h
    by_cases hh : h ≤ x.numNodes
    · rw [path_left ψ x y hh]
      exact add_nonneg (hψ y) (ihx h)
    · obtain ⟨k, rfl⟩ : ∃ k, h = x.numNodes + 1 + k := ⟨h - (x.numNodes + 1), by omega⟩
      rw [path_right]
      exact add_nonneg (hψ x) (ihy k)

end Tools

section LeafSums

variable (a R : ℝ) (ψ : BinaryTree Unit → ℝ)

/-- The sum of `exp (-a * path / R)` over the leaves. -/
noncomputable def lsum (t : BinaryTree Unit) : ℝ :=
  ∑ h ∈ range (t.numNodes + 1), exp (-(a * path ψ t h / R))

theorem lsum_nonneg (t : BinaryTree Unit) : 0 ≤ lsum a R ψ t :=
  sum_nonneg fun _ _ => (exp_pos _).le

theorem lsum_nil : lsum a R ψ .nil = 1 := by
  rw [lsum, show (BinaryTree.nil : BinaryTree Unit).numNodes = 0 from rfl, zero_add, sum_range_one,
    path_nil, mul_zero, zero_div, neg_zero, exp_zero]

theorem lsum_node (x y : BinaryTree Unit) :
    lsum a R ψ (x △ y) =
      lsum a R ψ x * exp (-(a * ψ y / R)) + exp (-(a * ψ x / R)) * lsum a R ψ y := by
  rw [lsum, lsum, lsum, sum_leaves, sum_mul, mul_sum]
  congr 1
  · refine sum_congr rfl fun h hh => ?_
    rw [mem_range] at hh
    rw [path_left ψ x y (h := h) (by omega), ← exp_add]
    congr 1
    ring
  · refine sum_congr rfl fun h _ => ?_
    rw [path_right, ← exp_add]
    congr 1
    ring

/-- **The equation for the mean value of a leaf sum.** -/
theorem av_lsum : av (lsum a R ψ) =
    2⁻¹ + av (fun t => exp (-(a * ψ t / R))) * av (lsum a R ψ) := by
  have h3 : ∀ x y : BinaryTree Unit, ENNReal.ofReal (lsum a R ψ (x △ y)) =
      ENNReal.ofReal (lsum a R ψ x) * ENNReal.ofReal (exp (-(a * ψ y / R))) +
        ENNReal.ofReal (exp (-(a * ψ x / R))) * ENNReal.ofReal (lsum a R ψ y) := by
    intro x y
    rw [lsum_node, ENNReal.ofReal_add (mul_nonneg (lsum_nonneg a R ψ x) (exp_pos _).le)
      (mul_nonneg (exp_pos _).le (lsum_nonneg a R ψ y)), ENNReal.ofReal_mul (lsum_nonneg a R ψ x),
      ENNReal.ofReal_mul (exp_pos _).le]
  have h4 : (mean fun x => mean fun y => ENNReal.ofReal (lsum a R ψ (x △ y))) =
      av (lsum a R ψ) * av (fun t => exp (-(a * ψ t / R))) +
        av (fun t => exp (-(a * ψ t / R))) * av (lsum a R ψ) := by
    rw [mean_congr fun x => (mean_congr (h3 x)).trans (mean_add _ _), mean_add, mean_prod,
      mean_prod]
    rfl
  calc av (lsum a R ψ) = 2⁻¹ * ENNReal.ofReal (lsum a R ψ .nil) +
        2⁻¹ * mean fun x => mean fun y => ENNReal.ofReal (lsum a R ψ (x △ y)) := mean_eq _
    _ = 2⁻¹ + (2⁻¹ + 2⁻¹) * (av (fun t => exp (-(a * ψ t / R))) * av (lsum a R ψ)) := by
        rw [h4, lsum_nil, ENNReal.ofReal_one, mul_one]
        ring
    _ = _ := by rw [ENNReal.inv_two_add_inv_two, one_mul]

variable {R ψ}

/-- The upper bound for the leaf sum with `a = 1`. -/
theorem av_lsum_one_le (hR : 1 ≤ R)
    (hdec : av (fun t => exp (-(ψ t / R))) ≤ ENNReal.ofReal (1 - R⁻¹ / 2)) :
    av (lsum 1 R ψ) ≤ ENNReal.ofReal R := by
  have hR0 : 0 < R := by linarith
  have hi : R⁻¹ * R = 1 := inv_mul_cancel₀ hR0.ne'
  have hi1 : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR
  refine av_le_of_avTo fun L => ?_
  induction L with
  | zero =>
    refine avTo_zero_le ?_
    rw [lsum_nil]
    linarith
  | succ L ih =>
    refine avTo_succ_le_linear (u := fun t => exp (-(1 * ψ t / R))) (v := 1 - R⁻¹ / 2)
      (lsum_nonneg 1 R ψ) (fun _ => (exp_pos _).le) (by linarith) hR0.le
      (fun x y => (lsum_node 1 R ψ x y).le) ?_ ?_ ih
    · simp only [one_mul]
      exact (avTo_le_av L _).trans hdec
    · rw [lsum_nil]
      linarith

/-- The lower bound for the leaf sum with `a = 2`. -/
theorem le_av_lsum_two (hR : 1 ≤ R) (hψ : ∀ t, 0 ≤ ψ t) (hone : av ψ = 1) :
    ENNReal.ofReal (R / 4) ≤ av (lsum 2 R ψ) := by
  have hR0 : 0 < R := by linarith
  have hx : 0 ≤ 2 / R := by positivity
  have h1 : 1 ≤ av (fun t => exp (-(2 * ψ t / R))) + ENNReal.ofReal (2 / R) := by
    calc (1 : ℝ≥0∞) = av (fun _ => 1) := by rw [av_const, ENNReal.ofReal_one]
      _ ≤ av (fun t => exp (-(2 * ψ t / R)) + 2 / R * ψ t) := av_mono fun t => by
          have h2 := add_one_le_exp (-(2 * ψ t / R))
          have h3 : 2 / R * ψ t = 2 * ψ t / R := by ring
          rw [h3]
          linarith
      _ = _ := by
          rw [av_add (fun _ => (exp_pos _).le) (fun t => mul_nonneg hx (hψ t)), av_const_mul hx,
            hone, mul_one]
  have h2 := av_lsum 2 R ψ
  generalize av (lsum 2 R ψ) = p at h2 ⊢
  generalize av (fun t => exp (-(2 * ψ t / R))) = Q at h1 h2
  by_cases hp : p = ⊤
  · rw [hp]
    exact le_top
  · have h3 : p + 2⁻¹ ≤ p + ENNReal.ofReal (2 / R) * p := by
      calc p + 2⁻¹ = 1 * p + 2⁻¹ := by rw [one_mul]
        _ ≤ (Q + ENNReal.ofReal (2 / R)) * p + 2⁻¹ := add_le_add (mul_le_mul' h1 le_rfl) le_rfl
        _ = (2⁻¹ + Q * p) + ENNReal.ofReal (2 / R) * p := by ring
        _ = p + ENNReal.ofReal (2 / R) * p := by rw [← h2]
    have h4 := (ENNReal.add_le_add_iff_left hp).1 h3
    rw [← ENNReal.ofReal_toReal hp, inv_two_eq, ← ENNReal.ofReal_mul hx,
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg hx ENNReal.toReal_nonneg)] at h4
    refine ENNReal.ofReal_le_of_le_toReal ?_
    have h5 := mul_le_mul_of_nonneg_right h4 hR0.le
    have h6 : 2 / R * p.toReal * R = 2 * p.toReal * (R / R) := by ring
    rw [h6, div_self hR0.ne'] at h5
    linarith

/-- The counted leaves and the leaf sums, at every tree. -/
theorem lsum_two_le (hR : 0 < R) (hψ : ∀ t, 0 ≤ ψ t) (t : BinaryTree Unit) :
    exp (-(2 * (ψ .nil / R))) * lsum 2 R ψ t ≤ count R ψ t + exp (-3) * lsum 1 R ψ t := by
  rw [lsum, lsum, count, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun h _ => ?_
  have h1 := path_nonneg hψ t h
  have h2 : 0 ≤ (path ψ t h + ψ .nil) / R := div_nonneg (add_nonneg h1 (hψ _)) hR.le
  have h3 : kern ((path ψ t h + ψ .nil) / R) ≤ kern (height ψ t h / R) := by
    refine kern_anti (div_le_div_of_nonneg_right ?_ hR.le)
    rw [height]
    linarith [hψ t]
  have h4 := exp_sub_le_kern h2
  have h5 : exp (-(2 * ((path ψ t h + ψ .nil) / R))) =
      exp (-(2 * (ψ .nil / R))) * exp (-(2 * path ψ t h / R)) := by
    rw [← exp_add]
    congr 1
    ring
  have h6 : exp (-((path ψ t h + ψ .nil) / R)) ≤ exp (-(1 * path ψ t h / R)) := by
    refine exp_le_exp.2 (neg_le_neg (div_le_div_of_nonneg_right ?_ hR.le))
    linarith [hψ .nil]
  have h7 := mul_le_mul_of_nonneg_left h6 (exp_pos (-3)).le
  rw [← h5]
  linarith

/-- **The mean number of counted leaves is at least `R / 10`.** -/
theorem le_avCount (hR : 20 ≤ R) (hψ : ∀ t, 0 ≤ ψ t) (hone : av ψ = 1) (hnil : ψ .nil ≤ 1)
    (hdec : av (fun t => exp (-(ψ t / R))) ≤ ENNReal.ofReal (1 - R⁻¹ / 2))
    (hfin : av (count R ψ) ≠ ⊤) : 1 / 10 * R ≤ avCount R ψ := by
  have hR0 : 0 < R := by linarith
  have h0 : 0 ≤ avCount R ψ := ENNReal.toReal_nonneg
  have h1 : ENNReal.ofReal (exp (-(2 * (ψ .nil / R))) * (R / 4)) ≤
      ENNReal.ofReal (avCount R ψ + exp (-3) * R) := by
    calc ENNReal.ofReal (exp (-(2 * (ψ .nil / R))) * (R / 4))
        ≤ ENNReal.ofReal (exp (-(2 * (ψ .nil / R)))) * av (lsum 2 R ψ) := by
          rw [ENNReal.ofReal_mul (exp_pos _).le]
          exact mul_le_mul' le_rfl (le_av_lsum_two (by linarith) hψ hone)
      _ = av (fun t => exp (-(2 * (ψ .nil / R))) * lsum 2 R ψ t) :=
          (av_const_mul (exp_pos _).le _).symm
      _ ≤ av (fun t => count R ψ t + exp (-3) * lsum 1 R ψ t) := av_mono (lsum_two_le hR0 hψ)
      _ = av (count R ψ) + ENNReal.ofReal (exp (-3)) * av (lsum 1 R ψ) := by
          rw [av_add (count_nonneg R ψ)
            (fun t => mul_nonneg (exp_pos _).le (lsum_nonneg 1 R ψ t)),
            av_const_mul (exp_pos _).le]
      _ ≤ ENNReal.ofReal (avCount R ψ) + ENNReal.ofReal (exp (-3)) * ENNReal.ofReal R :=
          add_le_add (ENNReal.ofReal_toReal hfin).ge
            (mul_le_mul' le_rfl (av_lsum_one_le (by linarith) hdec))
      _ = ENNReal.ofReal (avCount R ψ + exp (-3) * R) := by
          rw [← ENNReal.ofReal_mul (exp_pos _).le,
            ← ENNReal.ofReal_add h0 (mul_nonneg (exp_pos _).le hR0.le)]
  rw [ENNReal.ofReal_le_ofReal_iff (add_nonneg h0 (mul_nonneg (exp_pos _).le hR0.le))] at h1
  have h2 : ψ .nil / R ≤ 1 / 20 := by
    rw [div_le_iff₀ hR0]
    linarith
  have h3 : 9 / 10 ≤ exp (-(2 * (ψ .nil / R))) := by
    linarith [add_one_le_exp (-(2 * (ψ .nil / R)))]
  have h4 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ R / 4 by linarith)
  have h5 := mul_le_mul_of_nonneg_right exp_neg_three_le hR0.le
  linarith

end LeafSums

section MassMoments

variable {K θ l : ℝ} {n : ℕ}

/-- **The first two moments of a mass,** with the exponential functions of all later scales. -/
theorem up_mass_le (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (hK : 12 ≤ K) (hl : 0 < l) (hl1 : l ≤ 1 / 64)
    (hA : exp 3 * K ^ 2 ≤ exp (l * (1 / 10) * K / 2))
    (hlow : ∀ i, i + 1 < n → 1 / 10 * K ^ (i + 1) ≤ nor K θ i)
    (hdec : ∀ i < n, av (fun t => exp (-(pot K θ i t))) ≤
      ENNReal.ofReal (1 - K⁻¹ ^ (i + 1) / 2)) {i : ℕ} (hi : i < n) :
    av (fun t => up (ex l K θ) n (i + 1) t * mass K θ i t) ≤
        ENNReal.ofReal (192 * K ^ (i + 1)) ∧
      av (fun t => up (ex l K θ) n (i + 1) t * mass K θ i t ^ 2) ≤
        ENNReal.ofReal (384 / l * (K ^ (i + 1)) ^ 3) := by
  have hm := moments h0 h1 hK (by norm_num) hl hl1 hA hlow hdec hi.le
  have he : ∀ i t, 0 ≤ ex l K θ i t := ex_nonneg hl.le
  have hr : 0 < K ^ (i + 1) := pow_pos (by linarith) _
  have key : ∀ t, up (ex l K θ) n (i + 1) t * (exp (ex l K θ i t) - 1) ≤
      up (ex l K θ) n i t - 1 := by
    intro t
    have h2 := one_le_up (n := n) he (i + 1) t
    rw [up_eq hi t]
    linarith
  rw [inv_pow] at hm
  have hmass : ∀ t, mass K θ i t = (K ^ (i + 1)) ^ 2 / l * ex l K θ i t := by
    intro t
    have e : (K ^ (i + 1)) ^ 2 / l * ex l K θ i t =
        (K ^ (i + 1)) ^ 2 / (K ^ (i + 1)) ^ 2 * (l / l) * mass K θ i t := by
      rw [ex]
      ring
    rw [e, div_self (pow_ne_zero 2 hr.ne'), div_self hl.ne', one_mul, one_mul]
  generalize K ^ (i + 1) = r at hr hm hmass ⊢
  have hrr : r * r⁻¹ = 1 := mul_inv_cancel₀ hr.ne'
  have hll : l * l⁻¹ = 1 := mul_inv_cancel₀ hl.ne'
  constructor
  · have e : r ^ 2 / l * (192 * l * r⁻¹) = 192 * r := by
      linear_combination 192 * r * hll + 192 * r * l * l⁻¹ * hrr
    rw [← e]
    refine av_le_mul (div_nonneg (sq_nonneg r) hl.le) (fun t => ?_) hm
    have h2 := mul_le_mul_of_nonneg_left (add_one_le_exp (ex l K θ i t))
      (up_pos (e := ex l K θ) (n := n) (i + 1) t).le
    have h3 : up (ex l K θ) n (i + 1) t * ex l K θ i t ≤ up (ex l K θ) n i t - 1 := by
      linarith [key t]
    have h4 := mul_le_mul_of_nonneg_left h3 (div_nonneg (sq_nonneg r) hl.le)
    rw [hmass t]
    linarith
  · have e : 2 * (r ^ 2 / l) ^ 2 * (192 * l * r⁻¹) = 384 / l * r ^ 3 := by
      linear_combination 384 * r ^ 3 * l⁻¹ * hll + 384 * r ^ 3 * l⁻¹ * (l * l⁻¹) * hrr
    rw [← e]
    refine av_le_mul (by positivity) (fun t => ?_) hm
    have h2 := mul_le_mul_of_nonneg_left (sq_le_exp (he i t))
      (up_pos (e := ex l K θ) (n := n) (i + 1) t).le
    have h3 : up (ex l K θ) n (i + 1) t * ex l K θ i t ^ 2 ≤ 2 * (up (ex l K θ) n i t - 1) := by
      linarith [key t]
    have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg (r ^ 2 / l))
    rw [hmass t]
    linarith

end MassMoments

section Level

/-- The conditions on the constants. -/
structure Params (K θ l : ℝ) : Prop where
  θ_nonneg : 0 ≤ θ
  θ_le : θ ≤ 1
  l_pos : 0 < l
  l_le : l ≤ 1 / 64
  K_ge : 38400 / l ≤ K
  exp_le : exp 3 * K ^ 2 ≤ exp (l * (1 / 10) * K / 2)

/-- What is known about the scale `k`. -/
structure Level (K θ l : ℝ) (k : ℕ) : Prop where
  one : av (psi K θ k) = 1
  sq : av (fun t => psi K θ k t ^ 2) ≤ ENNReal.ofReal (38400 / l * K ^ k)
  nil : psi K θ k .nil ≤ 1
  decay : av (fun t => exp (-(pot K θ k t))) ≤ ENNReal.ofReal (1 - K⁻¹ ^ (k + 1) / 2)
  fin : av (count (K ^ (k + 1)) (psi K θ k)) ≠ ⊤
  lower : 1 / 10 * K ^ (k + 1) ≤ nor K θ k

variable {K θ l : ℝ}

theorem Params.K_large (hp : Params K θ l) : 38400 ≤ K := by
  refine le_trans ?_ hp.K_ge
  rw [le_div_iff₀ hp.l_pos]
  linarith [hp.l_le]

theorem Params.r_large (hp : Params K θ l) (k : ℕ) : 38400 ≤ K ^ (k + 1) := by
  have h1 := hp.K_large
  have h2 : 1 ≤ K ^ k := one_le_pow₀ (by linarith)
  rw [pow_succ]
  have h3 := mul_le_mul h2 h1 (by norm_num) (zero_le_one.trans h2)
  linarith

/-- The mean value stays 1. -/
theorem one_step (hp : Params K θ l) {i : ℕ} (h : Level K θ l i) : av (psi K θ (i + 1)) = 1 := by
  have hN : 0 < nor K θ i := lt_of_lt_of_le (by linarith [hp.r_large i]) h.lower
  have hf : av (count (K ^ (i + 1)) (psi K θ i)) = ENNReal.ofReal (nor K θ i) :=
    (ENNReal.ofReal_toReal h.fin).symm
  have h1 : 0 ≤ θ / nor K θ i := div_nonneg hp.θ_nonneg hN.le
  have h2 : 0 ≤ 1 - θ := sub_nonneg.2 hp.θ_le
  calc av (psi K θ (i + 1)) =
        av (fun t => (1 - θ) * psi K θ i t +
          θ / nor K θ i * count (K ^ (i + 1)) (psi K θ i) t) := rfl
    _ = ENNReal.ofReal (1 - θ) * av (psi K θ i) +
          ENNReal.ofReal (θ / nor K θ i) * av (count (K ^ (i + 1)) (psi K θ i)) := by
        rw [av_add (fun t => mul_nonneg h2 (psi_nonneg hp.θ_nonneg hp.θ_le i t))
          (fun t => mul_nonneg h1 (count_nonneg _ _ t)), av_const_mul h2, av_const_mul h1]
    _ = 1 := by
        rw [h.one, hf, mul_one, ← ENNReal.ofReal_mul h1, div_mul_cancel₀ θ hN.ne',
          ← ENNReal.ofReal_add h2 hp.θ_nonneg, sub_add_cancel, ENNReal.ofReal_one]

/-- The second moment on the next scale. -/
theorem sq_step (hp : Params K θ l) {i : ℕ} (h : ∀ j ≤ i, Level K θ l j) :
    av (fun t => psi K θ (i + 1) t ^ 2) ≤ ENNReal.ofReal (38400 / l * K ^ (i + 1)) := by
  have hK := hp.K_large
  have hK0 : 0 < K := by linarith
  have hl := hp.l_pos
  have h2 : 0 ≤ 1 - θ := sub_nonneg.2 hp.θ_le
  have hr : 0 < K ^ (i + 1) := by linarith [hp.r_large i]
  have hc : 0 < 1 / 10 * K ^ (i + 1) := by linarith
  have hN : 0 < nor K θ i := hc.trans_le (h i le_rfl).lower
  have hm : av (fun t => mass K θ i t ^ 2) ≤ ENNReal.ofReal (384 / l * (K ^ (i + 1)) ^ 3) := by
    have h3 := (up_mass_le (n := i + 1) hp.θ_nonneg hp.θ_le (by linarith) hl hp.l_le hp.exp_le
      (fun j hj => (h j (by omega)).lower) (fun j hj => (h j (by omega)).decay)
      (Nat.lt_succ_self i)).2
    refine le_trans (le_of_eq (av_congr fun t => ?_)) h3
    rw [up_top, one_mul]
  have hpt : ∀ t, psi K θ (i + 1) t ^ 2 ≤ (1 - θ) * psi K θ i t ^ 2 +
      θ * (100 / (K ^ (i + 1)) ^ 2) * mass K θ i t ^ 2 := by
    intro t
    have h3 := sq_mix_le hp.θ_nonneg hp.θ_le (psi K θ i t)
      (count (K ^ (i + 1)) (psi K θ i) t / nor K θ i)
    have h4 : count (K ^ (i + 1)) (psi K θ i) t / nor K θ i ≤
        mass K θ i t / (1 / 10 * K ^ (i + 1)) :=
      (div_le_div_of_nonneg_right (count_le_gain _ _ t) hN.le).trans
        (div_le_div_of_nonneg_left (mass_pos i t).le hc (h i le_rfl).lower)
    have h5 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (div_nonneg (count_nonneg (K ^ (i + 1)) (psi K θ i) t) hN.le) h4 2) hp.θ_nonneg
    have e1 : psi K θ (i + 1) t = (1 - θ) * psi K θ i t +
        θ * (count (K ^ (i + 1)) (psi K θ i) t / nor K θ i) := by
      rw [psi_succ, next]
      ring
    have e2 : θ * (mass K θ i t / (1 / 10 * K ^ (i + 1))) ^ 2 =
        θ * (100 / (K ^ (i + 1)) ^ 2) * mass K θ i t ^ 2 := by ring
    rw [e1]
    rw [e2] at h5
    linarith
  have h6 : 0 ≤ θ * (100 / (K ^ (i + 1)) ^ 2) := mul_nonneg hp.θ_nonneg (by positivity)
  have h7 : 0 ≤ 38400 / l * K ^ i := by positivity
  have h8 : 0 ≤ 384 / l * (K ^ (i + 1)) ^ 3 := by positivity
  calc av (fun t => psi K θ (i + 1) t ^ 2)
      ≤ av (fun t => (1 - θ) * psi K θ i t ^ 2 +
          θ * (100 / (K ^ (i + 1)) ^ 2) * mass K θ i t ^ 2) := av_mono hpt
    _ = ENNReal.ofReal (1 - θ) * av (fun t => psi K θ i t ^ 2) +
          ENNReal.ofReal (θ * (100 / (K ^ (i + 1)) ^ 2)) * av (fun t => mass K θ i t ^ 2) := by
        rw [av_add (fun t => mul_nonneg h2 (sq_nonneg _)) (fun t => mul_nonneg h6 (sq_nonneg _)),
          av_const_mul h2, av_const_mul h6]
    _ ≤ ENNReal.ofReal (1 - θ) * ENNReal.ofReal (38400 / l * K ^ i) +
          ENNReal.ofReal (θ * (100 / (K ^ (i + 1)) ^ 2)) *
            ENNReal.ofReal (384 / l * (K ^ (i + 1)) ^ 3) :=
        add_le_add (mul_le_mul' le_rfl (h i le_rfl).sq) (mul_le_mul' le_rfl hm)
    _ = ENNReal.ofReal ((1 - θ) * (38400 / l * K ^ i) +
          θ * (100 / (K ^ (i + 1)) ^ 2) * (384 / l * (K ^ (i + 1)) ^ 3)) := by
        rw [← ENNReal.ofReal_mul h2, ← ENNReal.ofReal_mul h6,
          ← ENNReal.ofReal_add (mul_nonneg h2 h7) (mul_nonneg h6 h8)]
    _ ≤ ENNReal.ofReal (38400 / l * K ^ (i + 1)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have e : θ * (100 / (K ^ (i + 1)) ^ 2) * (384 / l * (K ^ (i + 1)) ^ 3) =
            θ * (38400 / l * K ^ (i + 1)) * ((K ^ (i + 1)) ^ 2 / (K ^ (i + 1)) ^ 2) := by ring
        rw [e, div_self (pow_ne_zero 2 hr.ne'), mul_one]
        have h9 : K ^ i ≤ K ^ (i + 1) := pow_le_pow_right₀ (by linarith) (Nat.le_succ i)
        have h10 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h9
          (show 0 ≤ 38400 / l by positivity)) h2
        linarith

theorem nil_step (hp : Params K θ l) {i : ℕ} (h : Level K θ l i) : psi K θ (i + 1) .nil ≤ 1 := by
  have hN : 1 ≤ nor K θ i := le_trans (by linarith [hp.r_large i]) h.lower
  have h1 : count (K ^ (i + 1)) (psi K θ i) .nil ≤ 1 :=
    (count_le_gain _ _ _).trans (gain_nil _ _).le
  have h2 := mul_le_mul (div_le_self hp.θ_nonneg hN) h1 (count_nonneg _ _ _) hp.θ_nonneg
  have h3 := mul_le_mul_of_nonneg_left h.nil (sub_nonneg.2 hp.θ_le)
  rw [psi_succ, next]
  linarith

/-- The mean value 1 and the second moment give the decay. -/
theorem decay_of (hp : Params K θ l) {k : ℕ} (hone : av (psi K θ k) = 1)
    (hsq : av (fun t => psi K θ k t ^ 2) ≤ ENNReal.ofReal (38400 / l * K ^ k)) :
    av (fun t => exp (-(pot K θ k t))) ≤ ENNReal.ofReal (1 - K⁻¹ ^ (k + 1) / 2) := by
  have hK := hp.K_large
  have hK0 : 0 < K := by linarith
  have hl := hp.l_pos
  have hψ := psi_nonneg (K := K) hp.θ_nonneg hp.θ_le k
  obtain ⟨q, hq⟩ : ∃ q, K⁻¹ ^ (k + 1) = q := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by
    rw [← hq]
    positivity
  have hpot : ∀ t, pot K θ k t = q * psi K θ k t := by
    intro t
    rw [pot, ← hq, inv_pow]
    ring
  have hC : 0 ≤ 38400 / l * K ^ k := by positivity
  have h1 : av (fun t => exp (-(pot K θ k t))) + ENNReal.ofReal q ≤
      ENNReal.ofReal (1 + q ^ 2 / 2 * (38400 / l * K ^ k)) := by
    calc av (fun t => exp (-(pot K θ k t))) + ENNReal.ofReal q
        = av (fun t => exp (-(pot K θ k t)) + q * psi K θ k t) := by
          rw [av_add (fun _ => (exp_pos _).le) (fun t => mul_nonneg hq0 (hψ t)),
            av_const_mul hq0, hone, mul_one]
      _ ≤ av (fun t => 1 + q ^ 2 / 2 * psi K θ k t ^ 2) := av_mono fun t => by
          have h2 := exp_neg_add_le (mul_nonneg hq0 (hψ t))
          rw [hpot t]
          linarith
      _ = 1 + ENNReal.ofReal (q ^ 2 / 2) * av (fun t => psi K θ k t ^ 2) := by
          rw [av_add (fun _ => zero_le_one) (fun t => mul_nonneg (by positivity) (sq_nonneg _)),
            av_const, ENNReal.ofReal_one, av_const_mul (by positivity)]
      _ ≤ 1 + ENNReal.ofReal (q ^ 2 / 2) * ENNReal.ofReal (38400 / l * K ^ k) :=
          add_le_add le_rfl (mul_le_mul' le_rfl hsq)
      _ = ENNReal.ofReal (1 + q ^ 2 / 2 * (38400 / l * K ^ k)) := by
          rw [← ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one]
  have h2 : q * (38400 / l * K ^ k) ≤ 1 := by
    have h3 := mul_le_mul_of_nonneg_right hp.K_ge (pow_nonneg hK0.le k)
    have h4 := mul_le_mul_of_nonneg_left h3 hq0
    have h5 : q * (K * K ^ k) = 1 := by
      rw [← hq, inv_pow, ← pow_succ', inv_mul_cancel₀ (pow_ne_zero _ hK0.ne')]
    linarith
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ q / 2 by linarith)
  rw [hq]
  refine (le_ofReal_sub hq0 (by positivity) h1).trans (ENNReal.ofReal_le_ofReal ?_)
  linarith

/-- **All scales.** -/
theorem level (hp : Params K θ l) (k : ℕ) : Level K θ l k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have hK := hp.K_large
    have hbase : av (psi K θ k) = 1 ∧
        av (fun t => psi K θ k t ^ 2) ≤ ENNReal.ofReal (38400 / l * K ^ k) ∧
          psi K θ k .nil ≤ 1 := by
      rcases k with _ | i
      · refine ⟨?_, ?_, le_of_eq (psi_zero _)⟩
        · rw [av_congr psi_zero, av_const, ENNReal.ofReal_one]
        · have h1 : ∀ t, psi K θ 0 t ^ 2 = 1 := fun t => by rw [psi_zero, one_pow]
          rw [av_congr h1, av_const, pow_zero, mul_one]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [le_div_iff₀ hp.l_pos]
          linarith [hp.l_le]
      · exact ⟨one_step hp (ih i (Nat.lt_succ_self i)),
          sq_step hp fun j hj => ih j (Nat.lt_succ_of_le hj),
          nil_step hp (ih i (Nat.lt_succ_self i))⟩
    obtain ⟨hone, hsq, hnil⟩ := hbase
    have hdec := decay_of hp hone hsq
    have hdec' : ∀ i < k + 1, av (fun t => exp (-(pot K θ i t))) ≤
        ENNReal.ofReal (1 - K⁻¹ ^ (i + 1) / 2) := by
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h1 | rfl
      · exact (ih i h1).decay
      · exact hdec
    have hmass := (up_mass_le (n := k + 1) hp.θ_nonneg hp.θ_le (by linarith) hp.l_pos hp.l_le
      hp.exp_le (fun i hi => (ih i (by omega)).lower) hdec' (Nat.lt_succ_self k)).1
    have hfin : av (count (K ^ (k + 1)) (psi K θ k)) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_trans (av_mono fun t => ?_) hmass)
      rw [up_top, one_mul]
      exact count_le_gain _ _ t
    refine ⟨hone, hsq, hnil, hdec, hfin, ?_⟩
    refine le_avCount (by linarith [hp.r_large k]) (psi_nonneg hp.θ_nonneg hp.θ_le k) hone hnil ?_
      hfin
    rw [← inv_pow]
    exact hdec

end Level

end SlowWalksOnTriangulations.Power
