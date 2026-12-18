/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SlowWalksOnTriangulations.Power.Far
public import SlowWalksOnTriangulations.Power.Normal
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The height of a tree to which many random trees are joined

Random trees are joined to a tree `s` one after the other, each on a random side. `lmean i F` is the
mean value of `F` over the lists of `i` such trees. The height at which `s` hangs then grows: at each
scale the mean value of `exp (-height / R)` decreases exponentially in `i / R` (`decay_list`), even
with weights whose mean value is a little above 1. For the proof the list is cut into two halves. If
all heights over the second half are large on the earlier scales, then the first half alone gives the
bound, by `Far`; otherwise an earlier scale gives it.

`green κ` is the sum over `i` of these mean values with the factors `κ ^ i`. It satisfies an equation
at the first joined tree (`green_eq`) and is bounded by a multiple of the scale (`green_le`).
-/

@[expose] public section

set_option autoImplicit false

namespace SlowWalksOnTriangulations.Power

open Finset Real
open scoped BinaryTree ENNReal

section Lists

/-- The mean value over a random tree and a random side. -/
noncomputable def mix (F : Bool × BinaryTree Unit → ℝ≥0∞) : ℝ≥0∞ :=
  2⁻¹ * ((mean fun u => F (false, u)) + mean fun u => F (true, u))

theorem mix_mono {F G : Bool × BinaryTree Unit → ℝ≥0∞} (h : ∀ p, F p ≤ G p) : mix F ≤ mix G :=
  mul_le_mul' le_rfl (add_le_add (mean_mono fun _ => h _) (mean_mono fun _ => h _))

theorem mix_congr {F G : Bool × BinaryTree Unit → ℝ≥0∞} (h : ∀ p, F p = G p) : mix F = mix G :=
  congrArg mix (funext h)

theorem mix_add (F G : Bool × BinaryTree Unit → ℝ≥0∞) :
    mix (fun p => F p + G p) = mix F + mix G := by
  rw [mix, mix, mix, mean_add, mean_add]
  ring

theorem mix_mul_left (c : ℝ≥0∞) (F : Bool × BinaryTree Unit → ℝ≥0∞) :
    mix (fun p => c * F p) = c * mix F := by
  rw [mix, mix, mean_mul_left, mean_mul_left]
  ring

theorem mix_mul_right (c : ℝ≥0∞) (F : Bool × BinaryTree Unit → ℝ≥0∞) :
    mix (fun p => F p * c) = mix F * c := by
  rw [mul_comm, ← mix_mul_left]
  exact mix_congr fun p => mul_comm _ _

/-- A function that does not see the side. -/
theorem mix_snd (f : BinaryTree Unit → ℝ≥0∞) : mix (fun p => f p.2) = mean f := by
  change 2⁻¹ * (mean f + mean f) = mean f
  rw [mul_add, ← add_mul, ENNReal.inv_two_add_inv_two, one_mul]

theorem mix_tsum {ι : Type*} (F : ι → Bool × BinaryTree Unit → ℝ≥0∞) :
    mix (fun p => ∑' i, F i p) = ∑' i, mix (F i) := by
  have h : ∀ i, mix (F i) =
      2⁻¹ * ((mean fun u => F i (false, u)) + mean fun u => F i (true, u)) := fun _ => rfl
  rw [mix, mean_tsum, mean_tsum, ← ENNReal.tsum_add, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun i => (h i).symm

/-- The mean value over a list of `i` random trees, each with a random side. -/
noncomputable def lmean : ℕ → (List (Bool × BinaryTree Unit) → ℝ≥0∞) → ℝ≥0∞
  | 0, F => F []
  | i + 1, F => mix fun p => lmean i fun l => F (p :: l)

theorem lmean_zero (F : List (Bool × BinaryTree Unit) → ℝ≥0∞) : lmean 0 F = F [] := rfl

theorem lmean_succ (i : ℕ) (F : List (Bool × BinaryTree Unit) → ℝ≥0∞) :
    lmean (i + 1) F = mix fun p => lmean i fun l => F (p :: l) := rfl

/-- Only the lists of length `i` count. -/
theorem lmean_mono (i : ℕ) : ∀ {F G : List (Bool × BinaryTree Unit) → ℝ≥0∞},
    (∀ l, l.length = i → F l ≤ G l) → lmean i F ≤ lmean i G := by
  induction i with
  | zero => intro F G h; exact h [] rfl
  | succ i ih =>
    intro F G h
    exact mix_mono fun p => ih fun l hl => h (p :: l) (by rw [List.length_cons, hl])

theorem lmean_add (i : ℕ) : ∀ F G : List (Bool × BinaryTree Unit) → ℝ≥0∞,
    lmean i (fun l => F l + G l) = lmean i F + lmean i G := by
  induction i with
  | zero => intro F G; rfl
  | succ i ih =>
    intro F G
    rw [lmean_succ, lmean_succ, lmean_succ, ← mix_add]
    exact mix_congr fun p => ih _ _

theorem lmean_mul_left (i : ℕ) (c : ℝ≥0∞) : ∀ F : List (Bool × BinaryTree Unit) → ℝ≥0∞,
    lmean i (fun l => c * F l) = c * lmean i F := by
  induction i with
  | zero => intro F; rfl
  | succ i ih =>
    intro F
    rw [lmean_succ, lmean_succ, ← mix_mul_left]
    exact mix_congr fun p => ih _

theorem lmean_mul_right (i : ℕ) (c : ℝ≥0∞) (F : List (Bool × BinaryTree Unit) → ℝ≥0∞) :
    lmean i (fun l => F l * c) = lmean i F * c := by
  rw [mul_comm, ← lmean_mul_left]
  exact congrArg (lmean i) (funext fun l => mul_comm _ _)

theorem lmean_sum (i : ℕ) (s : Finset ℕ) (F : ℕ → List (Bool × BinaryTree Unit) → ℝ≥0∞) :
    lmean i (fun l => ∑ j ∈ s, F j l) = ∑ j ∈ s, lmean i (F j) := by
  induction s using Finset.induction_on with
  | empty =>
    have h := lmean_mul_left i 0 fun _ => 0
    simp only [zero_mul] at h
    simp only [sum_empty]
    exact h
  | insert j s hj ih =>
    rw [sum_insert hj, ← ih, ← lmean_add]
    exact congrArg (lmean i) (funext fun l => sum_insert hj)

theorem lmean_append (i i' : ℕ) : ∀ F : List (Bool × BinaryTree Unit) → ℝ≥0∞,
    lmean (i + i') F = lmean i fun l => lmean i' fun l' => F (l ++ l') := by
  induction i with
  | zero => intro F; rw [zero_add]; rfl
  | succ i ih =>
    intro F
    rw [show i + 1 + i' = i + i' + 1 by omega, lmean_succ, lmean_succ]
    exact mix_congr fun p => ih _

/-- The product of `f` over the trees of a list. -/
noncomputable def prodL (f : BinaryTree Unit → ℝ) : List (Bool × BinaryTree Unit) → ℝ
  | [] => 1
  | p :: l => f p.2 * prodL f l

theorem prodL_nonneg {f : BinaryTree Unit → ℝ} (hf : ∀ t, 0 ≤ f t)
    (l : List (Bool × BinaryTree Unit)) : 0 ≤ prodL f l := by
  induction l with
  | nil => exact zero_le_one
  | cons p l ih => exact mul_nonneg (hf p.2) ih

theorem prodL_append (f : BinaryTree Unit → ℝ) (l l' : List (Bool × BinaryTree Unit)) :
    prodL f (l ++ l') = prodL f l * prodL f l' := by
  induction l with
  | nil => rw [List.nil_append, prodL, one_mul]
  | cons p l ih => rw [List.cons_append, prodL, prodL, ih, mul_assoc]

theorem prodL_mul (f g : BinaryTree Unit → ℝ) (l : List (Bool × BinaryTree Unit)) :
    prodL (fun t => f t * g t) l = prodL f l * prodL g l := by
  induction l with
  | nil => rw [prodL, prodL, prodL, one_mul]
  | cons p l ih =>
    rw [prodL, prodL, prodL, ih]
    ring

theorem prodL_exp (ψ : BinaryTree Unit → ℝ) (r : ℝ) (l : List (Bool × BinaryTree Unit)) :
    prodL (fun t => exp (-(ψ t / r))) l = exp (-(total ψ l / r)) := by
  induction l with
  | nil => rw [prodL, total_nil, zero_div, neg_zero, exp_zero]
  | cons p l ih =>
    rw [prodL, ih, total_cons, ← exp_add]
    congr 1
    ring

theorem lmean_prodL {f : BinaryTree Unit → ℝ} (hf : ∀ t, 0 ≤ f t) (i : ℕ) :
    lmean i (fun l => ENNReal.ofReal (prodL f l)) = av f ^ i := by
  induction i with
  | zero => rw [lmean_zero, prodL, ENNReal.ofReal_one, pow_zero]
  | succ i ih =>
    have h : ∀ p : Bool × BinaryTree Unit,
        (lmean i fun l => ENNReal.ofReal (prodL f (p :: l))) =
          ENNReal.ofReal (f p.2) * av f ^ i := by
      intro p
      rw [← ih, ← lmean_mul_left]
      exact congrArg (lmean i) (funext fun l => ENNReal.ofReal_mul (hf p.2))
    rw [lmean_succ, mix_congr h, mix_mul_right, mix_snd fun t => ENNReal.ofReal (f t), pow_succ']
    rfl

end Lists

section Alternative

variable {K θ l : ℝ}

/-- If the place of `s` is high on all earlier scales, then `psi` is at most the sum over the joined
trees. -/
theorem psi_hang_le (hp : Params K θ l) (s : BinaryTree Unit) {L : List (Bool × BinaryTree Unit)}
    (hL : 1 ≤ L.length) (j : ℕ) (h : ∀ i < j, 3 * K ^ (i + 1) ≤ far (psi K θ i) s L) :
    psi K θ j (hang s L) ≤ total (psi K θ j) L := by
  have hK0 : 0 < K := by linarith [hp.K_large]
  induction j with
  | zero =>
    have h1 : total (psi K θ 0) L = L.length := total_one L
    rw [h1, psi_zero]
    exact_mod_cast hL
  | succ j ih =>
    rw [psi_succ]
    exact next_hang_le hp.θ_nonneg hp.θ_le (nor_nonneg j) (pow_pos hK0 _)
      (drop_psi_nonneg hK0 hp.θ_nonneg hp.θ_le j) (h j (Nat.lt_succ_self j))
      (ih fun i hi => h i (Nat.lt_succ_of_lt hi))

/-- **The two cases.** Either the first part of the list gives the bound, or an earlier scale. -/
theorem exp_far_le (hp : Params K θ l) (j : ℕ) (s : BinaryTree Unit)
    (L : List (Bool × BinaryTree Unit)) {L' : List (Bool × BinaryTree Unit)}
    (hL : 1 ≤ L'.length) :
    exp (-(far (psi K θ j) s (L ++ L') / K ^ (j + 1))) ≤
      exp (-(total (psi K θ j) L / K ^ (j + 1))) +
        ∑ i ∈ range j, exp 3 * exp (-(far (psi K θ i) (hang s L) L' / K ^ (i + 1))) := by
  have hK0 : 0 < K := by linarith [hp.K_large]
  have hs : ∀ i ∈ range j,
      0 ≤ exp 3 * exp (-(far (psi K θ i) (hang s L) L' / K ^ (i + 1))) :=
    fun i _ => (mul_pos (exp_pos _) (exp_pos _)).le
  by_cases h : ∀ i < j, 3 * K ^ (i + 1) ≤ far (psi K θ i) (hang s L) L'
  · have h1 := psi_hang_le hp (hang s L) hL j h
    have h2 : total (psi K θ j) L ≤ far (psi K θ j) s (L ++ L') := by
      rw [far, hang_append, total_append]
      linarith [psi_nonneg (K := K) hp.θ_nonneg hp.θ_le j s]
    have h3 := exp_le_exp.2 (neg_le_neg (div_le_div_of_nonneg_right h2 (pow_pos hK0 (j + 1)).le))
    linarith [sum_nonneg hs]
  · push Not at h
    obtain ⟨i, hi, h1⟩ := h
    have h2 : 1 ≤ exp 3 * exp (-(far (psi K θ i) (hang s L) L' / K ^ (i + 1))) := by
      rw [← exp_add]
      refine one_le_exp ?_
      have h3 := (div_le_iff₀ (pow_pos hK0 (i + 1))).2 h1.le
      linarith
    have h4 := single_le_sum hs (mem_range.2 hi)
    have h5 : exp (-(far (psi K θ j) s (L ++ L') / K ^ (j + 1))) ≤ 1 :=
      exp_le_one_iff.2 (neg_nonpos.2 (div_nonneg
        (far_nonneg (drop_psi_nonneg hK0 hp.θ_nonneg hp.θ_le j) _ s) (pow_pos hK0 _).le))
    linarith [exp_pos (-(total (psi K θ j) L / K ^ (j + 1)))]

end Alternative

section DecayNumbers

theorem sum_half_le (j : ℕ) : ∑ i ∈ range j, (1 / 2 : ℝ) ^ (j - i) ≤ 1 := by
  induction j with
  | zero => rw [range_zero, sum_empty]; exact zero_le_one
  | succ j ih =>
    have h : ∑ i ∈ range j, (1 / 2 : ℝ) ^ (j + 1 - i) =
        1 / 2 * ∑ i ∈ range j, (1 / 2 : ℝ) ^ (j - i) := by
      rw [mul_sum]
      refine sum_congr rfl fun i hi => ?_
      rw [mem_range] at hi
      rw [show j + 1 - i = j - i + 1 by omega, pow_succ']
    rw [sum_range_succ, h, Nat.add_sub_cancel_left, pow_one]
    linarith

theorem exp_neg_le_half_pow (m : ℕ) : exp (-(m : ℝ)) ≤ (1 / 2) ^ m := by
  have h1 : exp (-(1 : ℝ)) ≤ 1 / 2 := by
    rw [exp_neg, ← one_div]
    exact one_div_le_one_div_of_le two_pos (by linarith [add_one_le_exp (1 : ℝ)])
  have h2 : exp (-(m : ℝ)) = exp (-(1 : ℝ)) ^ m := by
    rw [← exp_nat_mul]
    congr 1
    ring
  rw [h2]
  exact pow_le_pow_left₀ (exp_pos _).le h1 m

/-- `(1 + y) ^ i ≤ exp (y * i)`. -/
theorem pow_le_exp {y : ℝ} (hy : 0 ≤ 1 + y) (i : ℕ) : (1 + y) ^ i ≤ exp (y * i) := by
  rw [mul_comm, exp_nat_mul]
  exact pow_le_pow_left₀ hy (by linarith [add_one_le_exp y]) i

/-- One summand of the second case. Here `x = i q` is the length of the list in units of the scale,
`b` is the length of the second part, and `m` is the difference of the scales. -/
theorem second_case {x m y b A : ℝ} (hx : 1 ≤ x) (hm : 1 ≤ m) (hA : A ≤ x / 100)
    (hb : 400 * x * m ≤ y * b) :
    exp 3 * (exp A * (2 * exp (-(y * b)))) ≤ exp (-m) * exp (-(x / 16)) := by
  have h2 : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
  have h3 : exp 3 * (exp A * (2 * exp (-(y * b)))) ≤
      exp 3 * (exp A * (exp 1 * exp (-(y * b)))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right h2 (exp_pos _).le) (exp_pos _).le) (exp_pos _).le
  refine h3.trans ?_
  rw [← exp_add, ← exp_add, ← exp_add, ← exp_add]
  refine exp_le_exp.2 ?_
  have h4 := mul_nonneg (sub_nonneg.2 hx) (sub_nonneg.2 hm)
  linarith

end DecayNumbers

section Decay

variable {K θ l : ℝ}

/-- **The height grows on each scale.** -/
theorem decay_list (hp : Params K θ l) {v : BinaryTree Unit → ℝ} (hv : ∀ t, 1 ≤ v t) {k : ℕ}
    (hv1 : av (fun t => v t - 1) ≤ ENNReal.ofReal (K⁻¹ ^ (k + 1) / 100)) (j : ℕ) (hj : j ≤ k) :
    ∀ (i : ℕ) (s : BinaryTree Unit),
      lmean i (fun L => ENNReal.ofReal
        (exp (-(far (psi K θ j) s L / K ^ (j + 1))) * prodL v L)) ≤
      ENNReal.ofReal (2 * exp (-(i * K⁻¹ ^ (j + 1) / 16))) := by
  have hK := hp.K_large
  have hK0 : 0 < K := by linarith
  have hv0 : ∀ t, 0 ≤ v t := fun t => zero_le_one.trans (hv t)
  have hq0 : 0 ≤ K⁻¹ := (inv_pos.2 hK0).le
  have hq1 : K⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro i s
    obtain ⟨q, hq⟩ : ∃ q, K⁻¹ ^ (j + 1) = q := ⟨_, rfl⟩
    have hqp : 0 < q := by
      rw [← hq]
      positivity
    have hqk : K⁻¹ ^ (k + 1) ≤ q := by
      rw [← hq]
      exact pow_le_pow_of_le_one hq0 hq1 (by omega)
    have hqs : q ≤ 1 / 38400 := by
      rw [← hq, inv_pow, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (hp.r_large j)
    -- the mean value of `v`
    have hmv : av v ≤ ENNReal.ofReal (1 + q / 100) := by
      calc av v = av (fun t => 1 + (v t - 1)) := av_congr fun t => by ring
        _ = 1 + av (fun t => v t - 1) := by
            rw [av_add (fun _ => zero_le_one) (fun t => sub_nonneg.2 (hv t)), av_const,
              ENNReal.ofReal_one]
        _ ≤ 1 + ENNReal.ofReal (q / 100) := by
            refine add_le_add le_rfl (hv1.trans (ENNReal.ofReal_le_ofReal ?_))
            linarith
        _ = ENNReal.ofReal (1 + q / 100) := by
            rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one]
    have hmvpow : ∀ a : ℕ, av v ^ a ≤ ENNReal.ofReal (exp (q / 100 * a)) := by
      intro a
      calc av v ^ a ≤ ENNReal.ofReal (1 + q / 100) ^ a := pow_le_pow_left' hmv a
        _ = ENNReal.ofReal ((1 + q / 100) ^ a) := (ENNReal.ofReal_pow (by positivity) a).symm
        _ ≤ _ := ENNReal.ofReal_le_ofReal (pow_le_exp (by positivity) a)
    rw [hq]
    rcases le_or_gt ((i : ℝ) * q) 1 with hx | hx
    · -- short lists
      have h1 : lmean i (fun L => ENNReal.ofReal
          (exp (-(far (psi K θ j) s L / K ^ (j + 1))) * prodL v L)) ≤ av v ^ i := by
        rw [← lmean_prodL hv0]
        refine lmean_mono i fun L _ => ENNReal.ofReal_le_ofReal ?_
        refine mul_le_of_le_one_left (prodL_nonneg hv0 L) (exp_le_one_iff.2 (neg_nonpos.2 ?_))
        exact div_nonneg (far_nonneg (drop_psi_nonneg hK0 hp.θ_nonneg hp.θ_le j) _ s)
          (pow_pos hK0 _).le
      refine (h1.trans (hmvpow i)).trans (ENNReal.ofReal_le_ofReal ?_)
      have h2 : exp (q / 100 * i) ≤ exp (1 / 2 + -(i * q / 16)) :=
        exp_le_exp.2 (by linarith)
      have h3 : exp (1 / 2 : ℝ) ≤ 2 := by
        have h4 : exp (1 / 2 : ℝ) ^ 2 = exp 1 := by
          rw [← exp_nat_mul]
          norm_num
        refine (pow_le_pow_iff_left₀ (exp_pos _).le two_pos.le two_ne_zero).1 ?_
        rw [h4]
        linarith [exp_one_lt_three]
      rw [exp_add] at h2
      exact h2.trans (mul_le_mul_of_nonneg_right h3 (exp_pos _).le)
    · -- long lists
      have hi2 : 2 ≤ i := by
        by_contra h
        have h1 : (i : ℝ) ≤ 1 := by exact_mod_cast (show i ≤ 1 by omega)
        have h2 := mul_le_mul h1 hqs hqp.le zero_le_one
        linarith
      obtain ⟨a, b, hab, hb1, ha, hb⟩ : ∃ a b : ℕ, i = a + b ∧ 1 ≤ b ∧ i ≤ 2 * a ∧ i ≤ 3 * b :=
        ⟨i - i / 2, i / 2, by omega, by omega, by omega, by omega⟩
      have haR : (i : ℝ) ≤ 2 * a := by exact_mod_cast ha
      have hbR : (i : ℝ) ≤ 3 * b := by exact_mod_cast hb
      have habR : (i : ℝ) = a + b := by exact_mod_cast hab
      have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
      have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
      -- the first part
      have hrho : av (fun t => exp (-(psi K θ j t / K ^ (j + 1))) * v t) ≤
          ENNReal.ofReal (1 + -(q / 4)) := by
        calc av (fun t => exp (-(psi K θ j t / K ^ (j + 1))) * v t)
            ≤ av (fun t => (v t - 1) + exp (-(pot K θ j t))) := av_mono fun t => by
              have h1 : exp (-(psi K θ j t / K ^ (j + 1))) ≤ 1 :=
                exp_le_one_iff.2 (neg_nonpos.2 (div_nonneg
                  (psi_nonneg hp.θ_nonneg hp.θ_le j t) (pow_pos hK0 _).le))
              have h2 := mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 (hv t))
              rw [pot]
              linarith
          _ = av (fun t => v t - 1) + av (fun t => exp (-(pot K θ j t))) :=
              av_add (fun t => sub_nonneg.2 (hv t)) fun _ => (exp_pos _).le
          _ ≤ ENNReal.ofReal (q / 100) + ENNReal.ofReal (1 - q / 2) := by
              refine add_le_add (hv1.trans (ENNReal.ofReal_le_ofReal (by linarith))) ?_
              have h1 := (level hp j).decay
              rwa [hq] at h1
          _ ≤ ENNReal.ofReal (1 + -(q / 4)) := by
              rw [← ENNReal.ofReal_add (by positivity) (by linarith)]
              exact ENNReal.ofReal_le_ofReal (by linarith)
      have hfirst : av (fun t => exp (-(psi K θ j t / K ^ (j + 1))) * v t) ^ a * av v ^ b ≤
          ENNReal.ofReal (exp (-(i * q / 16))) := by
        calc av (fun t => exp (-(psi K θ j t / K ^ (j + 1))) * v t) ^ a * av v ^ b
            ≤ ENNReal.ofReal (exp (-(q / 4) * a)) * ENNReal.ofReal (exp (q / 100 * b)) := by
              refine mul_le_mul' ?_ (hmvpow b)
              refine (pow_le_pow_left' hrho a).trans ?_
              rw [← ENNReal.ofReal_pow (by linarith)]
              exact ENNReal.ofReal_le_ofReal (pow_le_exp (by linarith) a)
          _ = ENNReal.ofReal (exp (-(q / 4) * a + q / 100 * b)) := by
              rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
          _ ≤ _ := by
              refine ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_)
              have h1 := mul_le_mul_of_nonneg_right haR hqp.le
              have h2 : (i : ℝ) * q = a * q + b * q := by rw [habR]; ring
              have h3 := mul_nonneg ha0 hqp.le
              linarith
      -- the earlier scales
      have hsecond : ∀ j' ∈ range j, av v ^ a * (ENNReal.ofReal (exp 3) *
          ENNReal.ofReal (2 * exp (-(b * K⁻¹ ^ (j' + 1) / 16)))) ≤
          ENNReal.ofReal ((1 / 2) ^ (j - j') * exp (-(i * q / 16))) := by
        intro j' hj'
        rw [mem_range] at hj'
        obtain ⟨m, hm⟩ : ∃ m, j = j' + (m + 1) := ⟨j - j' - 1, by omega⟩
        have hqq : (38400 * ((m : ℝ) + 1)) * q ≤ K⁻¹ ^ (j' + 1) := by
          have h1 : K⁻¹ ^ (j' + 1) = K ^ (m + 1) * q := by
            have h2 : K ^ (m + 1) * K⁻¹ ^ (m + 1) = 1 := by
              rw [← mul_pow, mul_inv_cancel₀ hK0.ne', one_pow]
            rw [← hq, hm, show j' + (m + 1) + 1 = (m + 1) + (j' + 1) by omega,
              pow_add _ (m + 1) (j' + 1), ← mul_assoc, h2, one_mul]
          rw [h1]
          refine mul_le_mul_of_nonneg_right ?_ hqp.le
          have h3 : 1 + ((m + 1 : ℕ) : ℝ) * (K - 1) ≤ K ^ (m + 1) := by
            have h4 := one_add_mul_le_pow (show (-2 : ℝ) ≤ K - 1 by linarith) (m + 1)
            rwa [add_sub_cancel] at h4
          rw [Nat.cast_add, Nat.cast_one] at h3
          have h5 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
          have h7 := hp.K_ge
          have h8 : 2 * 38400 ≤ 38400 / l := by
            rw [le_div_iff₀ hp.l_pos]
            linarith [hp.l_le]
          have h9 := mul_le_mul_of_nonneg_left (h8.trans h7) (show 0 ≤ (m : ℝ) + 1 by linarith)
          linarith
        calc av v ^ a * (ENNReal.ofReal (exp 3) *
              ENNReal.ofReal (2 * exp (-(b * K⁻¹ ^ (j' + 1) / 16))))
            ≤ ENNReal.ofReal (exp (q / 100 * a)) * (ENNReal.ofReal (exp 3) *
              ENNReal.ofReal (2 * exp (-(b * K⁻¹ ^ (j' + 1) / 16)))) :=
              mul_le_mul' (hmvpow a) le_rfl
          _ = ENNReal.ofReal (exp 3 * (exp (q / 100 * a) *
              (2 * exp (-(K⁻¹ ^ (j' + 1) / 16 * b))))) := by
              rw [← ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_mul (exp_pos _).le,
                show (b : ℝ) * K⁻¹ ^ (j' + 1) / 16 = K⁻¹ ^ (j' + 1) / 16 * b by ring]
              congr 1
              ring
          _ ≤ ENNReal.ofReal (exp (-((m + 1 : ℕ) : ℝ)) * exp (-(i * q / 16))) := by
              refine ENNReal.ofReal_le_ofReal (second_case hx.le ?_ ?_ ?_)
              · rw [Nat.cast_add, Nat.cast_one]
                linarith [Nat.cast_nonneg (α := ℝ) m]
              · have h1 := mul_nonneg hb0 hqp.le
                have h2 : (i : ℝ) * q = a * q + b * q := by rw [habR]; ring
                linarith
              · rw [Nat.cast_add, Nat.cast_one]
                have h1 := mul_le_mul_of_nonneg_right hqq hb0
                have h2 : 0 ≤ ((m : ℝ) + 1) * q :=
                  mul_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) m]) hqp.le
                have h3 := mul_le_mul_of_nonneg_right hbR h2
                have h4 := mul_nonneg (Nat.cast_nonneg (α := ℝ) i) h2
                linarith
          _ ≤ ENNReal.ofReal ((1 / 2) ^ (j - j') * exp (-(i * q / 16))) := by
              rw [show j - j' = m + 1 by omega]
              exact ENNReal.ofReal_le_ofReal
                (mul_le_mul_of_nonneg_right (exp_neg_le_half_pow (m + 1)) (exp_pos _).le)
      -- both cases together
      have hpt : ∀ L L' : List (Bool × BinaryTree Unit), L'.length = b →
          ENNReal.ofReal (exp (-(far (psi K θ j) s (L ++ L') / K ^ (j + 1))) *
            prodL v (L ++ L')) ≤
          ENNReal.ofReal (prodL (fun t => exp (-(psi K θ j t / K ^ (j + 1))) * v t) L) *
              ENNReal.ofReal (prodL v L') +
            ENNReal.ofReal (prodL v L) * ∑ j' ∈ range j, ENNReal.ofReal (exp 3) *
              ENNReal.ofReal (exp (-(far (psi K θ j') (hang s L) L' / K ^ (j' + 1))) *
                prodL v L') := by
        intro L L' hL'
        have h1 := exp_far_le hp j s L (L' := L') (by omega)
        have hw := prodL_nonneg hv0 L
        have hw' := prodL_nonneg hv0 L'
        have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg hw hw')
        have h3 : ∑ j' ∈ range j, ENNReal.ofReal (exp 3) *
            ENNReal.ofReal (exp (-(far (psi K θ j') (hang s L) L' / K ^ (j' + 1))) * prodL v L') =
            ENNReal.ofReal ((∑ j' ∈ range j, exp 3 *
              exp (-(far (psi K θ j') (hang s L) L' / K ^ (j' + 1)))) * prodL v L') := by
          have h5 : ∀ j' ∈ range j, 0 ≤ exp 3 *
              exp (-(far (psi K θ j') (hang s L) L' / K ^ (j' + 1))) * prodL v L' := fun _ _ =>
            mul_nonneg (mul_pos (exp_pos _) (exp_pos _)).le hw'
          rw [sum_mul, ENNReal.ofReal_sum_of_nonneg h5]
          refine sum_congr rfl fun j' _ => ?_
          rw [← ENNReal.ofReal_mul (exp_pos _).le, mul_assoc]
        have h4 : 0 ≤ ∑ j' ∈ range j, exp 3 *
            exp (-(far (psi K θ j') (hang s L) L' / K ^ (j' + 1))) :=
          sum_nonneg fun _ _ => (mul_pos (exp_pos _) (exp_pos _)).le
        rw [h3, prodL_mul, prodL_exp, prodL_append,
          ← ENNReal.ofReal_mul (mul_nonneg (exp_pos _).le hw), ← ENNReal.ofReal_mul hw,
          ← ENNReal.ofReal_add (mul_nonneg (mul_nonneg (exp_pos _).le hw) hw')
            (mul_nonneg hw (mul_nonneg h4 hw'))]
        refine ENNReal.ofReal_le_ofReal (h2.trans (le_of_eq ?_))
        ring
      have hinner : ∀ L : List (Bool × BinaryTree Unit),
          lmean b (fun L' => ENNReal.ofReal
            (exp (-(far (psi K θ j) s (L ++ L') / K ^ (j + 1))) * prodL v (L ++ L'))) ≤
          ENNReal.ofReal (prodL (fun t => exp (-(psi K θ j t / K ^ (j + 1))) * v t) L) *
              av v ^ b +
            ENNReal.ofReal (prodL v L) * ∑ j' ∈ range j, ENNReal.ofReal (exp 3) *
              ENNReal.ofReal (2 * exp (-(b * K⁻¹ ^ (j' + 1) / 16))) := by
        intro L
        refine (lmean_mono b fun L' hL' => hpt L L' hL').trans ?_
        rw [lmean_add, lmean_mul_left, lmean_mul_left, lmean_prodL hv0, lmean_sum]
        refine add_le_add le_rfl (mul_le_mul' le_rfl (sum_le_sum fun j' hj' => ?_))
        rw [lmean_mul_left]
        rw [mem_range] at hj'
        exact mul_le_mul' le_rfl (ih j' hj' (by omega) b (hang s L))
      have hf0 : ∀ t, 0 ≤ exp (-(psi K θ j t / K ^ (j + 1))) * v t := fun t =>
        mul_nonneg (exp_pos _).le (hv0 t)
      conv_lhs => rw [hab]
      rw [lmean_append]
      refine (lmean_mono a fun L _ => hinner L).trans ?_
      rw [lmean_add, lmean_mul_right, lmean_mul_right, lmean_prodL hf0, lmean_prodL hv0, mul_sum]
      calc _ ≤ ENNReal.ofReal (exp (-(i * q / 16))) +
            ∑ j' ∈ range j, ENNReal.ofReal ((1 / 2) ^ (j - j') * exp (-(i * q / 16))) :=
            add_le_add hfirst (sum_le_sum hsecond)
        _ = ENNReal.ofReal (exp (-(i * q / 16)) +
              (∑ j' ∈ range j, (1 / 2) ^ (j - j')) * exp (-(i * q / 16))) := by
            have h1 : ∀ j' ∈ range j, 0 ≤ (1 / 2 : ℝ) ^ (j - j') * exp (-(i * q / 16)) :=
              fun j' _ => by positivity
            rw [← ENNReal.ofReal_sum_of_nonneg h1, ← sum_mul,
              ← ENNReal.ofReal_add (exp_pos _).le]
            exact mul_nonneg (sum_nonneg fun _ _ => by positivity) (exp_pos _).le
        _ ≤ ENNReal.ofReal (2 * exp (-(i * q / 16))) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have h1 := mul_le_mul_of_nonneg_right (sum_half_le j) (exp_pos (-(i * q / 16))).le
            linarith

end Decay

section Green

variable {K θ l : ℝ}

/-- The sum over all lengths of the lists, with the factors `κ ^ i`. -/
noncomputable def green (K θ : ℝ) (v : BinaryTree Unit → ℝ) (k : ℕ) (κ : ℝ)
    (s : BinaryTree Unit) : ℝ≥0∞ :=
  ∑' i, ENNReal.ofReal κ ^ i * lmean i fun L => ENNReal.ofReal
    (exp (-(far (psi K θ k) s L / K ^ (k + 1))) * prodL v L)

/-- **The equation at the first joined tree.** -/
theorem green_eq {v : BinaryTree Unit → ℝ} (hv : ∀ t, 0 ≤ v t) (k : ℕ) (κ : ℝ)
    (s : BinaryTree Unit) :
    green K θ v k κ s = 1 + ENNReal.ofReal κ * mix fun p =>
      ENNReal.ofReal (exp (-(putDrop (psi K θ k) s p / K ^ (k + 1))) * v p.2) *
        green K θ v k κ (put s p) := by
  have h0 : ENNReal.ofReal κ ^ 0 * lmean 0 (fun L => ENNReal.ofReal
      (exp (-(far (psi K θ k) s L / K ^ (k + 1))) * prodL v L)) = 1 := by
    rw [pow_zero, one_mul, lmean_zero, far_nil, zero_div, neg_zero, exp_zero, prodL, one_mul,
      ENNReal.ofReal_one]
  have hstep : ∀ i, ENNReal.ofReal κ ^ (i + 1) * lmean (i + 1) (fun L => ENNReal.ofReal
      (exp (-(far (psi K θ k) s L / K ^ (k + 1))) * prodL v L)) =
      ENNReal.ofReal κ * mix fun p =>
        ENNReal.ofReal (exp (-(putDrop (psi K θ k) s p / K ^ (k + 1))) * v p.2) *
          (ENNReal.ofReal κ ^ i * lmean i fun L => ENNReal.ofReal
            (exp (-(far (psi K θ k) (put s p) L / K ^ (k + 1))) * prodL v L)) := by
    intro i
    rw [lmean_succ, pow_succ', mul_assoc, ← mix_mul_left]
    congr 1
    refine mix_congr fun p => ?_
    rw [mul_left_comm, ← lmean_mul_left i (ENNReal.ofReal
      (exp (-(putDrop (psi K θ k) s p / K ^ (k + 1))) * v p.2))]
    refine congrArg (ENNReal.ofReal κ ^ i * ·) (congrArg (lmean i) (funext fun L => ?_))
    rw [← ENNReal.ofReal_mul (mul_nonneg (exp_pos _).le (hv p.2)), far_cons, prodL, add_div,
      neg_add, exp_add]
    congr 1
    ring
  rw [green, tsum_eq_zero_add' ENNReal.summable, h0, tsum_congr hstep, ENNReal.tsum_mul_left,
    ← mix_tsum]
  exact congrArg (1 + ENNReal.ofReal κ * ·) (mix_congr fun p => ENNReal.tsum_mul_left)

/-- The sum is bounded by a geometric series. -/
theorem green_le (hp : Params K θ l) {v : BinaryTree Unit → ℝ} (hv : ∀ t, 1 ≤ v t) {k : ℕ}
    (hv1 : av (fun t => v t - 1) ≤ ENNReal.ofReal (K⁻¹ ^ (k + 1) / 100)) {κ c : ℝ} (hκ : 0 ≤ κ)
    (hc : 0 < c) (hκc : κ * exp (-(K⁻¹ ^ (k + 1) / 16)) ≤ 1 - c) (s : BinaryTree Unit) :
    green K θ v k κ s ≤ ENNReal.ofReal (2 / c) := by
  obtain ⟨r, hr⟩ : ∃ r, κ * exp (-(K⁻¹ ^ (k + 1) / 16)) = r := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by
    rw [← hr]
    exact mul_nonneg hκ (exp_pos _).le
  rw [hr] at hκc
  have h1 : ∀ i : ℕ, ENNReal.ofReal κ ^ i * lmean i (fun L => ENNReal.ofReal
      (exp (-(far (psi K θ k) s L / K ^ (k + 1))) * prodL v L)) ≤
      ENNReal.ofReal 2 * ENNReal.ofReal (1 - c) ^ i := by
    intro i
    refine (mul_le_mul' le_rfl (decay_list hp hv hv1 k le_rfl i s)).trans ?_
    rw [← ENNReal.ofReal_pow hκ, ← ENNReal.ofReal_mul (pow_nonneg hκ i),
      ← ENNReal.ofReal_pow (hr0.trans hκc), ← ENNReal.ofReal_mul two_pos.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : κ ^ i * (2 * exp (-(i * K⁻¹ ^ (k + 1) / 16))) = 2 * r ^ i := by
      rw [← hr, mul_pow, ← exp_nat_mul, show (i : ℝ) * -(K⁻¹ ^ (k + 1) / 16) =
        -(i * K⁻¹ ^ (k + 1) / 16) by ring]
      ring
    rw [h2]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0 hκc i) two_pos.le
  refine (ENNReal.tsum_le_tsum h1).trans (le_of_eq ?_)
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ (hr0.trans hκc), sub_sub_cancel, ← ENNReal.ofReal_inv_of_pos hc,
    ← ENNReal.ofReal_mul two_pos.le, div_eq_mul_inv]

theorem one_le_green {v : BinaryTree Unit → ℝ} (hv : ∀ t, 0 ≤ v t) (k : ℕ) (κ : ℝ)
    (s : BinaryTree Unit) : 1 ≤ green K θ v k κ s := by
  rw [green_eq hv]
  exact le_self_add

end Green

end SlowWalksOnTriangulations.Power
