/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Means
public import KExclusionFlux.KExclusion.Numbers.Start
public import KExclusionFlux.KExclusion.Numbers.Whole
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt

/-!
# Moments of distances, uniformly in the time

K-exclusion starts from the even heights `i ↦ u * i`, with `0 ≤ u ≤ K`, and the places from `-m` to
`m` have clocks.  `distance_moments`: for every `n` there is a constant `C`, which depends only on
`K` and `n`, such that at every time `t ≥ 0` and for all places `z` and all `k ≥ 1` the mean of

`|h (z + k) - h z - u * k| ^ n`

is at most `C * √k ^ n + ε`, as soon as `m` is large enough.  How large depends on `u`, `z`, `k` and
`ε` and on a bound for the times, the constant does not.

The steps:

* `rate_bounds`: for a small exponent `s` the number in `expo_le` is at most
  `exp (p * s + 9 * ((K + 1) * s) ^ 2)`, where `p` is the density.
* `mirror`: the reflection `h ↦ (q ↦ h (-q) + K * q)` exchanges particles and holes, and left and
  right.  It turns K-exclusion into itself and the density `p` into `K - p`.  So the bound for
  positive exponents gives one for negative exponents (`row_mean_le`).
* With an exponent of the size of `1 / √k` both together bound all moments (`pow_le_exp`).
* The heights `u * i` differ from every whole start with nearly the same density by at most two on
  the places that matter, and they do so after any rings (`abs_after_sub_le_on`).
-/

@[expose] public section

set_option autoImplicit false

open Finset (Ico Icc range)
open scoped Nat

namespace KExclusionFlux.KExclusion.Numbers

open Growth Growth.Rings

/-! ### Small exponents -/

theorem exp_rate_le {s : ℝ} (hs : 0 ≤ s) (hs' : 16 * s ≤ 1) :
    (Real.exp s - 1) * Real.exp (3 * s) ≤ s + 5 * s ^ 2 := by
  have h₀ : |s| ≤ 1 := by
    rw [abs_of_nonneg hs]
    linarith
  have h₁ : |3 * s| ≤ 1 := by
    rw [abs_of_nonneg (show 0 ≤ 3 * s by linarith)]
    linarith
  have h₂ := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le h₀)).2
  have h₃ := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le h₁)).2
  have h₄ : Real.exp s - 1 ≤ s + s ^ 2 := by linarith
  have h₅ : Real.exp (3 * s) ≤ 1 + 3 * s + 9 * s ^ 2 := by linarith
  have h₆ : 0 ≤ s ^ 2 * (1 - 16 * s) := mul_nonneg (sq_nonneg s) (by linarith)
  have h₇ : 0 ≤ s ^ 3 * (1 - 16 * s) := mul_nonneg (pow_nonneg hs 3) (by linarith)
  have h₈ : 0 ≤ s ^ 3 := pow_nonneg hs 3
  refine (mul_le_mul h₄ h₅ (Real.exp_pos _).le (add_nonneg hs (sq_nonneg s))).trans ?_
  linarith

/-- **The number in `expo_le`, for a small exponent.** -/
theorem rate_bounds {K p s : ℝ} (hp : 0 ≤ p) (hpK : p ≤ K) (hs : 0 ≤ s)
    (hsK : 16 * ((K + 1) * s) ≤ 1) :
    (K + 1) * ((Real.exp s - 1) * Real.exp (3 * s)) ≤ 1 / 4 ∧
      Real.exp (-s) / (1 - (p + 1) * ((Real.exp s - 1) * Real.exp (3 * s))) ≤
        Real.exp (p * s + 9 * ((K + 1) * s) ^ 2) := by
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = (K + 1) * s := ⟨_, rfl⟩
  rw [← hw] at hsK ⊢
  have hK : 0 ≤ K := hp.trans hpK
  have hsw : s ≤ w := by
    rw [hw]
    exact le_mul_of_one_le_left hs (by linarith)
  have hw₀ : 0 ≤ w := hs.trans hsw
  have hpw : (p + 1) * s ≤ w := by
    rw [hw]
    exact mul_le_mul_of_nonneg_right (by linarith) hs
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = (Real.exp s - 1) * Real.exp (3 * s) := ⟨_, rfl⟩
  have hκ₀ : 0 ≤ κ := by
    rw [hκ]
    exact mul_nonneg (exp_sub_one_nonneg hs) (Real.exp_pos _).le
  have hκ₁ : κ ≤ s + 5 * s ^ 2 := by
    rw [hκ]
    exact exp_rate_le hs (by linarith)
  have hss : s * s ≤ w * s := mul_le_mul_of_nonneg_right hsw hs
  have hws : w * s ≤ w * w := mul_le_mul_of_nonneg_left hsw hw₀
  have hww : 16 * (w * w) ≤ w := by
    have := mul_le_mul_of_nonneg_right hsK hw₀
    linarith
  have hK₁ : (K + 1) * κ ≤ w + 5 * (w * w) := by
    have a₁ := mul_le_mul_of_nonneg_left hκ₁ (show 0 ≤ K + 1 by linarith)
    have a₂ : (K + 1) * (s + 5 * s ^ 2) = w + 5 * (w * s) := by
      rw [hw]
      ring
    linarith
  rw [← hκ]
  refine ⟨by linarith, ?_⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = (p + 1) * κ := ⟨_, rfl⟩
  have hθ₀ : 0 ≤ θ := by
    rw [hθ]
    exact mul_nonneg (by linarith) hκ₀
  have hθ₁ : θ ≤ (p + 1) * s + 5 * (w * w) := by
    have a₁ := mul_le_mul_of_nonneg_left hκ₁ (show 0 ≤ p + 1 by linarith)
    have a₂ := mul_le_mul_of_nonneg_right hpw hs
    have a₃ : (p + 1) * (s + 5 * s ^ 2) = (p + 1) * s + 5 * ((p + 1) * s * s) := by ring
    rw [hθ]
    linarith
  have hθ₂ : θ ≤ 21 / 16 * w := by linarith
  have hθ₃ : θ * θ ≤ 2 * (w * w) := by
    have a₁ := mul_le_mul hθ₂ hθ₂ hθ₀ (by linarith)
    have a₂ : 21 / 16 * w * (21 / 16 * w) = 441 / 256 * (w * w) := by ring
    have a₃ := mul_nonneg hw₀ hw₀
    linarith
  have hθ₄ : θ ≤ 1 / 4 := by linarith
  rw [← hθ, div_le_iff₀ (show 0 < 1 - θ by linarith)]
  have h₁ : 1 + θ + 2 * (θ * θ) ≤ Real.exp ((p + 1) * s + 9 * w ^ 2) := by
    have a₁ := Real.add_one_le_exp (θ + 2 * (θ * θ))
    have a₂ : θ + 2 * (θ * θ) ≤ (p + 1) * s + 9 * w ^ 2 := by
      rw [sq]
      linarith
    have a₃ := Real.exp_le_exp.2 a₂
    linarith
  have h₂ : Real.exp (p * s + 9 * w ^ 2) =
      Real.exp (-s) * Real.exp ((p + 1) * s + 9 * w ^ 2) := by
    rw [← Real.exp_add]
    exact congrArg Real.exp (by ring)
  have h₃ : 1 ≤ (1 + θ + 2 * (θ * θ)) * (1 - θ) := by
    have a₁ := mul_nonneg (mul_nonneg hθ₀ hθ₀) (show 0 ≤ 1 - 2 * θ by linarith)
    have a₂ : (1 + θ + 2 * (θ * θ)) * (1 - θ) = 1 + θ * θ * (1 - 2 * θ) := by ring
    linarith
  rw [h₂, mul_assoc]
  exact le_mul_of_one_le_right (Real.exp_pos _).le
    (h₃.trans (mul_le_mul_of_nonneg_right h₁ (by linarith)))

/-- Powers are bounded by the exponential functions for both signs. -/
theorem pow_le_exp {s : ℝ} (hs : 0 < s) (x : ℝ) (n : ℕ) :
    (|x| + 5) ^ n ≤
      n ! / s ^ n * Real.exp (5 * s) * (Real.exp (s * x) + Real.exp (-(s * x))) := by
  have h₁ : 0 ≤ s * (|x| + 5) := mul_nonneg hs.le (add_nonneg (abs_nonneg x) (by norm_num))
  have h₂ := Real.pow_div_factorial_le_exp _ h₁ n
  have h₃ : Real.exp (s * (|x| + 5)) = Real.exp (5 * s) * Real.exp |s * x| := by
    rw [← Real.exp_add, abs_mul, abs_of_pos hs]
    exact congrArg Real.exp (by ring)
  have h₄ : Real.exp (s * (|x| + 5)) ≤
      Real.exp (5 * s) * (Real.exp (s * x) + Real.exp (-(s * x))) := by
    rw [h₃]
    exact mul_le_mul_of_nonneg_left (Real.exp_abs_le _) (Real.exp_pos _).le
  have hn : (0 : ℝ) < n ! := Nat.cast_pos.2 n.factorial_pos
  have h₅ := (div_le_iff₀ hn).1 (h₂.trans h₄)
  rw [mul_pow] at h₅
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hs n)]
  linarith

/-! ### The reflection -/

/-- The reflection: left and right, and particles and holes, are exchanged. -/
def mirror (K : ℕ) (h : ℤ → ℤ) : ℤ → ℤ := fun q ↦ h (-q) + K * q

theorem mirror_apply (K : ℕ) (h : ℤ → ℤ) (q : ℤ) : mirror K h q = h (-q) + K * q :=
  rfl

theorem exclusionStep_mirror (K : ℕ) (a b c t : ℤ) :
    exclusionStep K (c + t - K) (b + t) (a + t + K) = exclusionStep K a b c + t := by
  unfold exclusionStep
  omega

theorem ringAt_mirror (K : ℕ) (h : ℤ → ℤ) (k : ℤ) :
    (Rule.exclusion K).ringAt (-k) (mirror K h) = mirror K ((Rule.exclusion K).ringAt k h) := by
  funext q
  by_cases hq : q = -k
  · have e₁ : mirror K h (-k - 1) = h (k + 1) + K * -k - K := by
      rw [mirror_apply, show -(-k - 1) = k + 1 by ring]
      ring
    have e₂ : mirror K h (-k) = h k + K * -k := by rw [mirror_apply, neg_neg]
    have e₃ : mirror K h (-k + 1) = h (k - 1) + K * -k + K := by
      rw [mirror_apply, show -(-k + 1) = k - 1 by ring]
      ring
    have e₄ : mirror K ((Rule.exclusion K).ringAt k h) (-k) =
        exclusionStep K (h (k - 1)) (h k) (h (k + 1)) + K * -k := by
      rw [mirror_apply, neg_neg]
      exact congrArg (fun x : ℤ ↦ x + K * -k) (Rule.ring_self (Rule.exclusion K) k h)
    rw [hq, e₄, Rule.ring_self, e₁, e₂, e₃]
    exact exclusionStep_mirror K _ _ _ _
  · rw [Rule.ring_ne _ hq, mirror_apply, mirror_apply, Rule.ring_ne _ (show -q ≠ k by omega)]

theorem isRow_mirror {K : ℕ} {h : ℤ → ℤ} (hh : IsRow K h) : IsRow K (mirror K h) := by
  have h₁ : ∀ q, h (-(q + 1)) ≤ h (-q) := fun q ↦ hh.up (show -(q + 1) ≤ -q by omega)
  have h₂ : ∀ q, h (-q) ≤ h (-(q + 1)) + K := fun q ↦ by
    have := hh.room (-(q + 1))
    rwa [show -(q + 1) + 1 = -q by ring] at this
  refine ⟨monotone_int_of_le_succ fun q ↦ ?_, fun q ↦ ?_⟩
  · rw [mirror_apply, mirror_apply, mul_add, mul_one]
    linarith [h₂ q]
  · rw [mirror_apply, mirror_apply, mul_add, mul_one]
    linarith [h₁ q]

/-- The reflection of rows. -/
def mirrorRow (K : ℕ) (h : {h : ℤ → ℤ // IsRow K h}) : {h : ℤ → ℤ // IsRow K h} :=
  ⟨mirror K h.1, isRow_mirror h.2⟩

/-- The reflection of the places. -/
def negOn {S : Finset ℤ} (hS : ∀ i ∈ S, -i ∈ S) : S ≃ S where
  toFun i := ⟨-(i : ℤ), hS i i.2⟩
  invFun i := ⟨-(i : ℤ), hS i i.2⟩
  left_inv i := Subtype.ext (neg_neg (i : ℤ))
  right_inv i := Subtype.ext (neg_neg (i : ℤ))

section Mean

variable {K c N : ℕ}

theorem mirror_start (hN : 0 < N) (hc : c ≤ K * N) (l : ℕ) :
    mirror K (start c N l) = start (K * N - c) N l := by
  funext q
  have hN' : (N : ℤ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have e : ((K * N - c : ℕ) : ℤ) * q + l = (c : ℤ) * -q + l + K * q * N := by
    rw [Nat.cast_sub hc, Nat.cast_mul]
    ring
  rw [mirror_apply]
  unfold start
  rw [e, Int.add_mul_ediv_right _ _ hN']

/-- The mean for the density `K - p` and the exponent `s` is one for the density `p` and the
exponent `-s`, for the reflected places. -/
theorem semi_mirror {S : Finset ℤ} (hS : ∀ i ∈ S, -i ∈ S) (hN : 0 < N) (hc : c ≤ K * N)
    (hc' : K * N - c ≤ K * N) (T s : ℝ) (k : ℕ) (b : ℤ) (l : ℕ) :
    (row K S).semi T (fun g ↦ Real.exp (s * ((g.1 (-b - k + k) - g.1 (-b - k) : ℤ) : ℝ)))
      (startRow hN hc' l) = Real.exp (s * (K * k)) * (row K S).semi T
        (fun g ↦ Real.exp (-(s * ((g.1 (b + k) - g.1 b : ℤ) : ℝ)))) (startRow hN hc l) := by
  have e₁ : startRow hN hc' l = mirrorRow K (startRow hN hc l) :=
    Subtype.ext (mirror_start hN hc l).symm
  have e₂ : ∀ g : {h : ℤ → ℤ // IsRow K h},
      Real.exp (s * (((mirrorRow K g).1 (-b - k + k) - (mirrorRow K g).1 (-b - k) : ℤ) : ℝ)) =
        Real.exp (s * (K * k)) * Real.exp (-(s * ((g.1 (b + k) - g.1 b : ℤ) : ℝ))) := by
    intro g
    have h₁ : (mirrorRow K g).1 (-b - k + k) = g.1 b + K * -b := by
      rw [sub_add_cancel]
      exact (mirror_apply K g.1 (-b)).trans (by rw [neg_neg])
    have h₂ : (mirrorRow K g).1 (-b - k) = g.1 (b + k) + K * (-b - k) :=
      (mirror_apply K g.1 (-b - k)).trans (by rw [show -(-b - (k : ℤ)) = b + k by ring])
    rw [h₁, h₂, ← Real.exp_add]
    refine congrArg Real.exp ?_
    push_cast
    ring
  rw [e₁, semi_symm (R := row K S) (e := negOn hS) (σ := mirrorRow K) (fun _ ↦ rfl)
    (fun i g ↦ Subtype.ext (ringAt_mirror K g.1 i)), ← Variance.semi_mul_left]
  exact congrArg (fun f ↦ (row K S).semi T f (startRow hN hc l)) (funext e₂)

/-! ### Both signs -/

theorem expo_le_rate (K k : ℕ) (T₀ : ℝ) {s : ℝ} (hs : 0 ≤ s)
    (hsK : 16 * (((K : ℝ) + 1) * s) ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T : ℝ}, 0 ≤ T → T ≤ T₀ → ∀ {c N : ℕ} (hN : 0 < N) (hc : c ≤ K * N)
      {S : Finset ℤ} {m n a : ℤ},
      S = Ico (m + 1) n → m < a → a + (k : ℤ) ≤ n → expo hN hc S T s k a ≤
        Real.exp (k * ((c : ℝ) / N * s + 9 * (((K : ℝ) + 1) * s) ^ 2)) +
          C / ((a - m : ℤ) : ℝ) := by
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  obtain ⟨C, hC, h₁⟩ := expo_le (K := K) T₀ hs (rate_bounds (p := 0) le_rfl hK hs hsK).1 k
  refine ⟨C, hC, ?_⟩
  intro T hT hT₀ c N hN hc S m n a hS hma han
  refine (h₁ hT hT₀ hN hc hS hma han).trans (add_le_add ?_ le_rfl)
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hp : (0 : ℝ) ≤ (c : ℝ) / N := by positivity
  have hpK : (c : ℝ) / N ≤ K := by
    rw [div_le_iff₀ hN']
    exact_mod_cast hc
  obtain ⟨h₂, h₃⟩ := rate_bounds hp hpK hs hsK
  have hκ : 0 ≤ (Real.exp s - 1) * Real.exp (3 * s) :=
    mul_nonneg (exp_sub_one_nonneg hs) (Real.exp_pos _).le
  have h₄ : ((c : ℝ) / N + 1) * ((Real.exp s - 1) * Real.exp (3 * s)) ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_right (by linarith) hκ).trans h₂
  rw [Real.exp_natCast_mul k]
  exact pow_le_pow_left₀ (div_nonneg (Real.exp_pos _).le (by linarith)) h₃ k

/-- **Both signs.**  The mean of `exp (s * x) + exp (-(s * x))`, where `x` is the distance less its
expected value, added up over the starts. -/
theorem row_mean_le (K k : ℕ) (T₀ : ℝ) {s : ℝ} (hs : 0 ≤ s)
    (hsK : 16 * (((K : ℝ) + 1) * s) ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T : ℝ}, 0 ≤ T → T ≤ T₀ → ∀ {c N : ℕ} (hN : 0 < N) (hc : c ≤ K * N)
      {z M D : ℤ},
      0 < D → D ≤ M + 1 + z → D ≤ M + 1 - z - k → z + k ≤ M + 1 → -z ≤ M + 1 →
        ∑ l ∈ range N, (row K (Icc (-M) M)).semi T
          (fun g ↦ Real.exp (s * (((g.1 (z + k) - g.1 z : ℤ) : ℝ) - (c : ℝ) / N * k)) +
            Real.exp (-(s * (((g.1 (z + k) - g.1 z : ℤ) : ℝ) - (c : ℝ) / N * k))))
              (startRow hN hc l) ≤
          N * (2 * Real.exp (k * (9 * (((K : ℝ) + 1) * s) ^ 2)) + 2 * (C / (D : ℝ))) := by
  obtain ⟨C, hC, h₁⟩ := expo_le_rate K k T₀ hs hsK
  refine ⟨C, hC, ?_⟩
  intro T hT hT₀ c N hN hc z M D hD hD₁ hD₂ hz₁ hz₂
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hc' : K * N - c ≤ K * N := Nat.sub_le _ _
  obtain ⟨S, hS⟩ : ∃ S : Finset ℤ, S = Icc (-M) M := ⟨_, rfl⟩
  have hS₁ : S = Ico (-M - 1 + 1) (M + 1) := by
    rw [hS]
    ext i
    rw [Finset.mem_Icc, Finset.mem_Ico]
    omega
  have hS₂ : ∀ i ∈ S, -i ∈ S := by
    intro i hi
    rw [hS, Finset.mem_Icc] at hi ⊢
    omega
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = (c : ℝ) / N := ⟨_, rfl⟩
  have hp₀ : 0 ≤ p := by
    rw [hp]
    positivity
  have hpK : p ≤ K := by
    rw [hp, div_le_iff₀ hN']
    exact_mod_cast hc
  have hp' : ((K * N - c : ℕ) : ℝ) / N = K - p := by
    rw [hp, Nat.cast_sub hc, Nat.cast_mul, sub_div, mul_div_cancel_right₀ _ hN'.ne']
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp (k * (9 * (((K : ℝ) + 1) * s) ^ 2)) := ⟨_, rfl⟩
  have hD' : (0 : ℝ) < D := Int.cast_pos.2 hD
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  -- one sign
  have small : ∀ {x q y A : ℝ} {d : ℤ}, 0 ≤ q → D ≤ d →
      x ≤ Real.exp (k * (q * s + 9 * (((K : ℝ) + 1) * s) ^ 2)) + C / (d : ℝ) →
        A = Real.exp (-(s * (q * k))) * (N * x) → y = A → y ≤ N * (E + C / (D : ℝ)) := by
    intro x q y A d hq hd hx hA hy
    have a₁ : Real.exp (-(s * (q * k))) ≤ 1 :=
      Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hs (mul_nonneg hq hk)))
    have a₂ : C / (d : ℝ) ≤ C / (D : ℝ) :=
      div_le_div_of_nonneg_left hC hD' (Int.cast_le.2 hd)
    have a₃ : Real.exp (-(s * (q * k))) *
        Real.exp (k * (q * s + 9 * (((K : ℝ) + 1) * s) ^ 2)) = E := by
      rw [hE, ← Real.exp_add]
      exact congrArg Real.exp (by ring)
    have a₄ := mul_le_mul_of_nonneg_left (hx.trans (add_le_add le_rfl a₂))
      (Real.exp_pos (-(s * (q * k)))).le
    have a₅ : Real.exp (-(s * (q * k))) * (C / (D : ℝ)) ≤ C / (D : ℝ) :=
      mul_le_of_le_one_left (div_nonneg hC hD'.le) a₁
    rw [mul_add, a₃] at a₄
    have a₆ := mul_le_mul_of_nonneg_left (a₄.trans (add_le_add le_rfl a₅)) hN'.le
    rw [hy, hA]
    exact (le_of_eq (by ring)).trans a₆
  have total : ∀ {c' : ℕ} (hc₂ : c' ≤ K * N) (a : ℤ), ∑ l ∈ range N, (row K S).semi T
      (fun g ↦ Real.exp (s * ((g.1 (a + k) - g.1 a : ℤ) : ℝ))) (startRow hN hc₂ l) =
        N * expo hN hc₂ S T s k a := fun hc₂ a ↦ by
    rw [expo, mul_div_cancel₀ _ hN'.ne']
  -- the positive sign
  have up : ∑ l ∈ range N, (row K S).semi T
      (fun g ↦ Real.exp (s * (((g.1 (z + k) - g.1 z : ℤ) : ℝ) - p * k))) (startRow hN hc l) ≤
        N * (E + C / (D : ℝ)) := by
    refine small (x := expo hN hc S T s k z) (d := z - (-M - 1)) hp₀ (by omega) ?_ rfl ?_
    · rw [hp]
      exact h₁ hT hT₀ hN hc hS₁ (by omega) hz₁
    · rw [← total, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [← Variance.semi_mul_left]
      refine congrArg (fun f ↦ (row K S).semi T f (startRow hN hc l)) (funext fun g ↦ ?_)
      rw [← Real.exp_add]
      exact congrArg Real.exp (by ring)
  -- the negative sign
  have down : ∑ l ∈ range N, (row K S).semi T
      (fun g ↦ Real.exp (-(s * (((g.1 (z + k) - g.1 z : ℤ) : ℝ) - p * k)))) (startRow hN hc l) ≤
        N * (E + C / (D : ℝ)) := by
    refine small (x := expo hN hc' S T s k (-z - k)) (q := K - p) (d := -z - k - (-M - 1))
      (sub_nonneg.2 hpK) (by omega) ?_ rfl ?_
    · rw [← hp']
      exact h₁ hT hT₀ hN hc' hS₁ (by omega) (by omega)
    · rw [← total, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [semi_mirror hS₂ hN hc hc', ← mul_assoc, ← Real.exp_add, ← Variance.semi_mul_left]
      refine congrArg (fun f ↦ (row K S).semi T f (startRow hN hc l)) (funext fun g ↦ ?_)
      rw [← Real.exp_add]
      exact congrArg Real.exp (by ring)
  rw [← hS, ← hp, ← hE]
  have t₁ : (row K S).Tame fun g ↦
      Real.exp (s * (((g.1 (z + k) - g.1 z : ℤ) : ℝ) - p * k)) :=
    tame_of_bounded (M := Real.exp (s * (K * k - p * k))) fun g ↦ by
      have a₁ : ((g.1 (z + k) - g.1 z : ℤ) : ℝ) ≤ (K : ℝ) * k := by
        exact_mod_cast (g.2.sub_mem z k).2
      rw [Real.abs_exp]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) hs)
  have t₂ : (row K S).Tame fun g ↦
      Real.exp (-(s * (((g.1 (z + k) - g.1 z : ℤ) : ℝ) - p * k))) :=
    tame_of_bounded (M := Real.exp (s * (p * k))) fun g ↦ by
      have a₁ : (0 : ℝ) ≤ ((g.1 (z + k) - g.1 z : ℤ) : ℝ) := by
        exact_mod_cast (g.2.sub_mem z k).1
      have a₂ := mul_nonneg hs a₁
      rw [Real.abs_exp]
      exact Real.exp_le_exp.2 (by linarith)
  have h₂ : ∀ l ∈ range N, (row K S).semi T
      (fun g ↦ Real.exp (s * (((g.1 (z + k) - g.1 z : ℤ) : ℝ) - p * k)) +
        Real.exp (-(s * (((g.1 (z + k) - g.1 z : ℤ) : ℝ) - p * k)))) (startRow hN hc l) =
      (row K S).semi T (fun g ↦ Real.exp (s * (((g.1 (z + k) - g.1 z : ℤ) : ℝ) - p * k)))
        (startRow hN hc l) + (row K S).semi T
          (fun g ↦ Real.exp (-(s * (((g.1 (z + k) - g.1 z : ℤ) : ℝ) - p * k))))
            (startRow hN hc l) := fun l _ ↦ Variance.semi_add_fun t₁ t₂ T _
  rw [Finset.sum_congr rfl h₂, Finset.sum_add_distrib]
  exact (add_le_add up down).trans_eq (by ring)

end Mean

/-! ### From whole starts to `u * i` -/

/-- Two profiles that differ by at most `c` on the places from `-M - 1` to `M + 1` do so for ever,
if only places from `-M` to `M` ring. -/
theorem abs_after_sub_le_on (K : ℝ) {M : ℤ} {c : ℝ} (L : List ℤ) :
    ∀ {h g : ℤ → ℝ}, (∀ i ∈ L, -M ≤ i ∧ i ≤ M) →
      (∀ x, -M - 1 ≤ x → x ≤ M + 1 → |h x - g x| ≤ c) →
        ∀ x, -M - 1 ≤ x → x ≤ M + 1 → |after K L h x - after K L g x| ≤ c := by
  induction L with
  | nil => exact fun _ hc ↦ hc
  | cons i L ih =>
    intro h g hL hc
    obtain ⟨hi₁, hi₂⟩ := hL i List.mem_cons_self
    refine ih (h := ringAt K i h) (g := ringAt K i g)
      (fun j hj ↦ hL j (List.mem_cons_of_mem i hj)) fun x hx₁ hx₂ ↦ ?_
    by_cases hx : x = i
    · have a₁ := abs_sub_le_iff.1 (hc i (by omega) (by omega))
      have a₂ := abs_sub_le_iff.1 (hc (i + 1) (by omega) (by omega))
      have a₃ := abs_sub_le_iff.1 (hc (i - 1) (by omega) (by omega))
      rw [hx, ringAt_same, ringAt_same]
      exact abs_sub_le_iff.2 ⟨raised_sub_le a₁.1 a₂.1 a₃.1, raised_sub_le a₁.2 a₂.2 a₃.2⟩
    · rw [ringAt_of_ne K hx, ringAt_of_ne K hx]
      exact hc x hx₁ hx₂

theorem IsRow.admissible {K : ℕ} {h : ℤ → ℤ} (hh : IsRow K h) :
    Admissible (K : ℝ) fun x ↦ (h x : ℝ) := by
  refine ⟨fun x y hxy ↦ Int.cast_le.2 (hh.up hxy), monotone_int_of_le_succ fun x ↦ ?_⟩
  have h₁ : (h (x + 1) : ℝ) ≤ h x + K := by exact_mod_cast hh.room x
  push_cast
  linarith

/-- The heights `u * i` and the whole starts with the density `⌊u * N⌋₊ / N` differ by at most two
up to the distance `N`. -/
theorem abs_sub_start_le {u : ℝ} {N : ℕ} (hN : 0 < N) {c l : ℕ} (hl : l < N)
    (h₁ : (c : ℝ) ≤ u * N) (h₂ : u * N ≤ c + 1) {x : ℤ} (hx₁ : -(N : ℤ) ≤ x) (hx₂ : x ≤ N) :
    |u * x - (start c N l x : ℝ)| ≤ 2 := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  obtain ⟨h₃, h₄⟩ := start_spec (c := c) hN l x
  have h₃' : (start c N l x : ℝ) * N ≤ (c : ℝ) * x + l := by exact_mod_cast h₃
  have h₄' : (c : ℝ) * x + l < ((start c N l x : ℝ) + 1) * N := by exact_mod_cast h₄
  have hl' : (l : ℝ) ≤ N := Nat.cast_le.2 hl.le
  have hl₀ : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hx₁' : -(N : ℝ) ≤ x := by exact_mod_cast hx₁
  have hx₂' : (x : ℝ) ≤ N := by exact_mod_cast hx₂
  have h₅ : |(u * N - c) * (x : ℝ)| ≤ 1 * N := by
    rw [abs_mul]
    refine mul_le_mul ?_ (abs_le.2 ⟨hx₁', hx₂'⟩) (abs_nonneg _) zero_le_one
    exact abs_le.2 ⟨by linarith, by linarith⟩
  obtain ⟨h₆, h₇⟩ := abs_le.1 h₅
  refine abs_le.2 ⟨le_of_mul_le_mul_right ?_ hN', le_of_mul_le_mul_right ?_ hN'⟩
  · linarith
  · linarith

/-- **One whole start.**  The mean for the start `u * i` in a box is bounded by a mean of
exponential functions for any whole start of nearly the same density. -/
theorem box_le_row {K : ℕ} {u t s : ℝ} (ht : 0 ≤ t) (hs : 0 < s) {c N l : ℕ} (hN : 0 < N)
    (hl : l < N) (hc : c ≤ K * N) (h₁ : (c : ℝ) ≤ u * N) (h₂ : u * N ≤ c + 1) {z M : ℤ} {k : ℕ}
    (hz₁ : -M - 1 ≤ z) (hz₂ : z + k ≤ M + 1) (hM : M + 1 ≤ N) (hk : k ≤ N) (n : ℕ) :
    (box (K : ℝ) (Icc (-M) M)).semi t (fun h ↦ |h (z + k) - h z - u * k| ^ n) (fun i ↦ u * i) ≤
      n ! / s ^ n * Real.exp (5 * s) * (row K (Icc (-M) M)).semi t
        (fun g ↦ Real.exp (s * (((g.1 (z + k) - g.1 z : ℤ) : ℝ) - (c : ℝ) / N * k)) +
          Real.exp (-(s * (((g.1 (z + k) - g.1 z : ℤ) : ℝ) - (c : ℝ) / N * k))))
            (startRow hN hc l) := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  obtain ⟨S, hS⟩ : ∃ S : Finset ℤ, S = Icc (-M) M := ⟨_, rfl⟩
  rw [← hS]
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = (c : ℝ) / N := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = n ! / s ^ n * Real.exp (5 * s) := ⟨_, rfl⟩
  rw [← hp, ← hQ]
  have hpc : p * N = c := by
    rw [hp]
    exact div_mul_cancel₀ _ hN'.ne'
  -- the expected distances differ by at most one
  have h₃ : |(p - u) * k| ≤ 1 := by
    have a₁ : (k : ℝ) ≤ N := Nat.cast_le.2 hk
    have a₂ : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have a₃ : 0 ≤ u - p := by
      refine le_of_mul_le_mul_right ?_ hN'
      linarith
    have a₄ := mul_le_mul_of_nonneg_left a₁ a₃
    have a₅ := mul_nonneg a₃ a₂
    exact abs_le.2 ⟨by linarith, by linarith⟩
  -- the comparison after any rings
  have key : ∀ L : List S,
      |(box (K : ℝ) S).run (fun i ↦ u * i) L (z + k) - (box (K : ℝ) S).run (fun i ↦ u * i) L z -
        u * k| ^ n ≤
      Q * (Real.exp (s * (((((row K S).run (startRow hN hc l) L).1 (z + k) -
          ((row K S).run (startRow hN hc l) L).1 z : ℤ) : ℝ) - p * k)) +
        Real.exp (-(s * (((((row K S).run (startRow hN hc l) L).1 (z + k) -
          ((row K S).run (startRow hN hc l) L).1 z : ℤ) : ℝ) - p * k)))) := by
    intro L
    have hL : ∀ i ∈ L.map Subtype.val, -M ≤ i ∧ i ≤ M := by
      intro i hi
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hi
      exact Finset.mem_Icc.1 ((Finset.ext_iff.1 hS (j : ℤ)).1 j.2)
    have a₁ : ∀ x, -M - 1 ≤ x → x ≤ M + 1 →
        |(box (K : ℝ) S).run (fun i ↦ u * i) L x -
          (((row K S).run (startRow hN hc l) L).1 x : ℝ)| ≤ 2 := by
      intro x hx₁ hx₂
      have b₁ := abs_after_sub_le_on (K : ℝ) (h := fun i : ℤ ↦ u * (i : ℝ))
        (g := fun i ↦ (start c N l i : ℝ)) (L.map Subtype.val) hL
        (fun y hy₁ hy₂ ↦ abs_sub_start_le hN hl h₁ h₂ (by omega) (by omega)) x hx₁ hx₂
      rw [← congrFun (cast_rings K (L.map Subtype.val) (start_isRow hN hc l).admissible) x] at b₁
      rw [run_box, coe_run_row]
      exact b₁
    have a₂ := abs_le.1 (a₁ (z + k) (by omega) hz₂)
    have a₃ := abs_le.1 (a₁ z hz₁ (by omega))
    have a₄ := abs_le.1 h₃
    obtain ⟨x, hx⟩ : ∃ x : ℝ, x = ((((row K S).run (startRow hN hc l) L).1 (z + k) -
      ((row K S).run (startRow hN hc l) L).1 z : ℤ) : ℝ) - p * k := ⟨_, rfl⟩
    have a₅ := abs_le.1 (le_refl |x|)
    have a₆ : |(box (K : ℝ) S).run (fun i ↦ u * i) L (z + k) -
        (box (K : ℝ) S).run (fun i ↦ u * i) L z - u * k| ≤ |x| + 5 := by
      rw [Int.cast_sub] at hx
      exact abs_le.2 ⟨by linarith [a₂.1, a₃.2, a₄.1, a₅.1], by linarith [a₂.2, a₃.1, a₄.2, a₅.2]⟩
    rw [← hx, hQ]
    exact (pow_le_pow_left₀ (abs_nonneg _) a₆ n).trans (pow_le_exp hs x n)
  -- the sums over all rings
  have t₁ : (row K S).Tame fun g ↦
      Real.exp (s * (((g.1 (z + k) - g.1 z : ℤ) : ℝ) - p * k)) +
        Real.exp (-(s * (((g.1 (z + k) - g.1 z : ℤ) : ℝ) - p * k))) := by
    refine tame_of_bounded (M := 2 * Real.exp (s * (K * k + |p * k|))) fun g ↦ ?_
    have a₁ : (0 : ℝ) ≤ ((g.1 (z + k) - g.1 z : ℤ) : ℝ) := by
      exact_mod_cast (g.2.sub_mem z k).1
    have a₂ : ((g.1 (z + k) - g.1 z : ℤ) : ℝ) ≤ (K : ℝ) * k := by
      exact_mod_cast (g.2.sub_mem z k).2
    have a₃ := abs_le.1 (le_refl |p * k|)
    have a₄ : Real.exp (s * (((g.1 (z + k) - g.1 z : ℤ) : ℝ) - p * k)) ≤
        Real.exp (s * (K * k + |p * k|)) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [a₃.1]) hs.le)
    have a₅ : Real.exp (-(s * (((g.1 (z + k) - g.1 z : ℤ) : ℝ) - p * k))) ≤
        Real.exp (s * (K * k + |p * k|)) := by
      rw [← mul_neg]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [a₃.2]) hs.le)
    rw [abs_of_nonneg (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
    linarith
  have hw : ∀ L : List S, 0 ≤ (row K S).weight t L := weight_nonneg (row_nonneg K S) ht
  have s₁ := (t₁.summable t (startRow hN hc l)).hasSum.mul_left Q
  have s₂ : ∀ L : List S, (row K S).weight t L *
      |(box (K : ℝ) S).run (fun i ↦ u * i) L (z + k) -
        (box (K : ℝ) S).run (fun i ↦ u * i) L z - u * k| ^ n ≤
      Q * ((row K S).weight t L *
        (Real.exp (s * (((((row K S).run (startRow hN hc l) L).1 (z + k) -
          ((row K S).run (startRow hN hc l) L).1 z : ℤ) : ℝ) - p * k)) +
        Real.exp (-(s * (((((row K S).run (startRow hN hc l) L).1 (z + k) -
          ((row K S).run (startRow hN hc l) L).1 z : ℤ) : ℝ) - p * k))))) := fun L ↦
    (mul_le_mul_of_nonneg_left (key L) (hw L)).trans_eq (mul_left_comm _ _ _)
  have s₃ : Summable fun L : List S ↦ (row K S).weight t L *
      |(box (K : ℝ) S).run (fun i ↦ u * i) L (z + k) -
        (box (K : ℝ) S).run (fun i ↦ u * i) L z - u * k| ^ n :=
    Summable.of_nonneg_of_le
      (fun L ↦ mul_nonneg (hw L) (pow_nonneg (abs_nonneg _) n)) s₂ s₁.summable
  -- in both processes the same rings have the same probability
  have s₄ : (box (K : ℝ) S).semi t (fun h ↦ |h (z + k) - h z - u * k| ^ n) (fun i ↦ u * i) =
      ∑' L : List S, (row K S).weight t L *
        |(box (K : ℝ) S).run (fun i ↦ u * i) L (z + k) -
          (box (K : ℝ) S).run (fun i ↦ u * i) L z - u * k| ^ n :=
    tsum_congr fun L ↦ congrArg (fun x : ℝ ↦ x * |(box (K : ℝ) S).run (fun i ↦ u * i) L (z + k) -
      (box (K : ℝ) S).run (fun i ↦ u * i) L z - u * k| ^ n)
        (rfl : (box (K : ℝ) S).weight t L = (row K S).weight t L)
  rw [s₄]
  exact hasSum_le s₂ s₃.hasSum s₁

/-- **Moments of distances, uniformly in the time.**  From the heights `u * i` the mean of the
`n`-th power of the distance less its value at the start, `u * k`, is at most `C * √k ^ n`, up to
an error that gets small in large boxes, for all times up to `T` at once.  The constant `C`
depends only on `K` and `n`. -/
theorem distance_moments (K n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {u : ℝ}, 0 ≤ u → u ≤ K →
    ∀ (T : ℝ) (z : ℤ) {k : ℕ}, 1 ≤ k → ∀ {ε : ℝ}, 0 < ε → ∃ m₀ : ℤ, ∀ m, m₀ ≤ m →
      ∀ t ∈ Set.Icc (0 : ℝ) T, (box (K : ℝ) (Icc (-m) m)).semi t
        (fun h ↦ |h (z + k) - h z - u * k| ^ n) (fun i ↦ u * i) ≤ C * √(k : ℝ) ^ n + ε := by
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  refine ⟨2 * Real.exp 1 * (n ! * (16 * ((K : ℝ) + 1)) ^ n), by positivity, ?_⟩
  intro u hu huK T z k hk ε hε
  -- the exponent
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = √(k : ℝ) := ⟨_, rfl⟩
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hr₁ : 1 ≤ r := by
    rw [hr]
    exact Real.one_le_sqrt.2 hk'
  have hr₀ : 0 < r := by linarith
  have hr₂ : r ^ 2 = k := by
    rw [hr]
    exact Real.sq_sqrt (by linarith)
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 16 * ((K : ℝ) + 1) * r := ⟨_, rfl⟩
  have hA₁ : 16 ≤ A := by
    have := mul_nonneg hK hr₀.le
    rw [hA]
    linarith
  have hA₀ : 0 < A := by linarith
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = A⁻¹ := ⟨_, rfl⟩
  have hs₀ : 0 < s := by
    rw [hs]
    exact inv_pos.2 hA₀
  have hsA : A * s = 1 := by
    rw [hs]
    exact mul_inv_cancel₀ hA₀.ne'
  have hs₁ : 16 * s ≤ 1 := (mul_le_mul_of_nonneg_right hA₁ hs₀.le).trans_eq hsA
  have hw : r * (16 * (((K : ℝ) + 1) * s)) = 1 := by
    have a₁ : r * (16 * (((K : ℝ) + 1) * s)) = A * s := by
      rw [hA]
      ring
    exact a₁.trans hsA
  have hsK : 16 * (((K : ℝ) + 1) * s) ≤ 1 := by
    have a₁ : 0 ≤ 16 * (((K : ℝ) + 1) * s) := by positivity
    exact (le_mul_of_one_le_left a₁ hr₁).trans_eq hw
  have hw₂ : (k : ℝ) * (9 * (((K : ℝ) + 1) * s) ^ 2) = 9 / 256 := by
    have a₁ : (k : ℝ) * (9 * (((K : ℝ) + 1) * s) ^ 2) =
        9 / 256 * (r * (16 * (((K : ℝ) + 1) * s))) ^ 2 := by
      rw [← hr₂]
      ring
    rw [a₁, hw, one_pow, mul_one]
  obtain ⟨C, hC, h₁⟩ := row_mean_le K k T hs₀.le hsK
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = n ! / s ^ n * Real.exp (5 * s) := ⟨_, rfl⟩
  have hQ₀ : 0 ≤ Q := by
    rw [hQ]
    positivity
  -- the box
  obtain ⟨R, hR⟩ : ∃ R : ℕ, 2 * (Q * C) / ε ≤ R := ⟨_, Nat.le_ceil _⟩
  refine ⟨|z| + k + R, fun m hm t ht ↦ ?_⟩
  have hz₁ := neg_abs_le z
  have hz₂ := le_abs_self z
  obtain ⟨N, hN⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ m + 1 + k by omega)
  have hN₀ : 0 < N := by omega
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN₀
  have huN : 0 ≤ u * N := mul_nonneg hu hN'.le
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = ⌊u * N⌋₊ := ⟨_, rfl⟩
  have hc₁ : (c : ℝ) ≤ u * N := by
    rw [hc]
    exact Nat.floor_le huN
  have hc₂ : u * N ≤ c + 1 := by
    rw [hc]
    exact (Nat.lt_floor_add_one _).le
  have hc₃ : c ≤ K * N := by
    have := hc₁.trans (mul_le_mul_of_nonneg_right huK hN'.le)
    exact_mod_cast this
  -- the mean over the starts
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = (box (K : ℝ) (Icc (-m) m)).semi t
    (fun h ↦ |h (z + k) - h z - u * k| ^ n) (fun i ↦ u * i) := ⟨_, rfl⟩
  have h₂ := h₁ ht.1 ht.2 hN₀ hc₃ (z := z) (M := m) (D := (R : ℤ) + 1) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  have h₃ := Finset.sum_le_sum fun l (hl : l ∈ range N) ↦
    box_le_row ht.1 hs₀ hN₀ (Finset.mem_range.1 hl) hc₃ hc₁ hc₂ (z := z) (M := m) (k := k)
      (by omega) (by omega) (by omega) (by omega) n
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum, ← hX, ← hQ] at h₃
  have h₄ := h₃.trans (mul_le_mul_of_nonneg_left h₂ hQ₀)
  rw [hw₂] at h₄
  have hR₀ : (0 : ℝ) < ((R : ℤ) + 1 : ℤ) := by
    push_cast
    positivity
  have h₅ : X ≤ 2 * (Q * Real.exp (9 / 256)) + 2 * (Q * C) / (((R : ℤ) + 1 : ℤ) : ℝ) := by
    refine le_of_mul_le_mul_left (h₄.trans (le_of_eq ?_)) hN'
    ring
  have h₆ : 2 * (Q * C) / (((R : ℤ) + 1 : ℤ) : ℝ) ≤ ε := by
    have a₁ := (div_le_iff₀ hε).1 hR
    rw [div_le_iff₀ hR₀]
    push_cast
    linarith
  have h₇ : Q * Real.exp (9 / 256) ≤ Real.exp 1 * (n ! * (16 * ((K : ℝ) + 1)) ^ n) * r ^ n := by
    have a₁ : (n ! : ℝ) / s ^ n = n ! * (16 * ((K : ℝ) + 1)) ^ n * r ^ n := by
      rw [hs, inv_pow, div_inv_eq_mul, hA, mul_pow]
      ring
    have a₂ : Real.exp (5 * s) * Real.exp (9 / 256) ≤ Real.exp 1 := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    have a₃ : 0 ≤ (n ! : ℝ) * (16 * ((K : ℝ) + 1)) ^ n * r ^ n := by positivity
    rw [hQ, a₁, mul_assoc]
    exact (mul_le_mul_of_nonneg_left a₂ a₃).trans_eq (by ring)
  rw [← hX, ← hr]
  linarith

end KExclusionFlux.KExclusion.Numbers
