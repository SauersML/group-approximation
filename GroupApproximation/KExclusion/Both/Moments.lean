import GroupApproximation.KExclusion.Both.Start
import GroupApproximation.KExclusion.Numbers.Moments

/-!
# Both signs of the exponent, for jumps in both directions

`expoBoth_le` bounds the mean of `exp (s * x)` for `s ≥ 0`, where `x` is the distance of two places
less its expected value.  The reflection `mirror` of `KExclusion/Numbers/Moments` exchanges
particles and holes, and left and right, and so turns the density `d` into `K - d`.  A jump to the
right stays a jump to the right, and the same for jumps to the left (`hit_mirror`).  So the
reflected system has the same rates `p` and `q`, and the bound for positive exponents gives one for
negative exponents.  Both together are `both_mean_le`.
-/

set_option autoImplicit false

open Finset (Ico Icc range)

namespace GroupApproximation.KExclusion.Both

open Numbers Growth Growth.Rings

/-! ### The reflection -/

theorem low_exclusion (K : ℕ) (a b c : ℤ) :
    low (Rule.exclusion K) a b c = -exclusionStep K (-c) (-b) (-a) :=
  rfl

theorem low_mirror (K : ℕ) (a b c t : ℤ) :
    low (Rule.exclusion K) (c + t - K) (b + t) (a + t + K) =
      low (Rule.exclusion K) a b c + t := by
  rw [low_exclusion, low_exclusion]
  unfold exclusionStep
  omega

theorem down_mirror (K : ℕ) (h : ℤ → ℤ) (k : ℤ) :
    down (Rule.exclusion K) (-k) (mirror K h) = mirror K (down (Rule.exclusion K) k h) := by
  funext q
  by_cases hq : q = -k
  · have e₁ : mirror K h (-k - 1) = h (k + 1) + K * -k - K := by
      rw [mirror_apply, show -(-k - 1) = k + 1 by ring]
      ring
    have e₂ : mirror K h (-k) = h k + K * -k := by rw [mirror_apply, neg_neg]
    have e₃ : mirror K h (-k + 1) = h (k - 1) + K * -k + K := by
      rw [mirror_apply, show -(-k + 1) = k - 1 by ring]
      ring
    have e₄ : mirror K (down (Rule.exclusion K) k h) (-k) =
        low (Rule.exclusion K) (h (k - 1)) (h k) (h (k + 1)) + K * -k := by
      rw [mirror_apply, neg_neg, down_self]
    rw [hq, e₄, down_self, e₁, e₂, e₃]
    exact low_mirror K _ _ _ _
  · rw [down_ne _ hq, mirror_apply, mirror_apply, down_ne _ (show -q ≠ k by omega)]

theorem hit_mirror (K : ℕ) (h : ℤ → ℤ) (k : ℤ) (b : Bool) :
    hit (Rule.exclusion K) (-k, b) (mirror K h) =
      mirror K (hit (Rule.exclusion K) (k, b) h) := by
  cases b
  · exact ringAt_mirror K h k
  · exact down_mirror K h k

section Mean

variable {K c N : ℕ} {p q : ℝ}

/-- The mean for the density `K - d` and the exponent `s` is one for the density `d` and the
exponent `-s`, for the reflected places. -/
theorem semi_both_mirror {S : Finset ℤ} (hS : ∀ i ∈ S, -i ∈ S) (hN : 0 < N) (hc : c ≤ K * N)
    (hc' : K * N - c ≤ K * N) (T s : ℝ) (k : ℕ) (b : ℤ) (l : ℕ) :
    (both K p q S).semi T (fun g ↦ Real.exp (s * ((g.1 (-b - k + k) - g.1 (-b - k) : ℤ) : ℝ)))
      (startRow hN hc' l) = Real.exp (s * (K * k)) * (both K p q S).semi T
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
  rw [e₁, semi_symm (R := both K p q S) (e := (negOn hS).prodCongr (Equiv.refl Bool))
    (σ := mirrorRow K) (fun _ ↦ rfl)
    (fun i g ↦ Subtype.ext (hit_mirror K g.1 (i.1 : ℤ) i.2)), ← Variance.semi_mul_left]
  exact congrArg (fun f ↦ (both K p q S).semi T f (startRow hN hc l)) (funext e₂)

/-! ### Both signs -/

theorem expoBoth_le_rate (K k : ℕ) (hp : 0 ≤ p) (hq : 0 ≤ q) (T₀ : ℝ) {s : ℝ} (hs : 0 ≤ s)
    (hsK : 16 * (((K : ℝ) + 1) * s) ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T : ℝ}, 0 ≤ T → T ≤ T₀ → ∀ {c N : ℕ} (hN : 0 < N) (hc : c ≤ K * N)
      {S : Finset ℤ} {m n a R : ℤ}, S = Ico (m + 1) n → m < a → 0 < R → a + (k : ℤ) + R ≤ n →
        expoBoth hN hc p q S T s k a ≤
          Real.exp (k * ((c : ℝ) / N * s + 9 * (((K : ℝ) + 1) * s) ^ 2)) +
            C * (((a - m : ℤ) : ℝ)⁻¹ + (R : ℝ)⁻¹) := by
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  obtain ⟨C, hC, h₁⟩ := expoBoth_le (K := K) hp hq T₀ hs
    (rate_bounds (p := 0) le_rfl hK hs hsK).1 k
  refine ⟨C, hC, ?_⟩
  intro T hT hT₀ c N hN hc S m n a R hS hma hR han
  refine (h₁ hT hT₀ hN hc hS hma hR han).trans (add_le_add ?_ le_rfl)
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hd : (0 : ℝ) ≤ (c : ℝ) / N := by positivity
  have hdK : (c : ℝ) / N ≤ K := by
    rw [div_le_iff₀ hN']
    exact_mod_cast hc
  obtain ⟨h₂, h₃⟩ := rate_bounds hd hdK hs hsK
  have hκ : 0 ≤ (Real.exp s - 1) * Real.exp (3 * s) :=
    mul_nonneg (exp_sub_one_nonneg hs) (Real.exp_pos _).le
  have h₄ : ((c : ℝ) / N + 1) * ((Real.exp s - 1) * Real.exp (3 * s)) ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_right (by linarith) hκ).trans h₂
  rw [Real.exp_nat_mul _ k]
  exact pow_le_pow_left₀ (div_nonneg (Real.exp_pos _).le (by linarith)) h₃ k

/-- One sign: the factor for the expected value is taken out, and the error is bounded by the
smaller one `D` of the distances from the two ends. -/
theorem sign_le {N C s w d k x y : ℝ} {D D' : ℤ} (hN : 0 < N) (hC : 0 ≤ C) (hs : 0 ≤ s)
    (hd : 0 ≤ d) (hk : 0 ≤ k) (hD : 0 < D) (hDD : D ≤ D')
    (hx : x ≤ Real.exp (k * (d * s + w)) + C * ((D' : ℝ)⁻¹ + (D : ℝ)⁻¹))
    (hy : y = Real.exp (-(s * (d * k))) * (N * x)) :
    y ≤ N * (Real.exp (k * w) + 2 * C / (D : ℝ)) := by
  have hD₀ : (0 : ℝ) < D := Int.cast_pos.2 hD
  have a₁ : Real.exp (-(s * (d * k))) ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hs (mul_nonneg hd hk)))
  have a₂ : C * ((D' : ℝ)⁻¹ + (D : ℝ)⁻¹) ≤ 2 * C / (D : ℝ) := by
    have b₁ : (D' : ℝ)⁻¹ ≤ (D : ℝ)⁻¹ := inv_anti₀ hD₀ (Int.cast_le.2 hDD)
    have b₂ := mul_le_mul_of_nonneg_left (add_le_add b₁ (le_refl (D : ℝ)⁻¹)) hC
    refine b₂.trans (le_of_eq ?_)
    rw [div_eq_mul_inv]
    ring
  have a₃ : Real.exp (-(s * (d * k))) * Real.exp (k * (d * s + w)) = Real.exp (k * w) := by
    rw [← Real.exp_add]
    exact congrArg Real.exp (by ring)
  have a₄ := mul_le_mul_of_nonneg_left (hx.trans (add_le_add le_rfl a₂))
    (Real.exp_pos (-(s * (d * k)))).le
  have a₅ : Real.exp (-(s * (d * k))) * (2 * C / (D : ℝ)) ≤ 2 * C / (D : ℝ) :=
    mul_le_of_le_one_left (div_nonneg (mul_nonneg zero_le_two hC) hD₀.le) a₁
  rw [mul_add, a₃] at a₄
  have a₆ := mul_le_mul_of_nonneg_left (a₄.trans (add_le_add le_rfl a₅)) hN.le
  rw [hy]
  exact (le_of_eq (by ring)).trans a₆

/-- The sum over the starts of the means, for one exponent. -/
theorem sum_semi_eq (hN : 0 < N) (hc : c ≤ K * N) (S : Finset ℤ) (T s : ℝ) (k : ℕ) (a : ℤ) :
    ∑ l ∈ range N, (both K p q S).semi T
      (fun g ↦ Real.exp (s * ((g.1 (a + k) - g.1 a : ℤ) : ℝ))) (startRow hN hc l) =
        N * expoBoth hN hc p q S T s k a := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  rw [expoBoth, mul_div_cancel₀ _ hN']

/-- **Both signs.**  The mean of `exp (s * x) + exp (-(s * x))`, where `x` is the distance less its
expected value, added up over the starts. -/
theorem both_mean_le (K k : ℕ) (hp : 0 ≤ p) (hq : 0 ≤ q) (T₀ : ℝ) {s : ℝ} (hs : 0 ≤ s)
    (hsK : 16 * (((K : ℝ) + 1) * s) ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T : ℝ}, 0 ≤ T → T ≤ T₀ → ∀ {c N : ℕ} (hN : 0 < N) (hc : c ≤ K * N)
      {z M D : ℤ}, 0 < D → D ≤ M + 1 + z → D ≤ M + 1 - z - k →
        ∑ l ∈ range N, (both K p q (Icc (-M) M)).semi T
          (fun g ↦ Real.exp (s * (((g.1 (z + k) - g.1 z : ℤ) : ℝ) - (c : ℝ) / N * k)) +
            Real.exp (-(s * (((g.1 (z + k) - g.1 z : ℤ) : ℝ) - (c : ℝ) / N * k))))
              (startRow hN hc l) ≤
          N * (2 * Real.exp (k * (9 * (((K : ℝ) + 1) * s) ^ 2)) + 2 * (C / (D : ℝ))) := by
  obtain ⟨C, hC, h₁⟩ := expoBoth_le_rate K k hp hq T₀ hs hsK
  refine ⟨2 * C, mul_nonneg zero_le_two hC, ?_⟩
  intro T hT hT₀ c N hN hc z M D hD hD₁ hD₂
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
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = (c : ℝ) / N := ⟨_, rfl⟩
  have hd₀ : 0 ≤ d := by
    rw [hd]
    positivity
  have hdK : d ≤ K := by
    rw [hd, div_le_iff₀ hN']
    exact_mod_cast hc
  have hd' : ((K * N - c : ℕ) : ℝ) / N = K - d := by
    rw [hd, Nat.cast_sub hc, Nat.cast_mul, sub_div, mul_div_cancel_right₀ _ hN'.ne']
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  -- the positive sign
  have up : ∑ l ∈ range N, (both K p q S).semi T
      (fun g ↦ Real.exp (s * (((g.1 (z + k) - g.1 z : ℤ) : ℝ) - d * k))) (startRow hN hc l) ≤
        N * (Real.exp (k * (9 * (((K : ℝ) + 1) * s) ^ 2)) + 2 * C / (D : ℝ)) := by
    refine sign_le (x := expoBoth hN hc p q S T s k z) (D' := z - (-M - 1)) hN' hC hs hd₀ hk hD
      (by omega) ?_ ?_
    · rw [hd]
      exact h₁ hT hT₀ hN hc hS₁ (by omega) hD (by omega)
    · rw [← sum_semi_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [← Variance.semi_mul_left]
      refine congrArg (fun f ↦ (both K p q S).semi T f (startRow hN hc l)) (funext fun g ↦ ?_)
      rw [← Real.exp_add]
      exact congrArg Real.exp (by ring)
  -- the negative sign
  have down : ∑ l ∈ range N, (both K p q S).semi T
      (fun g ↦ Real.exp (-(s * (((g.1 (z + k) - g.1 z : ℤ) : ℝ) - d * k)))) (startRow hN hc l) ≤
        N * (Real.exp (k * (9 * (((K : ℝ) + 1) * s) ^ 2)) + 2 * C / (D : ℝ)) := by
    refine sign_le (x := expoBoth hN hc' p q S T s k (-z - k)) (d := K - d)
      (D' := -z - k - (-M - 1)) hN' hC hs (sub_nonneg.2 hdK) hk hD (by omega) ?_ ?_
    · rw [← hd']
      exact h₁ hT hT₀ hN hc' hS₁ (by omega) hD (by omega)
    · rw [← sum_semi_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [semi_both_mirror hS₂ hN hc hc', ← mul_assoc, ← Real.exp_add, ← Variance.semi_mul_left]
      refine congrArg (fun f ↦ (both K p q S).semi T f (startRow hN hc l)) (funext fun g ↦ ?_)
      rw [← Real.exp_add]
      exact congrArg Real.exp (by ring)
  rw [← hS, ← hd]
  have t₁ : (both K p q S).Tame fun g ↦
      Real.exp (s * (((g.1 (z + k) - g.1 z : ℤ) : ℝ) - d * k)) :=
    tame_of_bounded (M := Real.exp (s * (K * k - d * k))) fun g ↦ by
      have a₁ : ((g.1 (z + k) - g.1 z : ℤ) : ℝ) ≤ (K : ℝ) * k := by
        exact_mod_cast (g.2.sub_mem z k).2
      rw [Real.abs_exp]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) hs)
  have t₂ : (both K p q S).Tame fun g ↦
      Real.exp (-(s * (((g.1 (z + k) - g.1 z : ℤ) : ℝ) - d * k))) :=
    tame_of_bounded (M := Real.exp (s * (d * k))) fun g ↦ by
      have a₁ : (0 : ℝ) ≤ ((g.1 (z + k) - g.1 z : ℤ) : ℝ) := by
        exact_mod_cast (g.2.sub_mem z k).1
      have a₂ := mul_nonneg hs a₁
      rw [Real.abs_exp]
      exact Real.exp_le_exp.2 (by linarith)
  have h₂ : ∀ l ∈ range N, (both K p q S).semi T
      (fun g ↦ Real.exp (s * (((g.1 (z + k) - g.1 z : ℤ) : ℝ) - d * k)) +
        Real.exp (-(s * (((g.1 (z + k) - g.1 z : ℤ) : ℝ) - d * k)))) (startRow hN hc l) =
      (both K p q S).semi T (fun g ↦ Real.exp (s * (((g.1 (z + k) - g.1 z : ℤ) : ℝ) - d * k)))
        (startRow hN hc l) + (both K p q S).semi T
          (fun g ↦ Real.exp (-(s * (((g.1 (z + k) - g.1 z : ℤ) : ℝ) - d * k))))
            (startRow hN hc l) := fun l _ ↦ Variance.semi_add_fun t₁ t₂ T _
  rw [Finset.sum_congr rfl h₂, Finset.sum_add_distrib]
  exact (add_le_add up down).trans_eq (by ring)

end Mean

end GroupApproximation.KExclusion.Both
