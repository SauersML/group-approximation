import Mathlib.Analysis.Complex.ExponentialBounds
import GroupApproximation.Growth.Exact.Kink

/-!
# The mass of the fronts whose height at a place is not far below a given one

The weight of the box is summed over the fronts of all heights.  For slopes `b < a` it falls when
the front rises, like `exp (-(a - b) u)` for the height `u`.  Let `x` and `z` be two sites of the
box and `C` a real number.  Then the sum over all fronts `h` of the weight times

  `min (exp (2 (a - b) (h x - C))) 1 * exp (θ |h z - h x|)`

is at most `12 / (a - b) * exp (-(a - b) C)`, times two factors that stay bounded if the slopes and
`θ` are of the order of one over the square root of the distances (`mass_le`).

For the height at `x` the sum is a geometric series, and given this height the difference
`h z - h x` is a sum of independent steps.
-/

set_option autoImplicit false

open Finset

namespace GroupApproximation.Growth.Exact

open Variance Corner

/-! ### Exponential moments of the steps -/

section Moments

variable {p : ℕ → ℝ} {n i j k : ℕ} {a b q s θ : ℝ}

theorem path_below (j : ℕ) (A : Finset ℕ) {x : ℕ} (hx : x ≤ j) :
    path (A.erase j) x = path A x ∧ path (insert j A) x = path A x :=
  ⟨path_congr fun i hi ↦ by
      rw [mem_erase]
      exact and_iff_right (by omega),
    path_congr fun i hi ↦ by
      rw [mem_insert]
      exact or_iff_right (by omega)⟩

/-- The exponential moment of the steps from `i` to `j`, if they all have the same probability. -/
theorem coin_exp_path (hij : i ≤ j) (hj : j ≤ n) (hp : ∀ x, i ≤ x → x < j → p x = q) (θ : ℝ) :
    coin p n (fun A ↦ Real.exp (θ * ((path A j : ℝ) - path A i))) =
      (q * Real.exp θ + (1 - q) * Real.exp (-θ)) ^ (j - i) := by
  induction j, hij using Nat.le_induction with
  | base =>
    have e : (fun A : Finset ℕ ↦ Real.exp (θ * ((path A i : ℝ) - path A i))) = fun _ ↦ 1 :=
      funext fun A ↦ by rw [sub_self, mul_zero, Real.exp_zero]
    rw [e, coin_const, Nat.sub_self, pow_zero]
  | succ j hij ih =>
    have ih' := ih (by omega) fun x h1 h2 ↦ hp x h1 (by omega)
    have e1 : (fun A : Finset ℕ ↦
        Real.exp (θ * ((path (A.erase j) (j + 1) : ℝ) - path (A.erase j) i))) =
        fun A ↦ Real.exp (-θ) * Real.exp (θ * ((path A j : ℝ) - path A i)) := funext fun A ↦ by
      rw [path_succ, if_neg (notMem_erase j A), (path_below j A le_rfl).1, (path_below j A hij).1,
        ← Real.exp_add]
      congr 1
      push_cast
      ring
    have e2 : (fun A : Finset ℕ ↦
        Real.exp (θ * ((path (insert j A) (j + 1) : ℝ) - path (insert j A) i))) =
        fun A ↦ Real.exp θ * Real.exp (θ * ((path A j : ℝ) - path A i)) := funext fun A ↦ by
      rw [path_succ, if_pos (mem_insert_self j A), (path_below j A le_rfl).2,
        (path_below j A hij).2, ← Real.exp_add]
      congr 1
      push_cast
      ring
    have e3 : j + 1 - i = j - i + 1 := by omega
    rw [coin_step (k := j) (by omega), e1, e2, coin_mul_left, coin_mul_left, ih',
      hp j hij (Nat.lt_succ_self j), e3, pow_succ]
    ring

/-- The exponential moment of one step. -/
theorem stepUp_exp (b θ : ℝ) :
    stepUp b * Real.exp θ + (1 - stepUp b) * Real.exp (-θ) = Real.cosh (b + θ) / Real.cosh b := by
  have e1 : Real.exp (b + θ) = stepUp b * (2 * Real.cosh b) * Real.exp θ := by
    rw [stepUp_mul, Real.exp_add]
  have e2 : Real.exp (-(b + θ)) = (1 - stepUp b) * (2 * Real.cosh b) * Real.exp (-θ) := by
    rw [stepUp_mul', neg_add, Real.exp_add]
  rw [eq_div_iff (Real.cosh_pos b).ne', Real.cosh_eq (b + θ), e1, e2]
  ring

theorem step_moment (hb : |b| ≤ s) {η : ℝ} (hη : |η| ≤ θ) :
    0 ≤ Real.cosh (b + η) / Real.cosh b ∧
      Real.cosh (b + η) / Real.cosh b ≤ Real.exp ((s + θ) ^ 2 / 2) := by
  refine ⟨div_nonneg (Real.cosh_pos _).le (Real.cosh_pos _).le, ?_⟩
  refine (div_le_self (Real.cosh_pos _).le (Real.one_le_cosh b)).trans
    ((Real.cosh_le_exp_half_sq _).trans (Real.exp_le_exp.2 ?_))
  obtain ⟨h1, h1'⟩ := abs_le.1 hb
  obtain ⟨h2, h2'⟩ := abs_le.1 hη
  have h3 : (b + η) ^ 2 ≤ (s + θ) ^ 2 := sq_le_sq' (by linarith) (by linarith)
  linarith

theorem exp_mul_abs_le (θ x : ℝ) :
    Real.exp (θ * |x|) ≤ Real.exp (θ * x) + Real.exp (-θ * x) := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  · rw [abs_of_nonpos h, mul_neg, ← neg_mul]
    exact le_add_of_nonneg_left (Real.exp_pos _).le

/-- The exponential moment of the height difference between two sites, one of them the kink. -/
theorem coin_spread (ha : |a| ≤ s) (hb : |b| ≤ s) (hθ : 0 ≤ θ) (hk : k ≤ n) (hj : j ≤ n) :
    coin (split k (stepUp a) (stepUp b)) n
        (fun A ↦ Real.exp (θ * |(path A j : ℝ) - path A k|)) ≤
      2 * Real.exp (((j - k + (k - j) : ℕ) : ℝ) * ((s + θ) ^ 2 / 2)) := by
  have key : ∀ η, |η| ≤ θ → coin (split k (stepUp a) (stepUp b)) n
      (fun A ↦ Real.exp (η * ((path A j : ℝ) - path A k))) ≤
        Real.exp (((j - k + (k - j) : ℕ) : ℝ) * ((s + θ) ^ 2 / 2)) := by
    intro η hη
    rcases le_total k j with h | h
    · obtain ⟨h1, h2⟩ := step_moment hb hη
      have e : j - k + (k - j) = j - k := by omega
      rw [coin_exp_path h hj (fun x h3 _ ↦ split_right h3 _ _) η, stepUp_exp, e, Real.exp_nat_mul]
      exact pow_le_pow_left₀ h1 h2 _
    · obtain ⟨h1, h2⟩ := step_moment (θ := θ) ha (η := -η) (by rwa [abs_neg])
      have e : j - k + (k - j) = k - j := by omega
      have e1 : (fun A : Finset ℕ ↦ Real.exp (η * ((path A j : ℝ) - path A k))) =
          fun A ↦ Real.exp (-η * ((path A k : ℝ) - path A j)) := funext fun A ↦ by
        congr 1
        ring
      rw [e1, coin_exp_path h hk (fun x _ h3 ↦ split_left h3 _ _) (-η), stepUp_exp, e,
        Real.exp_nat_mul]
      exact pow_le_pow_left₀ h1 h2 _
  have h1 := key θ (le_of_eq (abs_of_nonneg hθ))
  have h2 := key (-θ) (le_of_eq (by rw [abs_neg, abs_of_nonneg hθ]))
  have h3 := coin_mono (p := split k (stepUp a) (stepUp b)) (n := n)
    (f := fun A ↦ Real.exp (θ * |(path A j : ℝ) - path A k|))
    (g := fun A ↦ Real.exp (θ * ((path A j : ℝ) - path A k)) +
      Real.exp (-θ * ((path A j : ℝ) - path A k)))
    (fun x _ ↦ split_mem (stepUp_mem a) (stepUp_mem b) x) fun A _ ↦ exp_mul_abs_le θ _
  rw [coin_add] at h3
  linarith

end Moments

/-! ### A geometric series over all integers -/

theorem hasSum_exp_abs {d : ℝ} (h0 : 0 < d) (h1 : d ≤ 1) :
    ∃ S, HasSum (fun u : ℤ ↦ Real.exp (-(d * |(u : ℝ)|))) S ∧ S ≤ 4 / d := by
  obtain ⟨r, hr⟩ : ∃ r, r = Real.exp (-d) := ⟨_, rfl⟩
  have r0 : 0 < r := by
    rw [hr]
    exact Real.exp_pos _
  have r1 : r * (d + 1) ≤ 1 := by
    have h2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp d) r0.le
    have h3 : r * Real.exp d = 1 := by
      rw [hr, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    linarith
  have r2 : r < 1 := by
    have h2 := mul_pos r0 h0
    linarith
  have r3 : (1 - r)⁻¹ ≤ 2 / d := by
    have h2 : 0 < 1 - r := by linarith
    rw [inv_le_iff_one_le_mul₀ h2, div_mul_eq_mul_div, le_div_iff₀ h0]
    have h3 : r ≤ 1 - d / 2 := by
      by_contra h4
      have h5 := mul_lt_mul_of_pos_right (not_le.1 h4) (by linarith : 0 < d + 1)
      have h6 := mul_le_mul_of_nonneg_left h1 h0.le
      linarith
    linarith
  have g1 := hasSum_geometric_of_lt_one r0.le r2
  have e : ∀ n : ℕ, Real.exp (-(d * n)) = r ^ n := fun n ↦ by
    rw [hr, ← Real.exp_nat_mul]
    congr 1
    ring
  have s1 : HasSum (fun n : ℕ ↦ Real.exp (-(d * |((n : ℤ) : ℝ)|))) (1 - r)⁻¹ := by
    refine g1.congr_fun fun n ↦ ?_
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg n), e]
  have s2 : HasSum (fun n : ℕ ↦ Real.exp (-(d * |((-((n : ℤ) + 1) : ℤ) : ℝ)|)))
      (r * (1 - r)⁻¹) := by
    refine (g1.mul_left r).congr_fun fun n ↦ ?_
    have h2 : |((-((n : ℤ) + 1) : ℤ) : ℝ)| = ((n + 1 : ℕ) : ℝ) := by
      push_cast
      rw [abs_neg, abs_of_nonneg (by positivity)]
    rw [h2, e, pow_succ]
    ring
  refine ⟨_, HasSum.of_nat_of_neg_add_one s1 s2, ?_⟩
  have h2 : 0 ≤ (1 - r)⁻¹ := inv_nonneg.2 (by linarith)
  have h3 := mul_le_mul_of_nonneg_right r2.le h2
  have h4 : 4 / d = 2 / d + 2 / d := by ring
  linarith

/-- The same, moved by a real number. -/
theorem hasSum_exp_abs_add {d : ℝ} (h0 : 0 < d) (h1 : d ≤ 1) (w : ℝ) :
    ∃ S, HasSum (fun u : ℤ ↦ Real.exp (-(d * |(u : ℝ) + w|))) S ∧ S ≤ 12 / d := by
  obtain ⟨S, hS, hS'⟩ := hasSum_exp_abs h0 h1
  have h2 : HasSum (fun u : ℤ ↦ Real.exp 1 * Real.exp (-(d * |((u + ⌊w⌋ : ℤ) : ℝ)|)))
      (Real.exp 1 * S) :=
    ((Equiv.addRight ⌊w⌋).hasSum_iff.2 hS).mul_left (Real.exp 1)
  have h3 : ∀ u : ℤ, Real.exp (-(d * |(u : ℝ) + w|)) ≤
      Real.exp 1 * Real.exp (-(d * |((u + ⌊w⌋ : ℤ) : ℝ)|)) := fun u ↦ by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have k1 := Int.floor_le w
    have k2 := Int.lt_floor_add_one w
    have k3 : |((u + ⌊w⌋ : ℤ) : ℝ)| ≤ |(u : ℝ) + w| + 1 := by
      have k4 := neg_abs_le ((u : ℝ) + w)
      have k6 := le_abs_self ((u : ℝ) + w)
      push_cast
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have k5 := mul_le_mul_of_nonneg_left k3 h0.le
    linarith
  have h4 := Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) h3 h2.summable
  refine ⟨_, h4.hasSum, (hasSum_le h3 h4.hasSum h2).trans ?_⟩
  have h5 : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
  have h6 : 0 ≤ S := hS.nonneg fun _ ↦ (Real.exp_pos _).le
  have h7 := mul_le_mul_of_nonneg_right h5 h6
  have h8 : 12 / d = 3 * (4 / d) := by ring
  linarith

/-! ### The weight of a height -/

theorem pow_shift_le {A B e : ℝ} (hA : 0 < A) (hB : 0 < B) (h1 : A ≤ e * B)
    (h2 : B ≤ e * A) {N k : ℕ} (hk : k ≤ 2 * N) :
    A ^ k * B ^ (2 * N - k) ≤ e ^ (k - N + (N - k)) * (A ^ N * B ^ N) := by
  rcases le_total N k with h | h
  · obtain ⟨r, i, rfl, rfl⟩ : ∃ r i, N = r + i ∧ k = r + i + i :=
      ⟨2 * N - k, k - N, by omega, by omega⟩
    have e1 : 2 * (r + i) - (r + i + i) = r := by omega
    have e2 : r + i + i - (r + i) + (r + i - (r + i + i)) = i := by omega
    have h3 := pow_le_pow_left₀ hA.le h1 i
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ A ^ (r + i) * B ^ r)
    rw [e1, e2, pow_add A (r + i) i, pow_add B r i]
    rw [mul_pow] at h4
    linarith
  · obtain ⟨i, rfl⟩ : ∃ i, N = k + i := ⟨N - k, by omega⟩
    have e1 : 2 * (k + i) - k = k + i + i := by omega
    have e2 : k - (k + i) + (k + i - k) = i := by omega
    have h3 := pow_le_pow_left₀ hB.le h2 i
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ A ^ k * B ^ (k + i))
    rw [e1, e2, pow_add B (k + i) i, pow_add A k i]
    rw [mul_pow] at h4
    linarith

theorem kinkWeight_le {L k : ℕ} {a b s : ℝ} (hk : k ≤ 2 * (L + 1)) (ha : |a| ≤ s) (hb : |b| ≤ s)
    (u : ℤ) : kinkWeight L k a b u ≤ Real.exp (-((a - b) * (base L k + 2 * u))) *
      Real.exp (((k - (L + 1) + (L + 1 - k) : ℕ) : ℝ) * (s ^ 2 / 2)) := by
  have hA : 0 < 2 * Real.cosh a := mul_pos two_pos (Real.cosh_pos a)
  have hB : 0 < 2 * Real.cosh b := mul_pos two_pos (Real.cosh_pos b)
  have key : ∀ x y : ℝ, |x| ≤ s →
      2 * Real.cosh x ≤ Real.exp (s ^ 2 / 2) * (2 * Real.cosh y) := fun x y hx ↦ by
    obtain ⟨h1, h1'⟩ := abs_le.1 hx
    have h2 : x ^ 2 ≤ s ^ 2 := sq_le_sq' (by linarith) (by linarith)
    have h3 := (Real.cosh_le_exp_half_sq x).trans
      (Real.exp_le_exp.2 (by linarith : x ^ 2 / 2 ≤ s ^ 2 / 2))
    have h4 := mul_le_mul_of_nonneg_left (Real.one_le_cosh y) (Real.exp_pos (s ^ 2 / 2)).le
    linarith
  have h1 := pow_shift_le hA hB (key a b ha) (key b a hb) hk
  have e : (b - a) * (base L k + 2 * u) = -((a - b) * (base L k + 2 * u)) := by ring
  unfold kinkWeight
  rw [e, Real.exp_nat_mul]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  rw [div_le_iff₀ (by positivity)]
  exact h1

/-! ### The mass -/

/-- The function `min (exp (2 d (u - C))) 1`. -/
noncomputable def cap (d C u : ℝ) : ℝ :=
  Real.exp (2 * d * min (u - C) 0)

theorem min_two_mul (x : ℝ) : min (2 * x) 0 = x - |x| := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h, min_eq_right (by linarith), sub_self]
  · rw [abs_of_nonpos h, min_eq_left (by linarith)]
    ring

/-- The function in `mass_le`: small if the height at `x` is far below `C`, and it may grow with the
height difference between `x` and `z`. -/
noncomputable def spike (d θ C : ℝ) (x z : ℤ) (h : Front) : ℝ :=
  cap d C (h x) * Real.exp (θ * |(h z : ℝ) - h x|)

theorem spike_pos (d θ C : ℝ) (x z : ℤ) (h : Front) : 0 < spike d θ C x z h :=
  mul_pos (Real.exp_pos _) (Real.exp_pos _)

theorem mass_number_le {L k j : ℕ} {a b s θ : ℝ} (hk : k ≤ 2 * (L + 1)) (hj : j ≤ 2 * (L + 1))
    (ha : |a| ≤ s) (hb : |b| ≤ s) (hab : b < a) (h1 : a - b ≤ 1 / 2) (hθ : 0 ≤ θ) (C : ℝ) :
    (Summable fun h ↦ boxWeight (L + 1) a b h * spike (a - b) θ C (siteOf L k) (siteOf L j) h) ∧
      ∑' h, boxWeight (L + 1) a b h * spike (a - b) θ C (siteOf L k) (siteOf L j) h ≤
        12 / (a - b) * (Real.exp (-((a - b) * C)) *
          (Real.exp (((k - (L + 1) + (L + 1 - k) : ℕ) : ℝ) * (s ^ 2 / 2)) *
            Real.exp (((j - k + (k - j) : ℕ) : ℝ) * ((s + θ) ^ 2 / 2)))) := by
  obtain ⟨d, hd⟩ : ∃ d, d = a - b := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = Real.exp (((k - (L + 1) + (L + 1 - k) : ℕ) : ℝ) * (s ^ 2 / 2)) :=
    ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (((j - k + (k - j) : ℕ) : ℝ) * ((s + θ) ^ 2 / 2)) := ⟨_, rfl⟩
  have d0 : 0 < d := by linarith
  have K0 : 0 < K := by
    rw [hK]
    exact Real.exp_pos _
  have E0 : 0 < E := by
    rw [hE]
    exact Real.exp_pos _
  obtain ⟨f, hf⟩ : ∃ f, f = spike d θ C (siteOf L k) (siteOf L j) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = (base L k - C) / 2 := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : ℤ → ℝ, ∀ u, T u = kinkWeight L k a b u *
      coin (split k (stepUp a) (stepUp b)) (2 * (L + 1)) fun A ↦ f (rooted L k u A) :=
    ⟨_, fun _ ↦ rfl⟩
  -- the terms of the sum over the heights
  have e1 : ∀ (u : ℤ) (A : Finset ℕ), f (rooted L k u A) =
      Real.exp (2 * d * ((u : ℝ) + w - |(u : ℝ) + w|)) *
        Real.exp (θ * |(path A j : ℝ) - path A k|) := by
    intro u A
    have k1 : rooted L k u A (siteOf L k) = base L k + 2 * u + (path A k - path A k) :=
      rooted_apply hk u A
    have k2 : rooted L k u A (siteOf L j) = base L k + 2 * u + (path A j - path A k) :=
      rooted_apply hj u A
    have k3 : (rooted L k u A (siteOf L k) : ℝ) - C = 2 * ((u : ℝ) + w) := by
      rw [k1, hw]
      push_cast
      ring
    have k4 : (rooted L k u A (siteOf L j) : ℝ) - rooted L k u A (siteOf L k) =
        (path A j : ℝ) - path A k := by
      rw [k1, k2]
      push_cast
      ring
    rw [hf, spike, cap, k3, k4, min_two_mul]
  have T0 : ∀ u, 0 ≤ T u := fun u ↦ by
    rw [hT]
    refine mul_nonneg (kinkWeight_nonneg L k a b u) (coin_nonneg
      (fun x _ ↦ split_mem (stepUp_mem a) (stepUp_mem b) x) fun A _ ↦ ?_)
    rw [hf]
    exact (spike_pos _ _ _ _ _ _).le
  have T1 : ∀ u, T u ≤ 2 * (Real.exp (-(d * C)) * (K * E)) *
      Real.exp (-(2 * d * |(u : ℝ) + w|)) := fun u ↦ by
    have k1 : T u = kinkWeight L k a b u * (Real.exp (2 * d * ((u : ℝ) + w - |(u : ℝ) + w|)) *
        coin (split k (stepUp a) (stepUp b)) (2 * (L + 1)) fun A ↦
          Real.exp (θ * |(path A j : ℝ) - path A k|)) := by
      rw [hT, ← coin_mul_left _ _ (Real.exp (2 * d * ((u : ℝ) + w - |(u : ℝ) + w|)))]
      exact congrArg (fun F ↦ kinkWeight L k a b u *
        coin (split k (stepUp a) (stepUp b)) (2 * (L + 1)) F) (funext (e1 u))
    have k2 := coin_spread (n := 2 * (L + 1)) ha hb hθ hk hj
    have k3 := kinkWeight_le hk ha hb u
    rw [← hE] at k2
    rw [← hK, ← hd] at k3
    have k4 := mul_le_mul k3 (mul_le_mul_of_nonneg_left k2
      (Real.exp_pos (2 * d * ((u : ℝ) + w - |(u : ℝ) + w|))).le) (mul_nonneg (Real.exp_pos _).le
        (coin_nonneg (fun x _ ↦ split_mem (stepUp_mem a) (stepUp_mem b) x) fun A _ ↦
          (Real.exp_pos _).le)) (mul_nonneg (Real.exp_pos _).le K0.le)
    rw [k1]
    refine k4.trans ?_
    have k5 : Real.exp (-(d * (base L k + 2 * u))) *
        Real.exp (2 * d * ((u : ℝ) + w - |(u : ℝ) + w|)) =
        Real.exp (-(d * C)) * Real.exp (-(2 * d * |(u : ℝ) + w|)) := by
      have k7 : (base L k : ℝ) = C + 2 * w := by
        rw [hw]
        ring
      rw [← Real.exp_add, ← Real.exp_add, k7]
      exact congrArg Real.exp (by ring)
    refine le_of_eq ?_
    calc Real.exp (-(d * (base L k + 2 * u))) * K *
          (Real.exp (2 * d * ((u : ℝ) + w - |(u : ℝ) + w|)) * (2 * E)) =
          Real.exp (-(d * (base L k + 2 * u))) *
            Real.exp (2 * d * ((u : ℝ) + w - |(u : ℝ) + w|)) * (2 * (K * E)) := by ring
      _ = 2 * (Real.exp (-(d * C)) * (K * E)) * Real.exp (-(2 * d * |(u : ℝ) + w|)) := by
        rw [k5]
        ring
  -- the sum over the heights
  obtain ⟨S, hS, hS'⟩ := hasSum_exp_abs_add (d := 2 * d) (by linarith) (by linarith) w
  have hS2 := hS.mul_left (2 * (Real.exp (-(d * C)) * (K * E)))
  have sT : Summable T := Summable.of_nonneg_of_le T0 T1 hS2.summable
  have s1 : Summable fun h ↦ boxWeight (L + 1) a b h * f h :=
    summable_kink hk (fun h ↦ by
      rw [hf]
      exact (spike_pos _ _ _ _ _ _).le) (sT.congr hT)
  have h2 := hasSum_kink hk s1
  have h3 := hasSum_le (fun u ↦ (le_of_eq (hT u).symm).trans (T1 u)) h2 hS2
  rw [← hK, ← hE, ← hd, ← hf]
  refine ⟨s1, h3.trans ?_⟩
  have h4 := mul_le_mul_of_nonneg_left hS'
    (by positivity : 0 ≤ 2 * (Real.exp (-(d * C)) * (K * E)))
  refine h4.trans (le_of_eq ?_)
  have h5 : 12 / (2 * d) = 12 / d / 2 := by
    rw [mul_comm, div_div]
  rw [h5]
  ring

/-- **The mass of the fronts that are not far below `C` at the site `x`**, with an exponential of
the height difference to a second site `z`. -/
theorem mass_le {N : ℕ} (hN : 0 < N) {a b s θ : ℝ} (ha : |a| ≤ s) (hb : |b| ≤ s) (hab : b < a)
    (h1 : a - b ≤ 1 / 2) (hθ : 0 ≤ θ) (C : ℝ) {x z : ℤ} (hx : x ∈ boxSites N)
    (hz : z ∈ boxSites N) : (Summable fun h ↦ boxWeight N a b h * spike (a - b) θ C x z h) ∧
      ∑' h, boxWeight N a b h * spike (a - b) θ C x z h ≤
        12 / (a - b) * (Real.exp (-((a - b) * C)) * (Real.exp ((x.natAbs : ℝ) * (s ^ 2 / 2)) *
          Real.exp (((z - x).natAbs : ℝ) * ((s + θ) ^ 2 / 2)))) := by
  obtain ⟨L, rfl⟩ : ∃ L, N = L + 1 := ⟨N - 1, by omega⟩
  have hx' := mem_Icc.1 hx
  have hz' := mem_Icc.1 hz
  obtain ⟨k, hk, rfl⟩ : ∃ k : ℕ, k ≤ 2 * (L + 1) ∧ siteOf L k = x := by
    refine ⟨(x + ((L + 1 : ℕ) : ℤ)).toNat, by omega, ?_⟩
    unfold siteOf
    omega
  obtain ⟨j, hj, rfl⟩ : ∃ j : ℕ, j ≤ 2 * (L + 1) ∧ siteOf L j = z := by
    refine ⟨(z + ((L + 1 : ℕ) : ℤ)).toNat, by omega, ?_⟩
    unfold siteOf
    omega
  have e1 : (siteOf L k).natAbs = k - (L + 1) + (L + 1 - k) := by
    unfold siteOf
    omega
  have e2 : (siteOf L j - siteOf L k).natAbs = j - k + (k - j) := by
    unfold siteOf
    omega
  rw [e1, e2]
  exact mass_number_le hk hj ha hb hab h1 hθ C

/-- The same for every function that is not negative and at most a multiple of such a spike. -/
theorem mass_of_le {N : ℕ} (hN : 0 < N) {a b s θ : ℝ} (ha : |a| ≤ s) (hb : |b| ≤ s) (hab : b < a)
    (h1 : a - b ≤ 1 / 2) (hθ : 0 ≤ θ) (C : ℝ) {x z : ℤ} (hx : x ∈ boxSites N)
    (hz : z ∈ boxSites N) {f : Front → ℝ} {K : ℝ} (f0 : ∀ h, 0 ≤ f h) (K0 : 0 ≤ K)
    (hf : ∀ h, f h ≤ K * spike (a - b) θ C x z h) :
    (Summable fun h ↦ boxWeight N a b h * f h) ∧ ∑' h, boxWeight N a b h * f h ≤
      K * (12 / (a - b) * (Real.exp (-((a - b) * C)) * (Real.exp ((x.natAbs : ℝ) * (s ^ 2 / 2)) *
        Real.exp (((z - x).natAbs : ℝ) * ((s + θ) ^ 2 / 2))))) := by
  obtain ⟨s1, h2⟩ := mass_le hN ha hb hab h1 hθ C hx hz
  have h3 : ∀ h, boxWeight N a b h * f h ≤ K * (boxWeight N a b h * spike (a - b) θ C x z h) :=
    fun h ↦ by
      have h4 := mul_le_mul_of_nonneg_left (hf h) (weight_nonneg N a b h)
      linarith
  have s2 : Summable fun h ↦ boxWeight N a b h * f h :=
    Summable.of_nonneg_of_le (fun h ↦ mul_nonneg (weight_nonneg N a b h) (f0 h)) h3 (s1.mul_left K)
  exact ⟨s2, (hasSum_le h3 s2.hasSum (s1.hasSum.mul_left K)).trans
    (mul_le_mul_of_nonneg_left h2 K0)⟩

end GroupApproximation.Growth.Exact
