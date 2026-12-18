import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Algebra.BigOperators.Field

/-!
# Sums over all finite lists, and exponential series

* `sumLen n G`: the sum of `G` over the lists of length `n` with entries in a finite type.
* `summable_of_sumLen`, `hasSum_sumLen`: sums over all lists, length by length.
* `hasSum_double`: the double series behind `e ^ (s * a) * e ^ (t * a) = e ^ ((s + t) * a)`, for any
  sequence `g n` in place of the powers `a ^ n`.
* `hasDerivAt_expSeries`: the derivative of `∑ t ^ n / n ! * g n` is `∑ t ^ n / n ! * g (n + 1)`.
-/

set_option autoImplicit false

open Finset
open scoped Nat

namespace GroupApproximation.Growth

section Lists

variable {I : Type*} [Fintype I]

/-- The sum of `G` over all lists of length `n`. -/
def sumLen (n : ℕ) (G : List I → ℝ) : ℝ :=
  ∑ v : Fin n → I, G (List.ofFn v)

theorem sumLen_zero (G : List I → ℝ) : sumLen 0 G = G [] := by
  simp [sumLen]

theorem sumLen_succ (n : ℕ) (G : List I → ℝ) :
    sumLen (n + 1) G = ∑ i, sumLen n fun l ↦ G (i :: l) := by
  have h := (Fin.consEquiv fun _ : Fin (n + 1) ↦ I).sum_comp fun v ↦ G (List.ofFn v)
  unfold sumLen
  refine h.symm.trans ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun v _ ↦ ?_
  exact congrArg G (List.ofFn_cons i v)

theorem sumLen_congr {n : ℕ} {G G' : List I → ℝ} (h : ∀ l, l.length = n → G l = G' l) :
    sumLen n G = sumLen n G' :=
  sum_congr rfl fun v _ ↦ h _ (by simp)

theorem sumLen_le {n : ℕ} {G G' : List I → ℝ} (h : ∀ l, l.length = n → G l ≤ G' l) :
    sumLen n G ≤ sumLen n G' :=
  sum_le_sum fun v _ ↦ h _ (by simp)

theorem sumLen_mul_left (n : ℕ) (c : ℝ) (G : List I → ℝ) :
    sumLen n (fun l ↦ c * G l) = c * sumLen n G :=
  (mul_sum _ _ _).symm

theorem abs_sumLen_le (n : ℕ) (G : List I → ℝ) : |sumLen n G| ≤ sumLen n fun l ↦ |G l| :=
  abs_sum_le_sum_abs _ _

/-- The products of the values of `r` along all lists of length `n` add up to a power. -/
theorem sumLen_prod (n : ℕ) (r : I → ℝ) :
    sumLen n (fun l ↦ (l.map r).prod) = (∑ i, r i) ^ n := by
  induction n with
  | zero => rw [sumLen_zero, List.map_nil, List.prod_nil, pow_zero]
  | succ n ih =>
    rw [sumLen_succ, pow_succ', sum_mul]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← ih, ← sumLen_mul_left]
    refine sumLen_congr fun l _ ↦ ?_
    rw [List.map_cons, List.prod_cons]

omit [Fintype I] in
theorem abs_prod_map (r : I → ℝ) (l : List I) :
    |(l.map r).prod| = (l.map fun i ↦ |r i|).prod := by
  induction l with
  | nil => simp
  | cons i l ih => rw [List.map_cons, List.prod_cons, abs_mul, ih, List.map_cons, List.prod_cons]

/-- A sum over all lists converges if the sums over the lists of each length do so fast enough. -/
theorem summable_of_sumLen {G : List I → ℝ} {b : ℕ → ℝ} (hb : Summable b)
    (h : ∀ n, sumLen n (fun l ↦ |G l|) ≤ b n) : Summable G := by
  refine Summable.of_abs ?_
  have h1 : Summable fun p : (Σ n, Fin n → I) ↦ |G (List.ofFn p.2)| := by
    refine (summable_sigma_of_nonneg fun p ↦ abs_nonneg _).2
      ⟨fun n ↦ (hasSum_fintype _).summable, ?_⟩
    refine Summable.of_nonneg_of_le (fun n ↦ tsum_nonneg fun v ↦ abs_nonneg _) (fun n ↦ ?_) hb
    rw [tsum_fintype]
    exact h n
  exact ((List.equivSigmaTuple (α := I)).symm.summable_iff (f := fun l ↦ |G l|)).1 h1

/-- A sum over all lists, length by length. -/
theorem hasSum_sumLen {G : List I → ℝ} (hG : Summable G) :
    HasSum (fun n ↦ sumLen n G) (∑' l, G l) := by
  have h1 : HasSum (fun p : (Σ n, Fin n → I) ↦ G (List.ofFn p.2)) (∑' l, G l) :=
    ((List.equivSigmaTuple (α := I)).symm.hasSum_iff (f := G)).2 hG.hasSum
  exact h1.sigma fun n ↦ hasSum_fintype _

end Lists

section Series

/-- The pairs of natural numbers, sorted by their sum. -/
def antidiagonalEquiv : (Σ n : ℕ, {p // p ∈ antidiagonal n}) ≃ ℕ × ℕ where
  toFun x := x.2.1
  invFun p := ⟨p.1 + p.2, p, mem_antidiagonal.2 rfl⟩
  left_inv := by
    rintro ⟨n, ⟨a, b⟩, h⟩
    obtain rfl := mem_antidiagonal.1 h
    rfl
  right_inv _ := rfl

theorem hasSum_antidiagonal {F : ℕ × ℕ → ℝ} (hF : Summable F) :
    HasSum (fun n ↦ ∑ p ∈ antidiagonal n, F p) (∑' p, F p) := by
  have h1 : HasSum (fun x : (Σ n : ℕ, {p // p ∈ antidiagonal n}) ↦ F x.2.1) (∑' p, F p) :=
    (antidiagonalEquiv.hasSum_iff (f := F)).2 hF.hasSum
  refine h1.sigma fun n ↦ ?_
  have h2 := hasSum_fintype fun c : {p // p ∈ antidiagonal n} ↦ F c.1
  rwa [sum_coe_sort (antidiagonal n) F] at h2

theorem hasSum_exp (x : ℝ) : HasSum (fun n : ℕ ↦ x ^ n / (n ! : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

theorem choose_div_factorial (i j : ℕ) :
    ((i + j).choose i : ℝ) / ((i + j)! : ℝ) = 1 / ((i ! : ℝ) * (j ! : ℝ)) := by
  have h : ((i + j).choose i : ℝ) * (i ! : ℝ) * (j ! : ℝ) = ((i + j)! : ℝ) := by
    rw [Nat.choose_symm_add]
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial i j
  have hi : (i ! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero i)
  have hj : (j ! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero j)
  have hn : ((i + j)! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero (i + j))
  rw [div_eq_div_iff hn (mul_ne_zero hi hj), ← h]
  ring

/-- The binomial formula, divided by the factorials. -/
theorem sum_antidiagonal_pow (s t : ℝ) (n : ℕ) :
    ∑ p ∈ antidiagonal n, s ^ p.1 / (p.1 ! : ℝ) * (t ^ p.2 / (p.2 ! : ℝ)) =
      (s + t) ^ n / (n ! : ℝ) := by
  rw [(Commute.all s t).add_pow', sum_div]
  refine sum_congr rfl fun p hp ↦ ?_
  obtain rfl := mem_antidiagonal.1 hp
  have h := choose_div_factorial p.1 p.2
  rw [nsmul_eq_mul, mul_div_right_comm, h]
  ring

variable {g : ℕ → ℝ} {C D : ℝ}

theorem abs_expTerm_le (hg : ∀ n, |g n| ≤ C * D ^ n) (t : ℝ) (n : ℕ) :
    |t ^ n / (n ! : ℝ) * g n| ≤ C * ((|t| * D) ^ n / (n ! : ℝ)) := by
  rw [abs_mul, abs_div, abs_pow, Nat.abs_cast]
  calc |t| ^ n / (n ! : ℝ) * |g n| ≤ |t| ^ n / (n ! : ℝ) * (C * D ^ n) :=
        mul_le_mul_of_nonneg_left (hg n) (by positivity)
    _ = C * ((|t| * D) ^ n / (n ! : ℝ)) := by rw [mul_pow]; ring

theorem summable_expSeries (hg : ∀ n, |g n| ≤ C * D ^ n) (t : ℝ) :
    Summable fun n : ℕ ↦ t ^ n / (n ! : ℝ) * g n :=
  Summable.of_abs (Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (abs_expTerm_le hg t)
    ((hasSum_exp (|t| * D)).summable.mul_left C))

/-- The sum of `s ^ i / i ! * t ^ j / j ! * g (i + j)` over all `i` and `j`. -/
theorem hasSum_double (hD : 0 ≤ D) (hg : ∀ n, |g n| ≤ C * D ^ n) (s t : ℝ) :
    HasSum (fun p : ℕ × ℕ ↦ s ^ p.1 / (p.1 ! : ℝ) * (t ^ p.2 / (p.2 ! : ℝ)) * g (p.1 + p.2))
      (∑' n : ℕ, (s + t) ^ n / (n ! : ℝ) * g n) := by
  obtain ⟨F, hF⟩ : ∃ F : ℕ × ℕ → ℝ, F = fun p ↦
    s ^ p.1 / (p.1 ! : ℝ) * (t ^ p.2 / (p.2 ! : ℝ)) * g (p.1 + p.2) := ⟨_, rfl⟩
  have hFp : ∀ p, F p = s ^ p.1 / (p.1 ! : ℝ) * (t ^ p.2 / (p.2 ! : ℝ)) * g (p.1 + p.2) :=
    fun p ↦ congrFun hF p
  have hs : Summable F := by
    have h1 := (Summable.mul_of_nonneg (hasSum_exp (|s| * D)).summable
      (hasSum_exp (|t| * D)).summable (fun n ↦ by positivity) fun n ↦ by positivity).mul_left C
    refine Summable.of_abs (Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun p ↦ ?_) h1)
    rw [hFp, abs_mul, abs_mul, abs_div, abs_div, abs_pow, abs_pow, Nat.abs_cast, Nat.abs_cast]
    calc |s| ^ p.1 / (p.1 ! : ℝ) * (|t| ^ p.2 / (p.2 ! : ℝ)) * |g (p.1 + p.2)|
        ≤ |s| ^ p.1 / (p.1 ! : ℝ) * (|t| ^ p.2 / (p.2 ! : ℝ)) * (C * D ^ (p.1 + p.2)) :=
          mul_le_mul_of_nonneg_left (hg _) (by positivity)
      _ = C * ((|s| * D) ^ p.1 / (p.1 ! : ℝ) * ((|t| * D) ^ p.2 / (p.2 ! : ℝ))) := by
          rw [mul_pow, mul_pow, pow_add]
          ring
  have h2 := hasSum_antidiagonal hs
  have h3 : (fun n ↦ ∑ p ∈ antidiagonal n, F p) = fun n : ℕ ↦ (s + t) ^ n / (n ! : ℝ) * g n := by
    funext n
    rw [← sum_antidiagonal_pow s t n, sum_mul]
    refine sum_congr rfl fun p hp ↦ ?_
    rw [hFp, ← mem_antidiagonal.1 hp]
  rw [h3] at h2
  rw [h2.tsum_eq, ← hF]
  exact hs.hasSum

/-- An exponential series is differentiated by shifting its coefficients. -/
theorem hasDerivAt_expSeries (hg : ∀ n, |g n| ≤ C * D ^ n) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ∑' n : ℕ, s ^ n / (n ! : ℝ) * g n)
      (∑' n : ℕ, t ^ n / (n ! : ℝ) * g (n + 1)) t := by
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = |t| + 1 := ⟨_, rfl⟩
  have hT0 : 0 ≤ T := by rw [hT]; positivity
  have hC : 0 ≤ C := by simpa using (abs_nonneg _).trans (hg 0)
  have hfac : ∀ n : ℕ, ((n : ℝ) + 1) * (n ! : ℝ) = ((n + 1)! : ℝ) := fun n ↦ by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have hterm : ∀ (y : ℝ) (n : ℕ),
      ((n + 1 : ℕ) : ℝ) * y ^ (n + 1 - 1) / ((n + 1)! : ℝ) = y ^ n / (n ! : ℝ) := by
    intro y n
    have h1 : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
    have h2 : (n : ℝ) + 1 ≠ 0 := by positivity
    rw [← hfac n, Nat.add_sub_cancel, Nat.cast_succ, mul_div_mul_left _ _ h2]
  have hu : Summable fun n : ℕ ↦ (n : ℝ) * T ^ (n - 1) / (n ! : ℝ) * (C * D ^ n) := by
    refine (summable_nat_add_iff 1).1 ?_
    refine ((hasSum_exp (T * D)).summable.mul_left (C * D)).congr fun n ↦ ?_
    rw [hterm T n, mul_pow]
    ring
  have hmem : t ∈ Metric.ball (0 : ℝ) T := by
    rw [mem_ball_zero_iff, Real.norm_eq_abs, hT]
    exact lt_add_one _
  have h := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball (0 : ℝ) T).isPreconnected
    (g := fun (n : ℕ) (s : ℝ) ↦ s ^ n / (n ! : ℝ) * g n)
    (g' := fun (n : ℕ) (s : ℝ) ↦ (n : ℝ) * s ^ (n - 1) / (n ! : ℝ) * g n)
    (fun n y _ ↦ ((hasDerivAt_pow n y).div_const _).mul_const _)
    (fun n y hy ↦ by
      have hy' : |y| ≤ T := by
        rw [mem_ball_zero_iff, Real.norm_eq_abs] at hy
        exact hy.le
      change ‖(n : ℝ) * y ^ (n - 1) / (n ! : ℝ) * g n‖ ≤
        (n : ℝ) * T ^ (n - 1) / (n ! : ℝ) * (C * D ^ n)
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_mul, abs_pow, Nat.abs_cast, Nat.abs_cast]
      exact mul_le_mul (by gcongr) (hg n) (abs_nonneg _) (by positivity))
    hmem (summable_expSeries hg t) hmem
  have hsum : Summable fun n : ℕ ↦ (n : ℝ) * t ^ (n - 1) / (n ! : ℝ) * g n := by
    refine (summable_nat_add_iff 1).1 ?_
    have hg1 : ∀ n, |g (n + 1)| ≤ C * D * D ^ n := fun n ↦ by
      rw [mul_assoc, ← pow_succ']
      exact hg (n + 1)
    refine (summable_expSeries hg1 t).congr fun n ↦ ?_
    rw [hterm t n]
  rw [hsum.tsum_eq_zero_add] at h
  simp only [Nat.cast_zero, zero_mul, zero_div, zero_add] at h
  have e : (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * t ^ (n + 1 - 1) / ((n + 1)! : ℝ) * g (n + 1)) =
      fun n : ℕ ↦ t ^ n / (n ! : ℝ) * g (n + 1) := funext fun n ↦ by rw [hterm t n]
  rw [← e]
  exact h

end Series

end GroupApproximation.Growth
