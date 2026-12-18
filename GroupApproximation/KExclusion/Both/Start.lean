import GroupApproximation.KExclusion.Both.Time
import GroupApproximation.KExclusion.Numbers.Start

/-!
# Exponential moments of distances, for jumps in both directions

This follows `KExclusion/Numbers/Start`, with the same starts `q ↦ (c * q + l) / N`, `l < N`, and
the same recursion.  `expoBoth` is the mean over them, and over the rings of both kinds up to the
time `T`, of `exp (s * (h (a + k) - h a))`, where `s ≥ 0`.

* `sum_alongBy_start_le`: the integral along the shift at the start, summed over the starts.
* `expoBoth_step`: the mean for the distance `k + 1` at the place `a + 1` is bounded by the mean for
  the distance `k` there and a small multiple of the mean for the distance `k + 1` at the place `a`,
  up to an error from both ends.
* `expoBoth_le`: by induction over `k`, and for each `k` over the place from the left end, the mean
  is at most the `k`-th power of one number, plus an error `C * (1 / (a - m) + 1 / R)`.  The number
  is the same as for jumps in one direction, and it contains neither `p` nor `q`.  Going to the left
  from a place only takes one further from the right end, so one `R` serves for the whole induction.
-/

set_option autoImplicit false

open Finset (Ico range)

namespace GroupApproximation.KExclusion.Both

open Numbers Growth Growth.Rings

/-! ### The integral at the start, summed over the starts -/

/-- **The integral along the shift, summed over the starts.** -/
theorem sum_alongBy_start_le {Z : (ℤ → ℤ) → ℤ → ℤ} (hZ : Keeps Z) {c N : ℕ} (hN : 0 < N)
    {ψ : ℤ → ℝ} (hψ : Monotone ψ) (h₀ : ∀ x, 0 ≤ ψ x) {i j m n : ℤ} (hij : i ≤ j) (hmn : m ≤ n) :
    ∑ l ∈ range N, alongBy Z ψ i j m n (start c N l) ≤ ((c : ℝ) / N + 1) *
      ∑ l ∈ range N, ψ (Z (start c N l) j - Z (start c N l) i + 3) := by
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ → ℤ → ℤ, Q = fun l ↦ Z (start c N l) := ⟨_, rfl⟩
  have q₀ : ∀ l, Z (start c N l) = Q l := fun l ↦ (congrFun hQ l).symm
  have q₁ : ∀ {l l' : ℕ} (p : ℤ), l ≤ l' → Q l p ≤ Q l' p := fun p hl ↦ by
    rw [hQ]
    exact hZ.mono (start_mono hN hl) p
  have q₂ : ∀ (l : ℕ) (p : ℤ), Q (l + N) p = Q l p + 1 := fun l p ↦ by
    have e₁ : start c N (l + N) = fun q ↦ start c N l q + 1 := funext (start_period hN l)
    rw [hQ]
    exact (congrFun (congrArg Z e₁) p).trans (hZ.add (start c N l) 1 p)
  have q₃ : ∀ (l : ℕ) (p : ℤ), Z (fun q ↦ start c N l (q + 1) + 1) p = Q (l + (c + N)) p :=
    fun l p ↦ by
      have e₁ : start c N (l + (c + N)) = fun q ↦ start c N l (q + 1) + 1 := funext fun q ↦ by
        rw [← add_assoc, start_period hN, start_shift]
      rw [hQ]
      exact (congrFun (congrArg Z e₁) p).symm
  -- the distances for different starts differ by at most one
  have x₁ : ∀ l ∈ range N, Q l j - Q l i ≤ Q 0 j - Q 0 i + 1 ∧
      Q 0 j - Q 0 i ≤ Q l j - Q l i + 1 := by
    intro l hl
    have hl' := Finset.mem_range.1 hl
    have a₁ : Q 0 j ≤ Q l j := q₁ j (Nat.zero_le l)
    have a₂ : Q 0 i ≤ Q l i := q₁ i (Nat.zero_le l)
    have a₃ : Q l j ≤ Q (0 + N) j := q₁ j (by omega)
    have a₄ : Q l i ≤ Q (0 + N) i := q₁ i (by omega)
    rw [q₂] at a₃ a₄
    omega
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = ψ (Q 0 j - Q 0 i + 2) := ⟨_, rfl⟩
  have hP₀ : 0 ≤ P := by
    rw [hP]
    exact h₀ _
  have y₁ : ∀ l ∈ range N, alongBy Z ψ i j m n (start c N l) ≤
      P * ((Q (l + (c + N)) j - Q l j : ℤ) : ℝ) := by
    intro l hl
    have d₀ : (0 : ℤ) ≤ (c : ℤ) / N :=
      Int.ediv_nonneg (Nat.cast_nonneg c) (Nat.cast_nonneg N)
    have hm : Monotone (start c N l) := monotone_int_of_le_succ fun q ↦
      (le_add_of_nonneg_right d₀).trans (start_step (c := c) hN l q).1
    have b : ∀ r x, start c N l r ≤ x → x ≤ start c N l (r + 1) →
        ψ (Z (shift (start c N l) r x) j - Z (shift (start c N l) r x) i) ≤ P := by
      intro r x hx hx'
      have b₁ := shift_sub_le hZ (fun q ↦ (start_step (c := c) hN l q).1)
        (fun q ↦ (start_step (c := c) hN l q).2) hx hx' hij
      have b₂ := (x₁ l hl).1
      rw [q₀] at b₁
      rw [hP]
      exact hψ (by linarith)
    have b₃ := alongBy_le_translate (ψ := ψ) hZ hmn hm hP₀ b
    rwa [q₃, q₀] at b₃
  have z₁ : ∑ l ∈ range N, ((Q (l + (c + N)) j - Q l j : ℤ) : ℝ) = (c : ℝ) + N := by
    have z₀ : ∑ l ∈ range N, (Q (l + (c + N)) j - Q l j) = ((c + N : ℕ) : ℤ) :=
      sum_range_shift (f := fun l ↦ Q l j) (fun l ↦ q₂ l j) (c + N)
    rw [← Int.cast_sum, z₀, Int.cast_natCast, Nat.cast_add]
  have w₁ : (N : ℝ) * P ≤ ∑ l ∈ range N, ψ (Q l j - Q l i + 3) := by
    have w₂ : ∑ _l ∈ range N, P ≤ ∑ l ∈ range N, ψ (Q l j - Q l i + 3) :=
      Finset.sum_le_sum fun l hl ↦ by
        have := (x₁ l hl).2
        rw [hP]
        exact hψ (by linarith)
    rwa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at w₂
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  calc ∑ l ∈ range N, alongBy Z ψ i j m n (start c N l)
      ≤ ∑ l ∈ range N, P * ((Q (l + (c + N)) j - Q l j : ℤ) : ℝ) := Finset.sum_le_sum y₁
    _ = P * ((c : ℝ) + N) := by rw [← Finset.mul_sum, z₁]
    _ = ((c : ℝ) / N + 1) * (N * P) := by
        have h₁ : (c : ℝ) / N * N = c := div_mul_cancel₀ _ hN'
        linear_combination (-P) * h₁
    _ ≤ ((c : ℝ) / N + 1) * ∑ l ∈ range N, ψ (Q l j - Q l i + 3) :=
        mul_le_mul_of_nonneg_left w₁ (by positivity)
    _ = ((c : ℝ) / N + 1) * ∑ l ∈ range N,
          ψ (Z (start c N l) j - Z (start c N l) i + 3) := by simp only [q₀]

/-! ### The recursion -/

/-- The mean over the starts and over the rings of both kinds up to the time `T` of the exponential
function of `s` times the distance from `a` to `a + k`. -/
noncomputable def expoBoth {K c N : ℕ} (hN : 0 < N) (hc : c ≤ K * N) (p q : ℝ) (S : Finset ℤ)
    (T s : ℝ) (k : ℕ) (a : ℤ) : ℝ :=
  (∑ l ∈ range N, (both K p q S).semi T
    (fun g ↦ Real.exp (s * ((g.1 (a + k) - g.1 a : ℤ) : ℝ))) (startRow hN hc l)) / N

section Recursion

variable {K c N : ℕ} {p q : ℝ} {S : Finset ℤ} {m n a R : ℤ} {T s : ℝ}

/-- A bound from the largest possible distance. -/
theorem expoBoth_le_exp (hN : 0 < N) (hc : c ≤ K * N) (hp : 0 ≤ p) (hq : 0 ≤ q) (S : Finset ℤ)
    (hT : 0 ≤ T) (hs : 0 ≤ s) (k : ℕ) (a : ℤ) :
    expoBoth hN hc p q S T s k a ≤ Real.exp (s * (K * k)) := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  rw [expoBoth, div_le_iff₀ hN']
  have h₀ : ∀ g : {h : ℤ → ℤ // IsRow K h},
      0 ≤ Real.exp (s * ((g.1 (a + k) - g.1 a : ℤ) : ℝ)) ∧
        Real.exp (s * ((g.1 (a + k) - g.1 a : ℤ) : ℝ)) ≤ Real.exp (s * (K * k)) := fun g ↦
    ⟨(Real.exp_pos _).le, exp_dist_le g.2 hs a k⟩
  have h₁ : ∀ l ∈ range N, (both K p q S).semi T
      (fun g ↦ Real.exp (s * ((g.1 (a + k) - g.1 a : ℤ) : ℝ))) (startRow hN hc l) ≤
        Real.exp (s * (K * k)) := fun l _ ↦
    (semi_mem (both_nonneg hp hq) hT h₀ (startRow hN hc l)).2
  have h₂ := Finset.sum_le_sum h₁
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h₂
  exact h₂.trans_eq (mul_comm _ _)

theorem expoBoth_zero (hN : 0 < N) (hc : c ≤ K * N) (p q : ℝ) (S : Finset ℤ) (T s : ℝ) (a : ℤ) :
    expoBoth hN hc p q S T s 0 a = 1 := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have h₁ : ∀ l ∈ range N, (both K p q S).semi T
      (fun g ↦ Real.exp (s * ((g.1 (a + (0 : ℕ)) - g.1 a : ℤ) : ℝ))) (startRow hN hc l) = 1 := by
    intro l _
    have e : (fun g : {h : ℤ → ℤ // IsRow K h} ↦
        Real.exp (s * ((g.1 (a + (0 : ℕ)) - g.1 a : ℤ) : ℝ))) = fun _ ↦ 1 := funext fun g ↦ by
      rw [Nat.cast_zero, add_zero, sub_self, Int.cast_zero, mul_zero, Real.exp_zero]
    rw [e, semi_const]
  rw [expoBoth, Finset.sum_congr rfl h₁, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_one, div_self hN']

/-- The mean of the integral at the start, summed over the starts. -/
theorem sum_listMean_start_le (hN : 0 < N) (hc : c ≤ K * N) (hp : 0 ≤ p) (hq : 0 ≤ q) (hT : 0 ≤ T)
    (hs : 0 ≤ s) {k : ℕ} {j A : ℤ} (hj : j = a + (k : ℤ)) (hmn : m ≤ n) :
    ∑ l ∈ range N, (both K p q S).listMean T (fun L ↦ alongBy (hits (Rule.exclusion K)
      (L.map label)) (expWeight s A) a j m n (start c N l)) ≤
        ((c : ℝ) / N + 1) * ((Real.exp s - 1) * Real.exp (3 * s)) *
          ∑ l ∈ range N, (both K p q S).semi T
            (fun g ↦ Real.exp (s * ((g.1 j - g.1 a : ℤ) : ℝ))) (startRow hN hc l) := by
  have h₃ : ∀ l, (both K p q S).semi T (fun g ↦ Real.exp (s * ((g.1 j - g.1 a : ℤ) : ℝ)))
      (startRow hN hc l) = (both K p q S).listMean T fun L ↦
        Real.exp (s * ((hits (Rule.exclusion K) (L.map label) (start c N l) j -
          hits (Rule.exclusion K) (L.map label) (start c N l) a : ℤ) : ℝ)) := fun l ↦
    tsum_congr fun L ↦ congrArg (fun x ↦ (both K p q S).weight T L * x)
      (congrArg (fun h : ℤ → ℤ ↦ Real.exp (s * ((h j - h a : ℤ) : ℝ)))
        (coe_run_both L (startRow hN hc l)))
  have h₄ : ∀ l, (both K p q S).record.Tame fun L ↦ alongBy (hits (Rule.exclusion K)
      (L.map label)) (expWeight s A) a j m n (start c N l) := fun l ↦ tame_of_bounded
        (M := (Real.exp s - 1) * Real.exp (s * (A : ℝ)) * (K + 1)) fun L ↦ by
    rw [abs_of_nonneg (alongBy_nonneg (keeps_hits _ _) (expWeight_nonneg hs A))]
    exact alongBy_le_const (keeps_hits _ _) hmn (start_isRow hN hc l)
      (mul_nonneg (exp_sub_one_nonneg hs) (Real.exp_pos _).le) (expWeight_le hs A)
  have h₅ : ∀ l, (both K p q S).record.Tame fun L ↦
      Real.exp (s * ((hits (Rule.exclusion K) (L.map label) (start c N l) j -
        hits (Rule.exclusion K) (L.map label) (start c N l) a : ℤ) : ℝ)) := fun l ↦
    tame_of_bounded (M := Real.exp (s * (K * k))) fun L ↦ by
      have h₆ := exp_dist_le ((both K p q S).run (startRow hN hc l) L).2 hs a k
      rw [coe_run_both, ← hj] at h₆
      rw [Real.abs_exp]
      exact h₆
  simp only [h₃]
  refine sum_listMean_le (both_nonneg hp hq) hT (range N) h₄ h₅ fun L ↦ ?_
  refine (sum_alongBy_start_le (keeps_hits (Rule.exclusion K) (L.map label)) hN
    (expWeight_mono hs A) (expWeight_nonneg hs A) (show a ≤ j by omega) hmn).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun l _ ↦ expWeight_add_le hs A _

/-- The error of one step, without the factor for the distances from the two ends. -/
noncomputable def stepError (K : ℕ) (p q T s : ℝ) (k : ℕ) : ℝ :=
  (p + q) ^ 2 * ((Real.exp s - 1) * Real.exp (s * (K * k)) * (K + 1)) * T ^ 2

theorem stepError_nonneg (K : ℕ) (p q T : ℝ) (hs : 0 ≤ s) (k : ℕ) :
    0 ≤ stepError K p q T s k :=
  mul_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (exp_sub_one_nonneg hs)
    (Real.exp_pos _).le) (by positivity))) (sq_nonneg T)

theorem stepError_mono (K : ℕ) (p q : ℝ) {t : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) (hs : 0 ≤ s)
    (k : ℕ) : stepError K p q t s k ≤ stepError K p q T s k :=
  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht htT 2) (mul_nonneg (sq_nonneg _)
    (mul_nonneg (mul_nonneg (exp_sub_one_nonneg hs) (Real.exp_pos _).le) (by positivity)))

/-- **The recursion.** -/
theorem expoBoth_step (hN : 0 < N) (hc : c ≤ K * N) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hS : S = Ico (m + 1) n) (hT : 0 ≤ T) (hs : 0 ≤ s) {k : ℕ} (hma : m < a) (hR : 0 < R)
    (han : a + 1 + ((k + 1 : ℕ) : ℤ) + R ≤ n) :
    expoBoth hN hc p q S T s (k + 1) (a + 1) ≤
      Real.exp (-s) * expoBoth hN hc p q S T s k (a + 1) +
        ((c : ℝ) / N + 1) * ((Real.exp s - 1) * Real.exp (3 * s)) *
          expoBoth hN hc p q S T s (k + 1) a +
        stepError K p q T s (k + 1) * (((a - m : ℤ) : ℝ)⁻¹ + (R : ℝ)⁻¹) := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  obtain ⟨j, hj⟩ : ∃ j : ℤ, j = a + ((k + 1 : ℕ) : ℤ) := ⟨_, rfl⟩
  have haj : a < j := by omega
  have hmn : m ≤ n := by omega
  obtain ⟨A, hA⟩ : ∃ A : ℤ, A = K * ((k + 1 : ℕ) : ℤ) := ⟨_, rfl⟩
  have hA' : (A : ℝ) = K * ((k + 1 : ℕ) : ℝ) := by
    rw [hA, Int.cast_mul, Int.cast_natCast, Int.cast_natCast]
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = (p + q) ^ 2 * ((Real.exp s - 1) * Real.exp (s * (A : ℝ)) *
    (K + 1)) * T ^ 2 * (((a - m : ℤ) : ℝ)⁻¹ + (R : ℝ)⁻¹) := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = ((c : ℝ) / N + 1) * ((Real.exp s - 1) * Real.exp (3 * s)) :=
    ⟨_, rfl⟩
  -- the three functions of the row at the end
  obtain ⟨f₁, hf₁⟩ : ∃ f : {h : ℤ → ℤ // IsRow K h} → ℝ,
      f = fun g ↦ Real.exp (s * ((g.1 (j + 1) - g.1 (a + 1) : ℤ) : ℝ)) := ⟨_, rfl⟩
  obtain ⟨f₂, hf₂⟩ : ∃ f : {h : ℤ → ℤ // IsRow K h} → ℝ,
      f = fun g ↦ Real.exp (s * ((g.1 j - g.1 (a + 1) : ℤ) : ℝ)) := ⟨_, rfl⟩
  obtain ⟨f₃, hf₃⟩ : ∃ f : {h : ℤ → ℤ // IsRow K h} → ℝ,
      f = fun g ↦ Real.exp (s * ((g.1 j - g.1 a : ℤ) : ℝ)) := ⟨_, rfl⟩
  have e₁ : a + 1 + ((k + 1 : ℕ) : ℤ) = j + 1 := by omega
  have e₂ : a + 1 + (k : ℤ) = j := by omega
  have p₁ : ∀ g, f₁ g = Real.exp (s * ((g.1 (j + 1) - g.1 (a + 1) : ℤ) : ℝ)) := congrFun hf₁
  have p₂ : ∀ g, f₂ g = Real.exp (s * ((g.1 j - g.1 (a + 1) : ℤ) : ℝ)) := congrFun hf₂
  have t₁ : (both K p q S).Tame f₁ := by
    have := tame_exp_dist (both K p q S) hs (a + 1) (k + 1)
    rw [e₁] at this
    rwa [hf₁]
  have t₂ : (both K p q S).Tame f₂ := by
    have := tame_exp_dist (both K p q S) hs (a + 1) k
    rw [e₂] at this
    rwa [hf₂]
  have x₁ : expoBoth hN hc p q S T s (k + 1) (a + 1) =
      (∑ l ∈ range N, (both K p q S).semi T f₁ (startRow hN hc l)) / N := by
    rw [expoBoth, e₁, hf₁]
  have x₂ : expoBoth hN hc p q S T s k (a + 1) =
      (∑ l ∈ range N, (both K p q S).semi T f₂ (startRow hN hc l)) / N := by
    rw [expoBoth, e₂, hf₂]
  have x₃ : expoBoth hN hc p q S T s (k + 1) a =
      (∑ l ∈ range N, (both K p q S).semi T f₃ (startRow hN hc l)) / N := by
    rw [expoBoth, ← hj, hf₃]
  -- the inequality in time, for every start
  have h₁ : ∀ l ∈ range N, (both K p q S).semi T f₁ (startRow hN hc l) -
      Real.exp (-s) * (both K p q S).semi T f₂ (startRow hN hc l) ≤
        (both K p q S).listMean T (fun L ↦ alongBy (hits (Rule.exclusion K) (L.map label))
          (expWeight s A) a j m n (start c N l)) + E := by
    intro l _
    have h₂ := semi_alongBy_le hp hq (expWeight_mono hs A) (expWeight_nonneg hs A)
      (expWeight_le hs A) hma haj hR (show j + R + 1 ≤ n by omega) hS hT (startRow hN hc l)
    have h₃ : (fun g : {h : ℤ → ℤ // IsRow K h} ↦
        alongBy (hits (Rule.exclusion K) []) (expWeight s A) a j m n g.1) =
          fun g ↦ f₁ g + -Real.exp (-s) * f₂ g := funext fun g ↦ by
      have h₄ : g.1 (j + 1) - g.1 (a + 1) ≤ A := by
        have h₅ := (g.2.sub_mem (a + 1) (k + 1)).2
        rwa [e₁, ← hA] at h₅
      have h₆ : alongBy (hits (Rule.exclusion K) []) (expWeight s A) a j m n g.1 =
          along (Rule.exclusion K) [] (expWeight s A) a j m n g.1 := rfl
      rw [h₆, along_expWeight (Rule.exclusion K) haj (show m ≤ j by omega) (show j < n by omega)
        g.2.up h₄ s, p₁, p₂]
      ring
    rw [h₃, Variance.semi_add_fun t₁ (Variance.tame_mul_left t₂ _), Variance.semi_mul_left,
      ← hE] at h₂
    have h₄ : ((startRow hN hc l : {h : ℤ → ℤ // IsRow K h}) : ℤ → ℤ) = start c N l := rfl
    rw [h₄] at h₂
    linarith
  -- the mean at the start, summed over the starts
  have h₂ : ∑ l ∈ range N, (both K p q S).listMean T (fun L ↦ alongBy (hits (Rule.exclusion K)
      (L.map label)) (expWeight s A) a j m n (start c N l)) ≤
        κ * ∑ l ∈ range N, (both K p q S).semi T f₃ (startRow hN hc l) := by
    rw [hκ, hf₃]
    exact sum_listMean_start_le hN hc hp hq hT hs hj hmn
  have h₃ := Finset.sum_le_sum h₁
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul] at h₃
  have h₄ : stepError K p q T s (k + 1) * (((a - m : ℤ) : ℝ)⁻¹ + (R : ℝ)⁻¹) = E := by
    rw [hE, hA', stepError]
  rw [h₄, x₁, x₂, x₃, ← hκ]
  have hν : (N : ℝ) * (N : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hN'.ne'
  have h₅ : ∑ l ∈ range N, (both K p q S).semi T f₁ (startRow hN hc l) ≤
      Real.exp (-s) * ∑ l ∈ range N, (both K p q S).semi T f₂ (startRow hN hc l) +
        κ * ∑ l ∈ range N, (both K p q S).semi T f₃ (startRow hN hc l) + N * E := by
    linarith
  refine (div_le_div_of_nonneg_right h₅ hN'.le).trans (le_of_eq ?_)
  linear_combination E * hν

/-- The induction step for real numbers: `u` and `v` are the errors at two neighbouring places. -/
theorem step_close {b θ C C' C₁ X u v x y z : ℝ} {β : ℝ} {k : ℕ} (hb : 0 ≤ b) (hb₁ : b ≤ 1)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1 / 4) (hβ : b * β ^ k + θ * β ^ (k + 1) = β ^ (k + 1)) (hC : 0 ≤ C)
    (hC₁ : 0 ≤ C₁) (hX : 0 ≤ X) (hC' : C' = X + 2 * C + 4 * C₁) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (huv : v ≤ 2 * u) (h₁ : z ≤ b * x + θ * y + C₁ * v) (h₂ : x ≤ β ^ k + C * u)
    (h₃ : y ≤ β ^ (k + 1) + C' * v) : z ≤ β ^ (k + 1) + C' * u := by
  have hC'₀ : 0 ≤ C' := by
    rw [hC']
    linarith
  have k₁ := mul_le_mul_of_nonneg_left h₂ hb
  have k₂ := mul_le_mul_of_nonneg_left h₃ hθ₀
  have k₃ : b * (C * u) ≤ C * u := mul_le_of_le_one_left (mul_nonneg hC hu) hb₁
  have k₄ : θ * (C' * v) ≤ 1 / 4 * (C' * (2 * u)) :=
    mul_le_mul hθ₁ (mul_le_mul_of_nonneg_left huv hC'₀) (mul_nonneg hC'₀ hv) (by norm_num)
  have k₅ : C₁ * v ≤ C₁ * (2 * u) := mul_le_mul_of_nonneg_left huv hC₁
  have k₆ : (C + C' / 2 + 2 * C₁) * u ≤ C' * u := mul_le_mul_of_nonneg_right (by linarith) hu
  rw [mul_add] at k₁ k₂
  linarith

/-- The errors at two neighbouring places. -/
theorem gap_le {b m R : ℤ} (hb : m + 1 ≤ b) (hR : 0 < R) :
    0 ≤ ((b + 1 - m : ℤ) : ℝ)⁻¹ + (R : ℝ)⁻¹ ∧ ((b - m : ℤ) : ℝ)⁻¹ + (R : ℝ)⁻¹ ≤
      2 * (((b + 1 - m : ℤ) : ℝ)⁻¹ + (R : ℝ)⁻¹) := by
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = ((b - m : ℤ) : ℝ) := ⟨_, rfl⟩
  have hD₁ : 1 ≤ D := by
    rw [hD]
    exact_mod_cast (show (1 : ℤ) ≤ b - m by omega)
  have hD₂ : ((b + 1 - m : ℤ) : ℝ) = D + 1 := by
    rw [hD]
    push_cast
    ring
  have hD₃ : 0 < D := by linarith
  have hD₄ : 0 < D + 1 := by linarith
  have hR₀ : 0 ≤ (R : ℝ)⁻¹ := inv_nonneg.2 (by exact_mod_cast hR.le)
  have h₁ : D⁻¹ ≤ 2 * (D + 1)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hD₄, mul_add, mul_one, inv_mul_cancel₀ hD₃.ne']
    have h₅ : D⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hD₁
    linarith
  rw [← hD, hD₂]
  exact ⟨add_nonneg (inv_nonneg.2 hD₄.le) hR₀, by linarith⟩

/-- **Exponential moments of distances.**  For a small exponent `s ≥ 0` the mean for the distance
`k` is at most the `k`-th power of one number, which does not depend on the rates, plus an error
that gets small far from both ends of the places with clocks.  The error is the same for all times
up to `T`. -/
theorem expoBoth_le (hp : 0 ≤ p) (hq : 0 ≤ q) (T : ℝ) (hs : 0 ≤ s)
    (hsK : ((K : ℝ) + 1) * ((Real.exp s - 1) * Real.exp (3 * s)) ≤ 1 / 4) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {t : ℝ}, 0 ≤ t → t ≤ T → ∀ {c N : ℕ} (hN : 0 < N) (hc : c ≤ K * N)
      {S : Finset ℤ} {m n a R : ℤ}, S = Ico (m + 1) n → m < a → 0 < R → a + (k : ℤ) + R ≤ n →
        expoBoth hN hc p q S t s k a ≤
          (Real.exp (-s) / (1 - ((c : ℝ) / N + 1) * ((Real.exp s - 1) * Real.exp (3 * s)))) ^ k +
            C * (((a - m : ℤ) : ℝ)⁻¹ + (R : ℝ)⁻¹) := by
  induction k with
  | zero =>
    refine ⟨0, le_rfl, ?_⟩
    intros
    rw [expoBoth_zero, pow_zero, zero_mul, add_zero]
  | succ k ih =>
    obtain ⟨C, hC, h₁⟩ := ih
    obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℝ, C₁ = stepError K p q T s (k + 1) := ⟨_, rfl⟩
    have hC₁' : 0 ≤ C₁ := by
      rw [hC₁]
      exact stepError_nonneg K p q T hs (k + 1)
    obtain ⟨X, hX⟩ : ∃ X : ℝ, X = Real.exp (s * (K * ((k + 1 : ℕ) : ℝ))) := ⟨_, rfl⟩
    have hX₀ : 0 < X := by
      rw [hX]
      exact Real.exp_pos _
    obtain ⟨C', hC'⟩ : ∃ C' : ℝ, C' = X + 2 * C + 4 * C₁ := ⟨_, rfl⟩
    have hC'₀ : 0 ≤ C' := by
      rw [hC']
      linarith
    refine ⟨C', hC'₀, ?_⟩
    intro t ht htT c N hN hc S m n a R hS hma hR han
    have htC : stepError K p q t s (k + 1) ≤ C₁ := by
      rw [hC₁]
      exact stepError_mono K p q ht htT hs (k + 1)
    have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
    obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = ((c : ℝ) / N + 1) * ((Real.exp s - 1) * Real.exp (3 * s)) :=
      ⟨_, rfl⟩
    have hκ : 0 ≤ (Real.exp s - 1) * Real.exp (3 * s) :=
      mul_nonneg (exp_sub_one_nonneg hs) (Real.exp_pos _).le
    have hθ₀ : 0 ≤ θ := by
      rw [hθ]
      exact mul_nonneg (by positivity) hκ
    have hθ₁ : θ ≤ 1 / 4 := by
      rw [hθ]
      refine (mul_le_mul_of_nonneg_right ?_ hκ).trans hsK
      have h₂ : (c : ℝ) / N ≤ K := by
        rw [div_le_iff₀ hN']
        exact_mod_cast hc
      linarith
    obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = Real.exp (-s) / (1 - θ) := ⟨_, rfl⟩
    have hβ₀ : 0 ≤ β := by
      rw [hβ]
      exact div_nonneg (Real.exp_pos _).le (by linarith)
    have hβ₁ : β * (1 - θ) = Real.exp (-s) := by
      rw [hβ]
      exact div_mul_cancel₀ _ (show (0 : ℝ) < 1 - θ by linarith).ne'
    have hβ₂ : Real.exp (-s) * β ^ k + θ * β ^ (k + 1) = β ^ (k + 1) := by
      rw [pow_succ]
      linear_combination (-(β ^ k)) * hβ₁
    have he : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have hR₀ : 0 ≤ (R : ℝ)⁻¹ := inv_nonneg.2 (by exact_mod_cast hR.le)
    rw [← hθ, ← hβ]
    -- from the left end to the right
    have key : ∀ b : ℤ, m + 1 ≤ b → b + ((k + 1 : ℕ) : ℤ) + R ≤ n →
        expoBoth hN hc p q S t s (k + 1) b ≤
          β ^ (k + 1) + C' * (((b - m : ℤ) : ℝ)⁻¹ + (R : ℝ)⁻¹) := by
      intro b hb
      induction b, hb using Int.leInduction with
      | base =>
        intro _
        have h₂ := expoBoth_le_exp hN hc hp hq S ht hs (k + 1) (m + 1)
        rw [← hX] at h₂
        have h₃ : ((m + 1 - m : ℤ) : ℝ) = 1 := by
          rw [add_sub_cancel_left, Int.cast_one]
        have h₄ := pow_nonneg hβ₀ (k + 1)
        have h₅ := mul_nonneg hC'₀ hR₀
        rw [h₃, inv_one, mul_add, mul_one]
        linarith
      | succ b hb ih₂ =>
        intro hbn
        obtain ⟨g₁, g₂⟩ := gap_le hb hR
        have g₃ : 0 ≤ ((b - m : ℤ) : ℝ)⁻¹ + (R : ℝ)⁻¹ :=
          add_nonneg (inv_nonneg.2 (by exact_mod_cast (show (0 : ℤ) ≤ b - m by omega))) hR₀
        have h₂ := (expoBoth_step hN hc hp hq hS ht hs (k := k) (show m < b by omega) hR
          hbn).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right htC g₃))
        have h₃ := h₁ ht htT hN hc hS (show m < b + 1 by omega) hR
          (show b + 1 + (k : ℤ) + R ≤ n by omega)
        rw [← hθ] at h₂
        rw [← hθ, ← hβ] at h₃
        exact step_close (Real.exp_pos _).le he hθ₀ hθ₁ hβ₂ hC hC₁' hX₀.le hC' g₁ g₃ g₂ h₂ h₃
          (ih₂ (by omega))
    exact key a (by omega) han

end Recursion

end GroupApproximation.KExclusion.Both
