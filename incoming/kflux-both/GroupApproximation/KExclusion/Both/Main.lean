import GroupApproximation.KExclusion.Both.Leap
import GroupApproximation.KExclusion.Both.Moments

/-!
# K-exclusion with jumps in both directions: particle numbers stay close to their mean

`numbersStayClose` proves the statement of `KExclusion/Both/Statement`.

*From rows to heights.*  A row `x` has a height function, with the steps `x i = h i - h (i - 1)`
(`Steps`, `height`).  A jump from `k` to `k + 1` lowers the height at `k` by one, a jump from
`k + 1` to `k` raises it by one, and nothing else changes (`steps_down`, `steps_up`).  So the row
after any jumps has the heights after the same rings (`steps_run`), and the number of particles in
`k` neighbouring places is a distance of heights.

*From even starts to whole starts.*  The heights of an even start of the density `ρ` differ from
`ρ * q` by at most one.  So they differ by at most three from every start `(c * q + l) / N` with
nearly the same density, on all places that matter, and they do so after any rings
(`hits_le_on`).  For the mean over these starts there is `both_mean_le`.

*The constant* is `2 ^ n * (2 * e * n ! * (16 * (K + 1)) ^ n)`.  The rates `p` and `q` enter only
the error from the two ends of the stretch with clocks.
-/

set_option autoImplicit false

open Finset (Icc range)
open scoped Nat

namespace GroupApproximation.KExclusion.Both

open Numbers Growth Growth.Rings

/-! ### One jump, on rows and on heights -/

section Jump

variable {K : ℕ} {x : ℤ → ℕ} {h : ℤ → ℤ}

/-- `h` is a height function of the row `x`: its steps are the numbers of particles. -/
def Steps (x : ℤ → ℕ) (h : ℤ → ℤ) : Prop :=
  ∀ i, h i = h (i - 1) + x i

/-- A jump from `k + 1` to `k` raises the height at `k`. -/
theorem steps_up (hx : Steps x h) (k : ℤ) :
    Steps (leap K (k + 1) k x) ((Rule.exclusion K).ringAt k h) := by
  intro i
  have h₁ := hx k
  have h₂ := hx (k + 1)
  rw [add_sub_cancel_right] at h₂
  have e : (Rule.exclusion K).ringAt k h k = exclusionStep K (h (k - 1)) (h k) (h (k + 1)) :=
    Rule.ring_self _ k h
  by_cases hi : i = k
  · rw [hi, e, Rule.ring_ne _ (show k - 1 ≠ k by omega), leap_to]
    unfold exclusionStep
    split_ifs <;> omega
  · by_cases hi' : i = k + 1
    · rw [hi', add_sub_cancel_right, e, Rule.ring_ne _ (show k + 1 ≠ k by omega),
        leap_from (show k + 1 ≠ k by omega)]
      unfold exclusionStep
      split_ifs <;> omega
    · rw [Rule.ring_ne _ hi, Rule.ring_ne _ (show i - 1 ≠ k by omega), leap_ne hi' hi]
      exact hx i

/-- A jump from `k` to `k + 1` lowers the height at `k`. -/
theorem steps_down (hx : Steps x h) (k : ℤ) :
    Steps (leap K k (k + 1) x) (down (Rule.exclusion K) k h) := by
  intro i
  have h₁ := hx k
  have h₂ := hx (k + 1)
  rw [add_sub_cancel_right] at h₂
  have e : down (Rule.exclusion K) k h k =
      -exclusionStep K (-h (k + 1)) (-h k) (-h (k - 1)) :=
    (down_self _ k h).trans (low_exclusion K _ _ _)
  by_cases hi : i = k
  · rw [hi, e, down_ne _ (show k - 1 ≠ k by omega), leap_from (show k ≠ k + 1 by omega)]
    unfold exclusionStep
    split_ifs <;> omega
  · by_cases hi' : i = k + 1
    · rw [hi', add_sub_cancel_right, e, down_ne _ (show k + 1 ≠ k by omega), leap_to]
      unfold exclusionStep
      split_ifs <;> omega
    · rw [down_ne _ hi, down_ne _ (show i - 1 ≠ k by omega), leap_ne hi hi']
      exact hx i

/-- **Rows and heights move together.** -/
theorem steps_run {p q : ℝ} {A : Finset ℤ} (l : List (A × Bool)) :
    ∀ {x : ℤ → ℕ} {h : ℤ → ℤ}, Steps x h →
      Steps ((clocks K p q A).run x l) (hits (Rule.exclusion K) (l.map label) h) := by
  induction l with
  | nil => exact fun hx ↦ hx
  | cons c l ih =>
    intro x h hx
    have h₁ : Steps ((clocks K p q A).move c x) (hit (Rule.exclusion K) (label c) h) := by
      rcases c with ⟨i, _ | _⟩
      · exact steps_up hx (i : ℤ)
      · exact steps_down hx (i : ℤ)
    exact ih h₁

end Jump

/-! ### The height function of a row -/

/-- The height function of a row that is zero at the place zero. -/
def height (x : ℤ → ℕ) (q : ℤ) : ℤ :=
  ∑ i ∈ range q.toNat, (x ((i : ℤ) + 1) : ℤ) - ∑ i ∈ range (-q).toNat, (x (-(i : ℤ)) : ℤ)

theorem height_zero (x : ℤ → ℕ) : height x 0 = 0 := by
  have e₁ : (0 : ℤ).toNat = 0 := rfl
  have e₂ : (-0 : ℤ).toNat = 0 := rfl
  unfold height
  rw [e₁, e₂, Finset.sum_range_zero, Finset.sum_range_zero, sub_zero]

theorem steps_height (x : ℤ → ℕ) : Steps x (height x) := by
  intro q
  rcases (show 0 ≤ q - 1 ∨ 0 ≤ -q by omega) with hq | hq
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hq
    obtain rfl : q = (n : ℤ) + 1 := by omega
    have e₁ : ((n : ℤ) + 1).toNat = n + 1 := by omega
    have e₂ : ((n : ℤ) + 1 - 1).toNat = n := by omega
    have e₃ : (-((n : ℤ) + 1)).toNat = 0 := by omega
    have e₄ : (-((n : ℤ) + 1 - 1)).toNat = 0 := by omega
    unfold height
    rw [e₁, e₂, e₃, e₄, Finset.sum_range_succ]
    ring
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hq
    obtain rfl : q = -(n : ℤ) := by omega
    have e₁ : (-(n : ℤ)).toNat = 0 := by omega
    have e₂ : (-(n : ℤ) - 1).toNat = 0 := by omega
    have e₃ : (-(-(n : ℤ))).toNat = n := by omega
    have e₄ : (-(-(n : ℤ) - 1)).toNat = n + 1 := by omega
    unfold height
    rw [e₁, e₂, e₃, e₄, Finset.sum_range_succ]
    ring

/-- The number of particles in neighbouring places is a distance of heights. -/
theorem Steps.excess_eq {x : ℤ → ℕ} {h : ℤ → ℤ} (hx : Steps x h) (ρ : ℝ) (z : ℤ) (k : ℕ) :
    excess ρ z k x = ((h (z - 1 + k) - h (z - 1) : ℤ) : ℝ) - ρ * k := by
  have h₁ : ∀ k : ℕ, ∑ i ∈ range k, (x (z + i) : ℝ) =
      ((h (z - 1 + k) - h (z - 1) : ℤ) : ℝ) := by
    intro k
    induction k with
    | zero => rw [Finset.sum_range_zero, Nat.cast_zero, add_zero, sub_self, Int.cast_zero]
    | succ k ih =>
      have h₂ := hx (z + k)
      have e₁ : z + (k : ℤ) - 1 = z - 1 + k := by ring
      have e₂ : z - 1 + ((k + 1 : ℕ) : ℤ) = z + k := by
        push_cast
        ring
      rw [e₁] at h₂
      rw [Finset.sum_range_succ, ih, e₂, h₂]
      push_cast
      ring
  rw [excess, h₁]

/-- The heights of an even start are close to a straight line. -/
theorem abs_height_sub_le {K : ℕ} {ρ : ℝ} {x : ℤ → ℕ} (hx : IsEven K ρ x) (q : ℤ) :
    |(height x q : ℝ) - ρ * q| ≤ 1 := by
  have hs := steps_height x
  have h₀ := height_zero x
  rcases (show 0 ≤ q ∨ 0 ≤ -q by omega) with hq | hq
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hq
    have h₁ := hx.even 1 n
    have e₁ : (1 : ℤ) - 1 = 0 := sub_self 1
    rw [hs.excess_eq, e₁, zero_add, h₀, sub_zero] at h₁
    rwa [Int.cast_natCast]
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hq
    obtain rfl : q = -(n : ℤ) := by omega
    have h₁ := hx.even (-(n : ℤ) + 1) n
    have e₁ : -(n : ℤ) + 1 - 1 = -(n : ℤ) := add_sub_cancel_right _ _
    have e₂ : ((0 - height x (-(n : ℤ)) : ℤ) : ℝ) - ρ * n =
        -((height x (-(n : ℤ)) : ℝ) - ρ * ((-(n : ℤ) : ℤ) : ℝ)) := by
      push_cast
      ring
    rwa [hs.excess_eq, e₁, neg_add_cancel, h₀, e₂, abs_neg] at h₁

/-! ### Profiles that are close on a window stay close there -/

theorem hit_le_at (G : Rule) {k t : ℤ} (b : Bool) {h g : ℤ → ℤ} (h₁ : h (k - 1) ≤ g (k - 1) + t)
    (h₂ : h k ≤ g k + t) (h₃ : h (k + 1) ≤ g (k + 1) + t) :
    hit G (k, b) h k ≤ hit G (k, b) g k + t := by
  cases b
  · have e : ∀ p, hit G (k, false) p k = G.g (p (k - 1)) (p k) (p (k + 1)) := G.ring_self k
    rw [e, e, ← G.add]
    exact G.mono h₁ h₂ h₃
  · have e : ∀ p, hit G (k, true) p k = low G (p (k - 1)) (p k) (p (k + 1)) := down_self G k
    rw [e, e, ← low_add]
    exact low_mono G h₁ h₂ h₃

/-- If `h ≤ g + t` on the places from `-M - 1` to `M + 1`, then this stays so, if only places from
`-M` to `M` ring. -/
theorem hits_le_on (G : Rule) {M t : ℤ} (L : List (ℤ × Bool)) :
    ∀ {h g : ℤ → ℤ}, (∀ c ∈ L, -M ≤ c.1 ∧ c.1 ≤ M) →
      (∀ q, -M - 1 ≤ q → q ≤ M + 1 → h q ≤ g q + t) →
        ∀ q, -M - 1 ≤ q → q ≤ M + 1 → hits G L h q ≤ hits G L g q + t := by
  induction L with
  | nil => exact fun _ hc ↦ hc
  | cons c L ih =>
    intro h g hL hc
    obtain ⟨k, b⟩ := c
    obtain ⟨hk₁, hk₂⟩ : -M ≤ k ∧ k ≤ M := hL (k, b) List.mem_cons_self
    refine ih (h := hit G (k, b) h) (g := hit G (k, b) g)
      (fun c hc' ↦ hL c (List.mem_cons_of_mem (k, b) hc')) fun q h₁ h₂ ↦ ?_
    by_cases hq : q = k
    · rw [hq]
      exact hit_le_at G b (hc _ (by omega) (by omega)) (hc _ (by omega) (by omega))
        (hc _ (by omega) (by omega))
    · rw [hit_ne G (c := (k, b)) hq, hit_ne G (c := (k, b)) hq]
      exact hc q h₁ h₂

/-! ### One whole start -/

section Compare

variable {K : ℕ} {p q ρ t s : ℝ} {c N l : ℕ} {x : ℤ → ℕ} {M : ℤ} {S : Finset ℤ}

/-- The heights of an even start and a whole start of nearly the same density differ by at most
three, after any rings. -/
theorem run_near (hS : S = Icc (-M) M) (hN : 0 < N) (hl : l < N) (hc : c ≤ K * N)
    (h₁ : (c : ℝ) ≤ ρ * N) (h₂ : ρ * N ≤ c + 1) (hx : IsEven K ρ x) (hM : M + 1 ≤ N)
    (L : List (S × Bool)) {y : ℤ} (hy₁ : -M - 1 ≤ y) (hy₂ : y ≤ M + 1) :
    |(hits (Rule.exclusion K) (L.map label) (height x) y : ℝ) -
      (((both K p q S).run (startRow hN hc l) L).1 y : ℝ)| ≤ 3 := by
  have hL : ∀ c ∈ L.map label, -M ≤ c.1 ∧ c.1 ≤ M := by
    intro c hc'
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hc'
    exact Finset.mem_Icc.1 ((Finset.ext_iff.1 hS (j.1 : ℤ)).1 j.1.2)
  have near : ∀ y, -M - 1 ≤ y → y ≤ M + 1 →
      height x y ≤ start c N l y + 3 ∧ start c N l y ≤ height x y + 3 := by
    intro y hy₁ hy₂
    have a₁ := abs_le.1 (abs_height_sub_le hx y)
    have a₂ := abs_le.1 (abs_sub_start_le hN hl h₁ h₂ (x := y) (by omega) (by omega))
    constructor
    · exact_mod_cast (show (height x y : ℝ) ≤ (start c N l y : ℝ) + 3 by linarith [a₁.2, a₂.2])
    · exact_mod_cast (show (start c N l y : ℝ) ≤ (height x y : ℝ) + 3 by linarith [a₁.1, a₂.1])
  have b₁ := hits_le_on (Rule.exclusion K) (L.map label) hL (fun y h h' ↦ (near y h h').1) y hy₁ hy₂
  have b₂ := hits_le_on (Rule.exclusion K) (L.map label) hL (fun y h h' ↦ (near y h h').2) y hy₁ hy₂
  have e : ((both K p q S).run (startRow hN hc l) L).1 y =
      hits (Rule.exclusion K) (L.map label) (start c N l) y :=
    congrFun (coe_run_both L (startRow hN hc l)) y
  obtain ⟨u, hu⟩ : ∃ u : ℤ, u = hits (Rule.exclusion K) (L.map label) (height x) y := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ℤ, v = hits (Rule.exclusion K) (L.map label) (start c N l) y := ⟨_, rfl⟩
  rw [← hu, ← hv] at b₁ b₂
  rw [e, ← hu, ← hv]
  have c₁ : (u : ℝ) ≤ v + 3 := by exact_mod_cast b₁
  have c₂ : (v : ℝ) ≤ u + 3 := by exact_mod_cast b₂
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The number of particles after some jumps, compared with a distance for a whole start. -/
theorem abs_excess_run_le (hS : S = Icc (-M) M) (hN : 0 < N) (hl : l < N) (hc : c ≤ K * N)
    (h₁ : (c : ℝ) ≤ ρ * N) (h₂ : ρ * N ≤ c + 1) (hx : IsEven K ρ x) (hM : M + 1 ≤ N) {z : ℤ} {k : ℕ}
    (hz₁ : -M - 1 ≤ z - 1) (hz₂ : z - 1 + k ≤ M + 1) (hk : k ≤ N) (L : List (S × Bool)) :
    |excess ρ z k ((clocks K p q S).run x L)| ≤
      |((((both K p q S).run (startRow hN hc l) L).1 (z - 1 + k) -
        ((both K p q S).run (startRow hN hc l) L).1 (z - 1) : ℤ) : ℝ) - (c : ℝ) / N * k| + 7 := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = (c : ℝ) / N := ⟨_, rfl⟩
  have hdc : d * N = c := by
    rw [hd]
    exact div_mul_cancel₀ _ hN'.ne'
  -- the expected numbers differ by at most one
  have h₃ : |(d - ρ) * k| ≤ 1 := by
    have a₁ : (k : ℝ) ≤ N := Nat.cast_le.2 hk
    have a₂ : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have a₃ : 0 ≤ ρ - d := by
      refine le_of_mul_le_mul_right ?_ hN'
      linarith
    have a₄ := mul_le_mul_of_nonneg_left a₁ a₃
    have a₅ := mul_nonneg a₃ a₂
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have a₁ := abs_le.1 (run_near (p := p) (q := q) hS hN hl hc h₁ h₂ hx hM L
    (y := z - 1 + k) (by omega) hz₂)
  have a₂ := abs_le.1 (run_near (p := p) (q := q) hS hN hl hc h₁ h₂ hx hM L
    (y := z - 1) hz₁ (by omega))
  have a₃ := abs_le.1 h₃
  rw [(steps_run L (steps_height x)).excess_eq, ← hd]
  obtain ⟨g, hg⟩ : ∃ g : ℤ → ℤ, g = ((both K p q S).run (startRow hN hc l) L).1 := ⟨_, rfl⟩
  rw [← hg] at a₁ a₂ ⊢
  have a₄ := abs_le.1 (le_refl |((g (z - 1 + k) - g (z - 1) : ℤ) : ℝ) - d * k|)
  rw [Int.cast_sub] at a₄ ⊢
  rw [Int.cast_sub]
  exact abs_le.2 ⟨by linarith [a₁.1, a₂.2, a₃.1, a₄.1], by linarith [a₁.2, a₂.1, a₃.2, a₄.2]⟩

/-- **One whole start.**  The mean for an even start is bounded by a mean of exponential functions
for any whole start of nearly the same density. -/
theorem clocks_le_both (hp : 0 ≤ p) (hq : 0 ≤ q) (ht : 0 ≤ t) (hs : 0 < s) (hS : S = Icc (-M) M)
    (hN : 0 < N) (hl : l < N) (hc : c ≤ K * N) (h₁ : (c : ℝ) ≤ ρ * N) (h₂ : ρ * N ≤ c + 1)
    (hx : IsEven K ρ x) (hM : M + 1 ≤ N) {z : ℤ} {k : ℕ} (hz₁ : -M - 1 ≤ z - 1)
    (hz₂ : z - 1 + k ≤ M + 1) (hk : k ≤ N) (n : ℕ) :
    (clocks K p q S).semi t (fun y ↦ |excess ρ z k y| ^ n) x ≤
      2 ^ n * (n ! / s ^ n * Real.exp (5 * s)) * (both K p q S).semi t
        (fun g ↦ Real.exp (s * (((g.1 (z - 1 + k) - g.1 (z - 1) : ℤ) : ℝ) - (c : ℝ) / N * k)) +
          Real.exp (-(s * (((g.1 (z - 1 + k) - g.1 (z - 1) : ℤ) : ℝ) - (c : ℝ) / N * k))))
            (startRow hN hc l) := by
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = 2 ^ n * (n ! / s ^ n * Real.exp (5 * s)) := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : {h : ℤ → ℤ // IsRow K h} → ℝ, f = fun g ↦
    Real.exp (s * (((g.1 (z - 1 + k) - g.1 (z - 1) : ℤ) : ℝ) - (c : ℝ) / N * k)) +
      Real.exp (-(s * (((g.1 (z - 1 + k) - g.1 (z - 1) : ℤ) : ℝ) - (c : ℝ) / N * k))) := ⟨_, rfl⟩
  rw [← hQ, ← hf]
  -- the comparison after any rings
  have key : ∀ L : List (S × Bool), |excess ρ z k ((clocks K p q S).run x L)| ^ n ≤
      Q * f ((both K p q S).run (startRow hN hc l) L) := by
    intro L
    have a₁ := abs_excess_run_le (p := p) (q := q) hS hN hl hc h₁ h₂ hx hM hz₁ hz₂ hk L
    rw [hf, hQ]
    obtain ⟨y, hy⟩ : ∃ y : ℝ, y = (((((both K p q S).run (startRow hN hc l) L).1 (z - 1 + k) -
      ((both K p q S).run (startRow hN hc l) L).1 (z - 1) : ℤ) : ℝ) - (c : ℝ) / N * k) := ⟨_, rfl⟩
    rw [← hy] at a₁
    have a₂ : |y| + 7 ≤ 2 * (|y| + 5) := by linarith [abs_nonneg y]
    have a₃ := pow_le_pow_left₀ (abs_nonneg _) (a₁.trans a₂) n
    rw [mul_pow] at a₃
    have a₄ := mul_le_mul_of_nonneg_left (pow_le_exp hs y n) (pow_nonneg zero_le_two n)
    rw [← mul_assoc] at a₄
    have a₅ := a₃.trans a₄
    rw [hy] at a₅
    exact a₅
  -- the sums over all rings
  have t₁ : (both K p q S).Tame f := by
    rw [hf]
    refine tame_of_bounded (M := 2 * Real.exp (s * (K * k + |(c : ℝ) / N * k|))) fun g ↦ ?_
    have a₁ : (0 : ℝ) ≤ ((g.1 (z - 1 + k) - g.1 (z - 1) : ℤ) : ℝ) := by
      exact_mod_cast (g.2.sub_mem (z - 1) k).1
    have a₂ : ((g.1 (z - 1 + k) - g.1 (z - 1) : ℤ) : ℝ) ≤ (K : ℝ) * k := by
      exact_mod_cast (g.2.sub_mem (z - 1) k).2
    have a₃ := abs_le.1 (le_refl |(c : ℝ) / N * k|)
    have a₄ : Real.exp (s * (((g.1 (z - 1 + k) - g.1 (z - 1) : ℤ) : ℝ) - (c : ℝ) / N * k)) ≤
        Real.exp (s * (K * k + |(c : ℝ) / N * k|)) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [a₃.1]) hs.le)
    have a₅ : Real.exp (-(s * (((g.1 (z - 1 + k) - g.1 (z - 1) : ℤ) : ℝ) - (c : ℝ) / N * k))) ≤
        Real.exp (s * (K * k + |(c : ℝ) / N * k|)) := by
      rw [← mul_neg]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [a₃.2]) hs.le)
    rw [abs_of_nonneg (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
    linarith
  have hw : ∀ L : List (S × Bool), 0 ≤ (both K p q S).weight t L :=
    weight_nonneg (both_nonneg hp hq) ht
  have s₁ := (t₁.summable t (startRow hN hc l)).hasSum.mul_left Q
  have s₂ : ∀ L : List (S × Bool), (both K p q S).weight t L *
      |excess ρ z k ((clocks K p q S).run x L)| ^ n ≤
        Q * ((both K p q S).weight t L * f ((both K p q S).run (startRow hN hc l) L)) := fun L ↦
    (mul_le_mul_of_nonneg_left (key L) (hw L)).trans_eq (mul_left_comm _ _ _)
  have s₃ : Summable fun L : List (S × Bool) ↦ (both K p q S).weight t L *
      |excess ρ z k ((clocks K p q S).run x L)| ^ n :=
    Summable.of_nonneg_of_le
      (fun L ↦ mul_nonneg (hw L) (pow_nonneg (abs_nonneg _) n)) s₂ s₁.summable
  -- in both processes the same rings have the same probability
  have s₄ : (clocks K p q S).semi t (fun y ↦ |excess ρ z k y| ^ n) x =
      ∑' L : List (S × Bool), (both K p q S).weight t L *
        |excess ρ z k ((clocks K p q S).run x L)| ^ n :=
    tsum_congr fun L ↦ congrArg (fun w : ℝ ↦ w * |excess ρ z k ((clocks K p q S).run x L)| ^ n)
      (rfl : (clocks K p q S).weight t L = (both K p q S).weight t L)
  rw [s₄]
  exact hasSum_le s₂ s₃.hasSum s₁

end Compare

/-! ### The result -/

/-- The exponent `1 / (16 * (K + 1) * √k)`, and what is needed of it. -/
theorem exists_exponent (K k : ℕ) (hk : 1 ≤ k) : ∃ s : ℝ, 0 < s ∧ 16 * s ≤ 1 ∧
    16 * (((K : ℝ) + 1) * s) ≤ 1 ∧ (k : ℝ) * (9 * (((K : ℝ) + 1) * s) ^ 2) = 9 / 256 ∧
      s = (16 * ((K : ℝ) + 1) * √(k : ℝ))⁻¹ := by
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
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
  have hw : r * (16 * (((K : ℝ) + 1) * s)) = 1 := by
    have a₁ : r * (16 * (((K : ℝ) + 1) * s)) = A * s := by
      rw [hA]
      ring
    exact a₁.trans hsA
  refine ⟨s, hs₀, (mul_le_mul_of_nonneg_right hA₁ hs₀.le).trans_eq hsA, ?_, ?_, ?_⟩
  · have a₁ : 0 ≤ 16 * (((K : ℝ) + 1) * s) := by positivity
    exact (le_mul_of_one_le_left a₁ hr₁).trans_eq hw
  · have a₁ : (k : ℝ) * (9 * (((K : ℝ) + 1) * s) ^ 2) =
        9 / 256 * (r * (16 * (((K : ℝ) + 1) * s))) ^ 2 := by
      rw [← hr₂]
      ring
    rw [a₁, hw, one_pow, mul_one]
  · rw [hs, hA, hr]

/-- **Particle numbers stay close to their mean**, for jumps in both directions, for all times, and
with one constant for all rates. -/
theorem numbersStayClose : NumbersStayClose := by
  intro K n
  refine ⟨2 ^ n * (2 * Real.exp 1 * (n ! * (16 * ((K : ℝ) + 1)) ^ n)), by positivity, ?_⟩
  intro p q ρ hp hq hρ hρK T z k hk ε hε
  obtain ⟨s, hs₀, hs₁, hsK, hw, hs⟩ := exists_exponent K k hk
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = √(k : ℝ) := ⟨_, rfl⟩
  have hr₀ : 0 ≤ r := by
    rw [hr]
    exact Real.sqrt_nonneg _
  obtain ⟨C, hC, h₁⟩ := both_mean_le K k hp hq T hs₀.le hsK
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = 2 ^ n * (n ! / s ^ n * Real.exp (5 * s)) := ⟨_, rfl⟩
  have hQ₀ : 0 ≤ Q := by
    rw [hQ]
    positivity
  -- the stretch with clocks
  obtain ⟨R, hR⟩ : ∃ R : ℕ, 2 * (Q * C) / ε ≤ R := ⟨_, Nat.le_ceil _⟩
  refine ⟨|z| + k + R + 1, fun m hm x hx t ht ↦ ?_⟩
  have hz₁ := neg_abs_le z
  have hz₂ := le_abs_self z
  obtain ⟨N, hN⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ m + 1 + k by omega)
  have hN₀ : 0 < N := by omega
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN₀
  have hρN : 0 ≤ ρ * N := mul_nonneg hρ hN'.le
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = ⌊ρ * N⌋₊ := ⟨_, rfl⟩
  have hc₁ : (c : ℝ) ≤ ρ * N := by
    rw [hc]
    exact Nat.floor_le hρN
  have hc₂ : ρ * N ≤ c + 1 := by
    rw [hc]
    exact (Nat.lt_floor_add_one _).le
  have hc₃ : c ≤ K * N := by
    have := hc₁.trans (mul_le_mul_of_nonneg_right hρK hN'.le)
    exact_mod_cast this
  -- the mean over the starts
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = (clocks K p q (Icc (-m) m)).semi t
    (fun y ↦ |excess ρ z k y| ^ n) x := ⟨_, rfl⟩
  have h₂ := h₁ ht.1 ht.2 hN₀ hc₃ (z := z - 1) (M := m) (D := (R : ℤ) + 1) (by omega) (by omega)
    (by omega)
  have h₃ := Finset.sum_le_sum fun l (hl : l ∈ range N) ↦
    clocks_le_both hp hq ht.1 hs₀ (rfl : Icc (-m) m = Icc (-m) m) hN₀ (Finset.mem_range.1 hl) hc₃
      hc₁ hc₂ hx (show m + 1 ≤ N by omega) (z := z) (k := k) (by omega) (by omega) (by omega) n
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum, ← hX, ← hQ] at h₃
  have h₄ := h₃.trans (mul_le_mul_of_nonneg_left h₂ hQ₀)
  rw [hw] at h₄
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
  have h₇ : Q * Real.exp (9 / 256) ≤
      2 ^ n * (Real.exp 1 * (n ! * (16 * ((K : ℝ) + 1)) ^ n)) * r ^ n := by
    have a₁ : (n ! : ℝ) / s ^ n = n ! * (16 * ((K : ℝ) + 1)) ^ n * r ^ n := by
      rw [hs, ← hr, inv_pow, div_inv_eq_mul, mul_pow]
      ring
    have a₂ : Real.exp (5 * s) * Real.exp (9 / 256) ≤ Real.exp 1 := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    have a₃ : 0 ≤ 2 ^ n * ((n ! : ℝ) * (16 * ((K : ℝ) + 1)) ^ n * r ^ n) := by positivity
    have a₄ : Q * Real.exp (9 / 256) = 2 ^ n * ((n ! : ℝ) * (16 * ((K : ℝ) + 1)) ^ n * r ^ n) *
        (Real.exp (5 * s) * Real.exp (9 / 256)) := by
      rw [hQ, a₁]
      ring
    rw [a₄]
    exact (mul_le_mul_of_nonneg_left a₂ a₃).trans_eq (by ring)
  rw [← hX, ← hr]
  linarith

end GroupApproximation.KExclusion.Both
