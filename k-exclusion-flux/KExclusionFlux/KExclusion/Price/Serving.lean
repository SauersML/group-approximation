/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Price.Along
public import KExclusionFlux.KExclusion.Price.Inside
public import KExclusionFlux.KExclusion.Price.Tube

/-!
# One cheap way against two, inside the cone

Suppose that the flux of K-exclusion has a corner at the density `p`.  Then there is a whole
interval of directions with one price, the *cone*.  Take a direction `Y / N` inside it, a number
`M ≥ 400` and a number `b₀ > 0`.

`HeightsArePrices.exists_serves`: there are a saving `x` per unit of time and a number `β ≤ b₀`
such that `Serves` is true for all directions near `Y / N`.  So for a chord of about the length
`M * h / x`

* a way in a thin tube around it saves `M * h` with probability at least `exp (-1.05 * β * h)`;
* a way between two given points of the tube of double width saves `(M - 4) * h` with probability
  at most `exp (-0.9 * β * h)`, and `2.2 * M * h` with probability at most `exp (-1.9 * β * h)`.

`exists_serves_of_corner` says the same for some direction inside the cone.

*Proof.*  Let `F x` be the rate of the saving `x` in this direction.  It is convex.  A small saving
is cheap, `F x ≤ b₀ / M * x` for small `x` (`rate_saving_le`), but not cheaper than `x ^ 2 / 4`.
So `F (2 * x) ≤ 5 * F x` for some small `x`, as otherwise `F` would fall too fast
(`exists_saving`).  For this `x` the rates of `1.005 * x` and of `63 / 64 * x` are nearly `F x`,
and the rate of `2.1 * x` is at least `2 * F x`.  For the first statement put ways of a fixed
length along the chord.  For the others fill up a way between two points of the tube to a way in
the direction `Y / N` that is hardly longer than the chord; the filling has the typical price, and
this isn't rare (`rate_ge_of_fill`).

This is the paragraph "One cheap path against two" in Section 3 of the page
`k-exclusion-is-rough-at-every-density-proof` of this repository, for one direction inside the cone.
The remark at the end of its Section 4 says why one direction is enough at a corner.
-/

@[expose] public section

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology

namespace KExclusionFlux.KExclusion.Price

variable {a b w lo hi : ℝ} {N : ℕ} {Y : ℤ}

/-! ### The rate as a function of the price -/

/-- The rate is convex in the price. -/
theorem rate_mix (ha : 0 ≤ a) (hb : 0 ≤ b) {n k k' : ℕ} {y : ℤ} {s s' s'' : ℝ} (hk : 1 ≤ k)
    (hk' : 1 ≤ k') (hs : toll a b 0 y < s) (hs' : toll a b 0 y < s')
    (h : ((k : ℝ) + k') * s'' = k * s + k' * s') :
    ((k : ℝ) + k') * rate a b n y s'' ≤ k * rate a b n y s + k' * rate a b n y s' := by
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hk0' : (0 : ℝ) < k' := Nat.cast_pos.2 hk'
  have h0 : toll a b 0 y < s'' := by
    refine lt_of_mul_lt_mul_left ?_ (add_pos hk0 hk0').le
    rw [h]
    linarith [mul_lt_mul_of_pos_left hs hk0, mul_lt_mul_of_pos_left hs' hk0']
  have h1 := rate_add_le ha hb (k * n) (k' * n) (toll_mul_lt hk hs) (toll_mul_lt hk' hs')
  have h2 := rate_mul ha hb n h0 (hk.trans (Nat.le_add_right k k'))
  have e1 : k * n + k' * n = (k + k') * n := (Nat.add_mul k k' n).symm
  have e2 : (k : ℤ) * y + (k' : ℤ) * y = ((k + k' : ℕ) : ℤ) * y := by
    rw [Nat.cast_add, add_mul]
  have e3 : (k : ℝ) * s + k' * s' = ((k + k' : ℕ) : ℝ) * s'' := by
    rw [Nat.cast_add, h]
  rw [e1, e2, e3, h2, rate_mul ha hb n hs hk, rate_mul ha hb n hs' hk', Nat.cast_add] at h1
  exact h1

/-- A function between `c * x ^ 2` and `β * x` can't always grow by a factor above `5` when `x` is
doubled. -/
theorem exists_saving {F : ℝ → ℝ} {c β x₁ : ℝ} (hc : 0 < c) (hx₁ : 0 < x₁) (h1 : F x₁ ≤ β * x₁)
    (h2 : ∀ x, 0 < x → x ≤ x₁ → c * x ^ 2 ≤ F x) :
    ∃ x, 0 < x ∧ 2 * x ≤ x₁ ∧ F (2 * x) ≤ 5 * F x := by
  by_contra h
  have h0 : ∀ x, 0 < x → 2 * x ≤ x₁ → 5 * F x < F (2 * x) := by
    intro x hx hx'
    by_contra h3
    exact h ⟨x, hx, hx', not_lt.1 h3⟩
  have hle : ∀ i : ℕ, x₁ / 2 ^ i ≤ x₁ := fun i ↦ div_le_self hx₁.le (one_le_pow₀ one_le_two)
  have h3 : ∀ i : ℕ, 5 ^ i * F (x₁ / 2 ^ i) ≤ F x₁ := by
    intro i
    induction i with
    | zero => rw [pow_zero, one_mul, pow_zero, div_one]
    | succ i ih =>
      have e : 2 * (x₁ / 2 ^ (i + 1)) = x₁ / 2 ^ i := by
        rw [pow_succ]
        field_simp
      have h4 := h0 (x₁ / 2 ^ (i + 1)) (div_pos hx₁ (pow_pos two_pos _)) (e.le.trans (hle i))
      rw [e] at h4
      have h5 := mul_le_mul_of_nonneg_left h4.le (pow_nonneg (by norm_num : (0 : ℝ) ≤ 5) i)
      rw [pow_succ, mul_assoc]
      exact h5.trans ih
  obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt (β / (c * x₁)) (by norm_num : (1 : ℝ) < 5 / 4)
  have h4 := (mul_le_mul_of_nonneg_left (h2 _ (div_pos hx₁ (pow_pos two_pos i)) (hle i))
    (pow_nonneg (by norm_num : (0 : ℝ) ≤ 5) i)).trans ((h3 i).trans h1)
  have e : (5 : ℝ) ^ i * (c * (x₁ / 2 ^ i) ^ 2) = (5 / 4) ^ i * (c * x₁) * x₁ := by
    have e1 : ((2 : ℝ) ^ i) ^ 2 = 4 ^ i := by
      rw [← pow_mul, Nat.mul_comm, pow_mul]
      norm_num
    rw [div_pow, div_pow, e1]
    ring
  rw [e] at h4
  have h5 := (div_lt_iff₀ (mul_pos hc hx₁)).1 hi
  exact absurd (le_of_mul_le_mul_right h4 hx₁) (not_le.2 h5)

/-! ### Typical prices near a direction inside the cone -/

/-- The typical price near a direction. -/
theorem typical_le_line (ha : 0 ≤ a) (hb : 0 ≤ b) (hN : 1 ≤ N) (h : typical a b N Y = w * N)
    (t : ℕ) (y : ℤ) :
    typical a b t y ≤ w * t + (a + b) * |(y : ℝ) - Y / N * t| := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 hN
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · have h1 := typical_le ha hb 0 y
    have h2 := toll_zero_le ha hb y
    rw [Nat.cast_zero] at h1 ⊢
    rw [mul_zero, mul_zero, sub_zero, zero_add]
    linarith
  · have h1 := typical_add_le ha hb (t * N) 0 (t * Y) (N * y - t * Y)
    have h2 := typical_le ha hb 0 (N * y - t * Y)
    have h3 := toll_zero_le ha hb (N * y - t * Y)
    have h4 := typical_mul ha hb t y hN
    rw [Nat.mul_comm N t] at h4
    rw [Nat.add_zero, add_sub_cancel, typical_mul ha hb N Y ht, h, h4] at h1
    have h5 : |((N * y - t * Y : ℤ) : ℝ)| = N * |(y : ℝ) - Y / N * t| := by
      have e1 : (N : ℝ) * (Y / N * t) = Y / N * N * t := by ring
      have e2 : ((N * y - t * Y : ℤ) : ℝ) = N * ((y : ℝ) - Y / N * t) := by
        rw [mul_sub, e1, div_mul_cancel₀ _ hN0.ne']
        push_cast
        ring
      rw [e2, abs_mul, abs_of_pos hN0]
    rw [h5] at h3
    rw [Nat.cast_zero] at h2
    refine le_of_mul_le_mul_left ?_ hN0
    linarith

/-- **Filling up.**  A cheap way whose direction is only roughly right becomes, with a further way
of typical price, a way in the direction `Y / N`.  So it is as rare as a cheap way in this
direction. -/
theorem rate_ge_of_fill (ha : 0 ≤ a) (hb : 0 ≤ b) (hw : Level a b w lo hi) (hN : 1 ≤ N)
    {κ D g u : ℝ} (hlo : lo + κ ≤ Y / N) (hhi : Y / N + κ ≤ hi) {t T : ℕ} {y : ℤ} (hT : 1 ≤ T)
    (hy : |(y : ℝ) - Y / N * t| ≤ D) (htT : t < T * N) (hD : D ≤ κ * (((T * N : ℕ) : ℝ) - t))
    (hs : toll a b 0 y < typical a b t y - g) (hu : toll a b 0 Y < (w - u) * N)
    (hg : ((T * N : ℕ) : ℝ) * u < g - (a + b) * D) :
    T * rate a b N Y ((w - u) * N) ≤ rate a b t y (typical a b t y - g) := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 hN
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = Y / N := ⟨_, rfl⟩
  have hvN : v * N = Y := by
    rw [hv]
    exact div_mul_cancel₀ _ hN0.ne'
  obtain ⟨n', hn'⟩ : ∃ n', T * N = t + n' := Nat.exists_eq_add_of_le htT.le
  have hn1 : 0 < n' := by omega
  have hn0 : (0 : ℝ) < n' := Nat.cast_pos.2 hn1
  have hTN : ((T * N : ℕ) : ℝ) = t + n' := by rw [hn', Nat.cast_add]
  have hTN' : (T : ℝ) * N = t + n' := by rw [← hTN, Nat.cast_mul]
  rw [hTN] at hD hg
  rw [← hv] at hlo hhi hy
  have hD' : D ≤ κ * n' := by linarith
  have hκ : 0 ≤ κ := by
    by_contra h
    have h1 := mul_neg_of_neg_of_pos (not_le.1 h) hn0
    linarith [abs_nonneg ((y : ℝ) - v * t)]
  have hNY : typical a b N Y = w * N := by
    refine hw N Y hN ?_ ?_
    · rw [← hvN]
      exact mul_le_mul_of_nonneg_right (by linarith) hN0.le
    · rw [← hvN]
      exact mul_le_mul_of_nonneg_right (by linarith) hN0.le
  have h1 := typical_le_line ha hb hN hNY t y
  rw [← hv] at h1
  have h2 := mul_le_mul_of_nonneg_left hy (add_nonneg ha hb)
  -- the further way
  have h3 : typical a b n' (T * Y - y) = w * n' := by
    obtain ⟨h4, h4'⟩ := abs_le.1 hy
    have h5 : ((T * Y - y : ℤ) : ℝ) = v * n' - (y - v * t) := by
      push_cast
      rw [← hvN]
      linear_combination v * hTN'
    refine hw n' _ hn1 ?_ ?_
    · rw [h5]
      linarith [mul_le_mul_of_nonneg_right hlo hn0.le]
    · rw [h5]
      linarith [mul_le_mul_of_nonneg_right hhi hn0.le]
  have h4 : (T : ℝ) * ((w - u) * N) = w * (t + n') - (t + n') * u := by
    linear_combination (w - u) * hTN'
  have h5 : typical a b n' (T * Y - y) < T * ((w - u) * N) - (typical a b t y - g) := by
    rw [h3, h4]
    linarith
  have h6 := rate_add_le ha hb t n' hs ((toll_le_typical ha hb n' _).trans_lt h5)
  rw [rate_eq_zero ha hb n' h5, add_zero, add_sub_cancel, add_sub_cancel, ← hn',
    rate_mul ha hb N hu hT] at h6
  exact h6

/-! ### Ways between two points of the tube -/

/-- **A way between two points of a tube that saves `g` is rare.** -/
theorem Level.low_le (ha : 0 ≤ a) (hb : 0 ≤ b) (hw : Level a b w lo hi) (hN : 1 ≤ N)
    {κ θ x g u G : ℝ} (hlo : lo + κ ≤ Y / N) (hhi : Y / N + κ ≤ hi) (hθ : 0 < θ)
    (hθκ : 5000 * θ ≤ κ) (hθx : 5000 * ((a + b) * θ) ≤ x) {L : ℕ} {Y' : ℤ} (hL : 0 < L)
    (hdir : |(Y' : ℝ) / L - Y / N| ≤ θ) (hu0 : 0 ≤ u) (hu : toll a b 0 Y < (w - u) * N)
    (hg : (1001 / 1000 * L + N) * u + 1 / 1000 * (x * L) < g) {z : ℤ} {m : ℕ} {e e' : ℤ × ℕ}
    (he : e ∈ chordTube z m L Y' (2 * θ * L)) (he' : e' ∈ chordTube z m L Y' (2 * θ * L))
    (hee : e.2 ≤ e'.2) (hG : G ≤ L / N * rate a b N Y ((w - u) * N)) :
    blockLaw.real {ω | price a b Set.univ ω e.2 (e'.2 - e.2) e.1 e'.1 <
      typical a b (e'.2 - e.2) (e'.1 - e.1) - g} ≤ Real.exp (-G) := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 hL
  obtain ⟨he1, -, he3⟩ := he
  obtain ⟨-, he2', he3'⟩ := he'
  obtain ⟨v', hv'⟩ : ∃ v' : ℝ, v' = Y' / L := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = Y / N := ⟨_, rfl⟩
  rw [← hv'] at he3 he3' hdir
  rw [← hv] at hdir
  obtain ⟨t, ht⟩ : ∃ t, t = e'.2 - e.2 := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = e'.1 - e.1 := ⟨_, rfl⟩
  have ht1 : (t : ℝ) = (e'.2 : ℝ) - e.2 := by rw [ht, Nat.cast_sub hee]
  have hy1 : (y : ℝ) = (e'.1 : ℝ) - e.1 := by rw [hy, Int.cast_sub]
  have htL : t ≤ L := by omega
  have htL' : (t : ℝ) ≤ L := Nat.cast_le.2 htL
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  rw [← ht, ← hy]
  by_cases hs : toll a b 0 y < typical a b t y - g
  · -- the whole way in the direction `Y / N`
    obtain ⟨T, hT⟩ : ∃ T, T = ⌈1001 / 1000 * (L : ℝ) / N⌉₊ := ⟨_, rfl⟩
    have hT1 : 1001 / 1000 * (L : ℝ) ≤ T * N := by
      rw [hT]
      exact (div_le_iff₀ hN0).1 (Nat.le_ceil _)
    have hT2 : (T : ℝ) * N ≤ 1001 / 1000 * L + N := by
      have h1 : (T : ℝ) < 1001 / 1000 * (L : ℝ) / N + 1 := by
        rw [hT]
        exact Nat.ceil_lt_add_one (by positivity)
      have h2 := mul_le_mul_of_nonneg_right h1.le hN0.le
      rwa [add_mul, one_mul, div_mul_cancel₀ _ hN0.ne'] at h2
    have hT0 : 1 ≤ T := by
      rcases Nat.eq_zero_or_pos T with h | h
      · rw [h, Nat.cast_zero, zero_mul] at hT1
        linarith
      · exact h
    have hTN : ((T * N : ℕ) : ℝ) = T * N := Nat.cast_mul T N
    have h1 : |(y : ℝ) - Y / N * t| ≤ 5 * θ * L := by
      have h2 : |(v' - v) * t| ≤ θ * L := by
        rw [abs_mul, abs_of_nonneg ht0]
        exact mul_le_mul hdir htL' ht0 hθ.le
      obtain ⟨h3, h3'⟩ := abs_le.1 h2
      obtain ⟨h4, h4'⟩ := abs_le.1 he3
      obtain ⟨h5, h5'⟩ := abs_le.1 he3'
      rw [← hv, hy1]
      rw [ht1] at h3 h3' ⊢
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have h2 : t < T * N := by
      have h3 : (t : ℝ) < ((T * N : ℕ) : ℝ) := by
        rw [hTN]
        linarith
      exact Nat.cast_lt.1 h3
    have h3 : 5 * θ * L ≤ κ * (((T * N : ℕ) : ℝ) - t) := by
      have h4 : 1 / 1000 * (L : ℝ) ≤ ((T * N : ℕ) : ℝ) - t := by
        rw [hTN]
        linarith
      have h5 := mul_le_mul hθκ h4 (by positivity) (by linarith)
      linarith
    have h4 : ((T * N : ℕ) : ℝ) * u < g - (a + b) * (5 * θ * L) := by
      have h5 := mul_le_mul_of_nonneg_right hT2 hu0
      have h6 := mul_le_mul_of_nonneg_right hθx hL0.le
      rw [hTN]
      linarith
    have h5 := rate_ge_of_fill ha hb hw hN hlo hhi hT0 h1 h2 h3 hs hu h4
    have h6 : (L : ℝ) / N ≤ T := (div_le_iff₀ hN0).2 (by linarith)
    have h7 := mul_le_mul_of_nonneg_right h6 (rate_nonneg a b N Y ((w - u) * N))
    have h8 := blockLaw_price_lt_le a b e.2 t e.1 e'.1 (typical a b t y - g)
    rw [← hy] at h8
    exact h8.trans (Real.exp_le_exp.2 (neg_le_neg (hG.trans (h7.trans h5))))
  · -- the steps alone are too dear
    have h1 : {ω | price a b Set.univ ω e.2 t e.1 e'.1 < typical a b t y - g} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun ω hω ↦ hs ?_
      have h2 : price a b Set.univ ω e.2 t e.1 e'.1 < typical a b t y - g := hω
      have h3 := toll_le_price ha hb (fun _ ↦ ⟨0, Set.mem_univ _⟩) ω e.2 t e.1 e'.1
      have h4 := toll_add a b 0 y e.1
      rw [zero_add, hy, sub_add_cancel, ← hy] at h4
      rw [← h4]
      exact h3.trans_lt h2
    rw [h1, measureReal_empty]
    exact (Real.exp_pos _).le

/-! ### A cheap way from end to end -/

/-- Finitely many positive numbers have a positive lower bound. -/
theorem exists_pos_le {g : ℕ → ℝ} (hg : ∀ r, 0 < g r) (n : ℕ) : ∃ c, 0 < c ∧ ∀ r < n, c ≤ g r := by
  induction n with
  | zero => exact ⟨1, one_pos, fun r hr ↦ absurd hr (Nat.not_lt_zero r)⟩
  | succ n ih =>
    obtain ⟨c, hc, h⟩ := ih
    refine ⟨min c (g n), lt_min hc (hg n), fun r hr ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hr with h1 | rfl
    · exact (min_le_left _ _).trans (h r h1)
    · exact min_le_right _ _

/-- A chain of ways with the step `v * n` stays near a chord with nearly this direction. -/
theorem mem_along {z : ℤ} {m L n i : ℕ} {Y' : ℤ} {v ρ θ R c : ℝ} (hL : 0 < L)
    (hdir : |(Y' : ℝ) / L - v| ≤ ρ) (hρ : 4 * ρ ≤ θ) (hi : i * n ≤ L)
    (hR : R + (|v| + θ) * n ≤ θ / 2 * L) (hc : c = z + v * (i * n)) {j : ℤ} {t : ℕ}
    (h1 : m + i * n ≤ t) (h2 : t < m + i * n + n) (h3 : |(j : ℝ) - c| ≤ R) :
    (j, t) ∈ along z m L Y' (θ * L) := by
  intro _ _
  change |(j : ℝ) - z - Y' / L * ((t : ℝ) - m)| ≤ θ * L
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 hL
  have hρ0 : 0 ≤ ρ := (abs_nonneg _).trans hdir
  obtain ⟨v', hv'⟩ : ∃ v' : ℝ, v' = Y' / L := ⟨_, rfl⟩
  rw [← hv'] at hdir ⊢
  obtain ⟨τ, rfl⟩ := Nat.exists_eq_add_of_le h1
  have hτ : (τ : ℝ) ≤ n := Nat.cast_le.2 (by omega)
  have hτ0 : (0 : ℝ) ≤ τ := Nat.cast_nonneg τ
  have hi' : (i : ℝ) * n ≤ L := by
    rw [← Nat.cast_mul]
    exact Nat.cast_le.2 hi
  have hi0 : (0 : ℝ) ≤ i * n := mul_nonneg (Nat.cast_nonneg i) (Nat.cast_nonneg n)
  have h4 : |(v' - v) * (i * n)| ≤ ρ * L := by
    rw [abs_mul, abs_of_nonneg hi0]
    exact mul_le_mul hdir hi' hi0 hρ0
  have h5 : |v' * τ| ≤ (|v| + θ) * n := by
    rw [abs_mul, abs_of_nonneg hτ0]
    have h6 : |v'| ≤ |v| + θ := by
      have h7 := abs_sub_abs_le_abs_sub v' v
      linarith
    exact mul_le_mul h6 hτ hτ0 ((abs_nonneg v').trans h6)
  have h6 : (j : ℝ) - z - v' * (((m + i * n + τ : ℕ) : ℝ) - m) =
      ((j : ℝ) - c) - (v' - v) * (i * n) - v' * τ := by
    rw [hc]
    push_cast
    ring
  rw [h6]
  have h7 := mul_le_mul_of_nonneg_right hρ hL0.le
  obtain ⟨h8, h8'⟩ := abs_le.1 h3
  obtain ⟨h9, h9'⟩ := abs_le.1 h4
  obtain ⟨h10, h10'⟩ := abs_le.1 h5
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **A cheap way in the tube, from end to end.** -/
theorem Level.exists_one (ha : 0 < a) (hb : 0 < b) (hw : Level a b w lo hi) (hN : 1 ≤ N)
    (hlo : lo < Y / N) (hhi : Y / N < hi) {M x f β θ : ℝ} (hM : 0 < M) (hx : 0 < x) (hf : 0 < f)
    (hθ : 0 < θ) (hroom : toll a b 0 Y < (w - 2 * x) * N)
    (hf1 : rate a b N Y ((w - x) * N) = f) (hf2 : rate a b N Y ((w - 2 * x) * N) ≤ 5 * f)
    (hβ : β = M * f / (x * N)) :
    ∃ ρ h₁ : ℝ, 0 < ρ ∧ 0 < h₁ ∧ ∀ h, h₁ ≤ h → ∀ (L : ℕ) (Y' : ℤ), L = ⌈M * h / x⌉₊ →
      |(Y' : ℝ) / L - Y / N| ≤ ρ → ∀ (z : ℤ) (m : ℕ), Real.exp (-(21 / 20 * (β * h))) ≤
        blockLaw.real {ω | price a b (along z m L Y' (θ * L)) ω m L z (z + Y') <
          typical a b L Y' - M * h} := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hab : 0 < a + b := add_pos ha hb
  have hmin : 0 < min a b := lt_min ha hb
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = Y / N := ⟨_, rfl⟩
  have hvN : v * N = Y := by
    rw [hv]
    exact div_mul_cancel₀ _ hN0.ne'
  rw [← hv] at hlo hhi ⊢
  have hβ0 : 0 < β := by
    rw [hβ]
    positivity
  -- a slightly larger saving has nearly the same rate
  obtain ⟨s, hs⟩ : ∃ s, s = (w - 201 / 200 * x) * N := ⟨_, rfl⟩
  have hxN : 0 < x * N := mul_pos hx hN0
  have hs1 : toll a b 0 Y < (w - x) * N := by linarith
  have hs2 : toll a b 0 Y < s := by
    rw [hs]
    linarith
  have hw0 : 0 ≤ w - 201 / 200 * x := by
    by_contra h
    have h1 := mul_neg_of_neg_of_pos (not_le.1 h) hN0
    rw [← hs] at h1
    linarith [toll_nonneg ha.le hb.le 0 Y]
  have h1 : rate a b N Y s < 103 / 100 * f := by
    have h2 := rate_mix (n := N) (k := 199) (k' := 1) (s'' := s) ha.le hb.le (by norm_num) le_rfl
      hs1 hroom (by
        rw [hs]
        push_cast
        ring)
    rw [hf1] at h2
    push_cast at h2
    linarith
  obtain ⟨k, hk1, hk⟩ := (((tendsto_rate ha.le hb.le N hs2).eventually_lt_const h1).and
    (eventually_ge_atTop 1)).exists
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 hk
  obtain ⟨n, hn⟩ : ∃ n, n = k * N := ⟨_, rfl⟩
  have hn1 : 0 < n := by
    rw [hn]
    exact Nat.mul_pos hk hN
  have hn' : (n : ℝ) = k * N := by rw [hn, Nat.cast_mul]
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn1
  obtain ⟨P, hP⟩ : ∃ P, P = lowProb a b n (k * Y) (k * s) := ⟨_, rfl⟩
  have hP0 : 0 < P := by
    rw [hP]
    exact lowProb_pos ha.le hb.le n (toll_mul_lt hk hs2)
  have hP1 : -Real.log P ≤ 103 / 100 * f * k := by
    have h2 := ((div_lt_iff₀ hk0).1 hk1).le
    unfold rarity at h2
    rwa [← hn, ← hP] at h2
  -- the rest
  obtain ⟨c, hc, hc'⟩ := exists_pos_le (g := fun r ↦ lowProb a b r 0 1)
    (fun r ↦ lowProb_pos ha.le hb.le r ((toll_self a b 0).trans_lt one_pos)) n
  obtain ⟨R, hR⟩ : ∃ R : ℕ, k * s ≤ min a b * R := by
    obtain ⟨R, hR⟩ := exists_nat_ge (k * s / min a b)
    refine ⟨R, ?_⟩
    rw [mul_comm (min a b)]
    exact (div_le_iff₀ hmin).1 hR
  obtain ⟨R', hR'⟩ : ∃ R' : ℕ, 1 ≤ min a b * R' := by
    obtain ⟨R', hR'⟩ := exists_nat_ge (1 / min a b)
    refine ⟨R', ?_⟩
    rw [mul_comm (min a b)]
    exact (div_le_iff₀ hmin).1 hR'
  -- the constants
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = min (v - lo) (hi - v) := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by
    rw [hκ]
    exact lt_min (sub_pos.2 hlo) (sub_pos.2 hhi)
  have hκ1 : κ ≤ v - lo := hκ.le.trans (min_le_left _ _)
  have hκ2 : κ ≤ hi - v := hκ.le.trans (min_le_right _ _)
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = min κ (min (θ / 4) (x / (800 * (a + b)))) := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by
    rw [hρ]
    exact lt_min hκ0 (lt_min (by linarith) (by positivity))
  have hρ1 : ρ ≤ κ := hρ.le.trans (min_le_left _ _)
  have hρ2 : 4 * ρ ≤ θ := by
    have h2 := hρ.le.trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have hρ3 : (a + b) * ρ ≤ x / 800 := by
    have h2 := hρ.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    have h3 := (le_div_iff₀ (by positivity)).1 h2
    linarith
  obtain ⟨V, hV⟩ : ∃ V, V = R + R' + 1 + (|v| + θ) * n := ⟨_, rfl⟩
  have hV0 : 0 < V := by
    rw [hV]
    positivity
  obtain ⟨U, hU⟩ : ∃ U, U = (a + b) * |v| * n + 1 := ⟨_, rfl⟩
  have hU0 : 0 < U := by
    rw [hU]
    positivity
  obtain ⟨C, hC⟩ : ∃ C, C = f / N + |Real.log c| := ⟨_, rfl⟩
  have hC0 : 0 < C := by
    rw [hC]
    positivity
  refine ⟨ρ, x / M * (V * (2 / θ) + U * (800 / x)) + 60 * C / β, hρ0, by positivity,
    fun h hh L Y' hL hdir z m ↦ ?_⟩
  have hh1 : x / M * (V * (2 / θ) + U * (800 / x)) ≤ h :=
    (le_add_of_nonneg_right (by positivity)).trans hh
  have hh2 : 60 * C ≤ β * h := by
    have h2 : 60 * C / β ≤ h := (le_add_of_nonneg_left (by positivity)).trans hh
    rw [mul_comm β]
    exact (div_le_iff₀ hβ0).1 h2
  have hh0 : 0 < h := (by positivity : 0 < x / M * (V * (2 / θ) + U * (800 / x))).trans_le hh1
  -- the length
  have hL1 : M * h ≤ x * L := by
    have h2 : M * h / x ≤ L := by
      rw [hL]
      exact Nat.le_ceil _
    rw [mul_comm x]
    exact (div_le_iff₀ hx).1 h2
  have hL2 : (L : ℝ) ≤ M * h / x + 1 := by
    rw [hL]
    exact (Nat.ceil_lt_add_one (by positivity)).le
  have hL3 : V * (2 / θ) + U * (800 / x) ≤ L := by
    have h2 := mul_le_mul_of_nonneg_left hh1 (div_pos hM hx).le
    have e : M / x * (x / M * (V * (2 / θ) + U * (800 / x))) =
        V * (2 / θ) + U * (800 / x) := by
      rw [← mul_assoc, div_mul_div_cancel₀ hx.ne', div_self hM.ne', one_mul]
    rw [e] at h2
    refine h2.trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ hx, mul_comm (L : ℝ)]
    exact hL1
  have hL4 : V ≤ θ / 2 * L := by
    have h2 : V * (2 / θ) ≤ L := (le_add_of_nonneg_right (by positivity)).trans hL3
    have h3 := mul_le_mul_of_nonneg_left h2 (half_pos hθ).le
    have e : θ / 2 * (V * (2 / θ)) = V := by
      field_simp
    rwa [e] at h3
  have hL5 : U ≤ x / 800 * L := by
    have h2 : U * (800 / x) ≤ L := (le_add_of_nonneg_left (by positivity)).trans hL3
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ x / 800)
    have e : x / 800 * (U * (800 / x)) = U := by
      field_simp
    rwa [e] at h3
  have hL6 : (0 : ℝ) < L := by
    by_contra h2
    have h3 := mul_nonpos_of_nonneg_of_nonpos (half_pos hθ).le (not_lt.1 h2)
    linarith
  have hL7 : 0 < L := Nat.cast_pos.1 hL6
  obtain ⟨q, r, hqr, hr⟩ : ∃ q r, q * n + r = L ∧ r < n :=
    ⟨L / n, L % n, Nat.div_add_mod' L n, Nat.mod_lt L hn1⟩
  have hq : q * n ≤ L := by omega
  have hqr' : (q : ℝ) * n + r = L := by
    rw [← hqr, Nat.cast_add, Nat.cast_mul]
  have hq' : (q : ℝ) * n ≤ L := by
    rw [← Nat.cast_mul]
    exact Nat.cast_le.2 hq
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hr' : (r : ℝ) ≤ n := Nat.cast_le.2 hr.le
  have hvn : 0 ≤ (|v| + θ) * n := by positivity
  have hstep : ∀ i : ℕ, ((z + i * (k * Y) : ℤ) : ℝ) = z + v * (i * n) := by
    intro i
    push_cast
    rw [hn', ← hvN]
    ring
  -- the region
  obtain ⟨A, hA⟩ : ∃ A, A = along z m L Y' (θ * L) := ⟨_, rfl⟩
  have hA0 : ∀ t, ∃ i, (i, t) ∈ A := by
    intro t
    refine ⟨⌊(z : ℝ) + Y' / L * ((t : ℝ) - m)⌋, ?_⟩
    rw [hA]
    intro _ _
    have h2 := abs_floor_sub_le ((z : ℝ) + Y' / L * ((t : ℝ) - m))
    rw [← sub_sub] at h2
    refine h2.trans ?_
    have h3 := Nat.cast_nonneg (α := ℝ) R
    have h4 := Nat.cast_nonneg (α := ℝ) R'
    linarith [mul_pos hθ hL6]
  have hA1 : ∀ i < q, ∀ (j : ℤ) (t : ℕ), m + i * n ≤ t → t < m + i * n + n →
      |(j : ℝ) - (z + i * (k * Y) : ℤ)| ≤ R → (j, t) ∈ A := by
    intro i hi j t h2 h3 h4
    rw [hA]
    refine mem_along hL7 hdir hρ2 ((Nat.mul_le_mul_right n hi.le).trans hq) ?_ (hstep i) h2 h3 h4
    linarith [Nat.cast_nonneg (α := ℝ) R']
  have hA2 : ∀ (j : ℤ) (t : ℕ), m + q * n ≤ t → t < m + q * n + r →
      |(j : ℝ) - (z + q * (k * Y) : ℤ)| ≤ R' → (j, t) ∈ A := by
    intro j t h2 h3 h4
    rw [hA]
    refine mem_along hL7 hdir hρ2 hq ?_ (hstep q) h2 (h3.trans (Nat.add_lt_add_left hr _)) h4
    linarith [Nat.cast_nonneg (α := ℝ) R]
  -- the price
  obtain ⟨v', hv'⟩ : ∃ v' : ℝ, v' = Y' / L := ⟨_, rfl⟩
  have hvL : v' * L = Y' := by
    rw [hv']
    exact div_mul_cancel₀ _ hL6.ne'
  rw [← hv'] at hdir
  obtain ⟨hd, hd'⟩ := abs_le.1 hdir
  have hτ : typical a b L Y' = w * L := by
    refine hw L Y' hL7 ?_ ?_
    · rw [← hvL]
      exact mul_le_mul_of_nonneg_right (by linarith) hL6.le
    · rw [← hvL]
      exact mul_le_mul_of_nonneg_right (by linarith) hL6.le
  have hprice : q * (k * s) + 1 + toll a b (z + q * (k * Y)) (z + Y') ≤
      typical a b L Y' - M * h := by
    have h2 := toll_le_mul_abs ha.le hb.le (z + q * (k * Y)) (z + Y')
    have h3 : |((z + Y' : ℤ) : ℝ) - ((z + q * (k * Y) : ℤ) : ℝ)| ≤ ρ * L + |v| * n := by
      have e : ((z + Y' : ℤ) : ℝ) - ((z + q * (k * Y) : ℤ) : ℝ) = (v' - v) * L + v * r := by
        rw [hstep q, Int.cast_add, ← hvL, ← hqr']
        ring
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_pos hL6]
        exact mul_le_mul_of_nonneg_right hdir hL6.le
      · rw [abs_mul, abs_of_nonneg hr0]
        exact mul_le_mul_of_nonneg_left hr' (abs_nonneg v)
    have h4 : max a b ≤ a + b := max_le (by linarith) (by linarith)
    have h5 := mul_le_mul h4 h3 (abs_nonneg _) hab.le
    have h6 : (q : ℝ) * (k * s) = (w - 201 / 200 * x) * (q * n) := by
      rw [hs, hn']
      ring
    have h7 := mul_le_mul_of_nonneg_left hq' hw0
    have h8 := mul_le_mul_of_nonneg_right hρ3 hL6.le
    have h9 : 0 < x * L := mul_pos hx hL6
    rw [hτ, h6]
    rw [hU] at hL5
    linarith
  have hlow := le_chain_rest (r := r) (y := z + Y') ha.le hb.le hA0 hR hR' q hA1 hA2 hprice
  rw [hqr, ← hP] at hlow
  rw [← hA]
  refine le_trans ?_ hlow
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hc' r hr) (pow_nonneg hP0.le q))
  -- the probability
  have e : P ^ q * c = Real.exp (q * Real.log P + Real.log c) := by
    rw [Real.exp_add, Real.exp_log hc, ← Real.log_pow, Real.exp_log (pow_pos hP0 q)]
  rw [e]
  refine Real.exp_le_exp.2 ?_
  have h2 := mul_le_mul_of_nonneg_left hP1 (Nat.cast_nonneg (α := ℝ) q)
  have h3 : (q : ℝ) * (103 / 100 * f * k) ≤ 103 / 100 * (β * h + f / N) := by
    have h4 : (q : ℝ) * (103 / 100 * f * k) = 103 / 100 * (f / N) * (q * n) := by
      rw [hn']
      field_simp
    have h5 : β * h + f / N = f / N * (M * h / x + 1) := by
      rw [hβ]
      field_simp
    have h6 : 103 / 100 * (f / N * (M * h / x + 1)) = 103 / 100 * (f / N) * (M * h / x + 1) := by
      ring
    rw [h4, h5, h6]
    exact mul_le_mul_of_nonneg_left (hq'.trans hL2) (by positivity)
  have h4 := neg_abs_le (Real.log c)
  have h5 : 0 < f / N := div_pos hf hN0
  have h6 := abs_nonneg (Real.log c)
  rw [hC] at hh2
  linarith

/-! ### All three together -/

/-- **One cheap way against two**, for directions near a direction inside the cone, if a saving `x`
is given for which the rate of `2 * x` is at most five times the rate of `x`. -/
theorem Level.exists_serves (ha : 0 < a) (hb : 0 < b) (hw : Level a b w lo hi) (hN : 1 ≤ N)
    (hlo : lo < Y / N) (hhi : Y / N < hi) {M x f β : ℝ} (hM : 400 ≤ M) (hx : 0 < x) (hf : 0 < f)
    (hroom : toll a b 0 Y < (w - 3 * x) * N) (hf1 : rate a b N Y ((w - x) * N) = f)
    (hf2 : rate a b N Y ((w - 2 * x) * N) ≤ 5 * f) (hβ : β = M * f / (x * N)) :
    ∃ ρ θ h₁ : ℝ, 0 < ρ ∧ 0 < θ ∧ 0 < h₁ ∧ Serves a b M x β θ h₁ {v | |v - Y / N| ≤ ρ} := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hab : 0 < a + b := add_pos ha hb
  have hM0 : 0 < M := by linarith
  have hxN : 0 < x * N := mul_pos hx hN0
  have hr1 : toll a b 0 Y < (w - x) * N := by linarith
  have hr2 : toll a b 0 Y < (w - 2 * x) * N := by linarith
  -- the constants
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = min (Y / N - lo) (hi - Y / N) := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by
    rw [hκ]
    exact lt_min (sub_pos.2 hlo) (sub_pos.2 hhi)
  have hκ1 : lo + κ ≤ Y / N := by linarith [hκ.le.trans (min_le_left _ _)]
  have hκ2 : Y / N + κ ≤ hi := by linarith [hκ.le.trans (min_le_right _ _)]
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = min (κ / 5000) (x / (5000 * (a + b))) := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by
    rw [hθ]
    exact lt_min (by positivity) (by positivity)
  have hθ1 : 5000 * θ ≤ κ := by linarith [hθ.le.trans (min_le_left _ _)]
  have hθ2 : 5000 * ((a + b) * θ) ≤ x := by
    have h1 := (le_div_iff₀ (by positivity)).1 (hθ.le.trans (min_le_right _ _))
    linarith
  obtain ⟨ρ₀, h₀, hρ₀, hh₀, hone⟩ :=
    hw.exists_one ha hb hN hlo hhi hM0 hx hf hθ0 hr2 hf1 hf2 hβ
  -- the rates of two other savings
  have hu1 : 15 / 16 * f ≤ rate a b N Y ((w - 63 / 64 * x) * N) := by
    have h1 := rate_mix (n := N) (k := 64) (k' := 1) (s'' := (w - x) * N) ha.le hb.le
      (by norm_num) le_rfl (by linarith : toll a b 0 Y < (w - 63 / 64 * x) * N) hr2 (by
        push_cast
        ring)
    rw [hf1] at h1
    push_cast at h1
    linarith
  have hu2 : 2 * f ≤ rate a b N Y ((w - 21 / 10 * x) * N) := by
    have h1 := rate_mix (n := N) (k := 1) (k' := 1) (s'' := (w - x) * N) ha.le hb.le le_rfl le_rfl
      (by linarith : toll a b 0 Y < (w + 1 / 10 * x) * N)
      (by linarith : toll a b 0 Y < (w - 21 / 10 * x) * N) (by
        push_cast
        ring)
    have h2 : typical a b N Y < (w + 1 / 10 * x) * N := by
      rw [hw N Y hN ((le_div_iff₀ hN0).1 hlo.le) ((div_le_iff₀ hN0).1 hhi.le)]
      linarith
    rw [hf1, rate_eq_zero ha.le hb.le N h2] at h1
    push_cast at h1
    linarith
  refine ⟨min ρ₀ θ, θ, h₀ + (3000 * (N + 1) * x + x / θ), lt_min hρ₀ hθ0, hθ0, by positivity, ?_⟩
  -- the length
  have hlen : ∀ h, h₀ + (3000 * (N + 1) * x + x / θ) ≤ h → ∀ L : ℕ, L = ⌈M * h / x⌉₊ →
      0 < h ∧ M * h ≤ x * L ∧ x * L ≤ M * h + x ∧ 3000 * ((N : ℝ) + 1) ≤ L ∧ 1 ≤ θ * L := by
    intro h hh L hL
    have hq : 0 < 3000 * ((N : ℝ) + 1) * x := by positivity
    have hq' : 0 < x / θ := div_pos hx hθ0
    have hh0 : 0 < h := by linarith
    have h1 : M * h / x ≤ L := by
      rw [hL]
      exact Nat.le_ceil _
    have h2 : (L : ℝ) ≤ M * h / x + 1 := by
      rw [hL]
      exact (Nat.ceil_lt_add_one (by positivity)).le
    have h3 : M * h ≤ x * L := by
      rw [mul_comm x]
      exact (div_le_iff₀ hx).1 h1
    have h4 : x * L ≤ M * h + x := by
      have h5 := mul_le_mul_of_nonneg_left h2 hx.le
      rwa [mul_add, mul_div_cancel₀ _ hx.ne', mul_one] at h5
    have h5 : h ≤ M * h := le_mul_of_one_le_left hh0.le (by linarith)
    refine ⟨hh0, h3, h4, le_of_mul_le_mul_left (by linarith) hx, ?_⟩
    have h6 : x / θ ≤ x * L := by linarith
    have h7 := (div_le_iff₀ hθ0).1 h6
    exact le_of_mul_le_mul_left (by linarith : x * 1 ≤ x * (θ * L)) hx
  have hrate : ∀ h (L : ℕ), M * h ≤ x * L → β * h ≤ L / N * f := by
    intro h L h1
    have h2 : β * h = M * h / x * (f / N) := by
      rw [hβ]
      field_simp
    have h3 : (L : ℝ) / N * f = L * (f / N) := by ring
    rw [h2, h3]
    refine mul_le_mul_of_nonneg_right ((div_le_iff₀ hx).2 ?_) (by positivity)
    linarith
  refine ⟨fun h hh L hL ↦ (hlen h hh L hL).2.2.2.2, fun h hh L Y' hL hdir z m ↦ ?_,
    fun h hh L Y' hL hdir z m e he e' he' hee ↦ ?_,
    fun h hh L Y' hL hdir z m e he e' he' hee ↦ ?_⟩
  · have h1 : |(Y' : ℝ) / L - Y / N| ≤ min ρ₀ θ := hdir
    exact hone h ((le_add_of_nonneg_right (by positivity)).trans hh) L Y' hL
      (h1.trans (min_le_left _ _)) z m
  · have h1 : |(Y' : ℝ) / L - Y / N| ≤ min ρ₀ θ := hdir
    obtain ⟨hh0, h2, h3, h4, -⟩ := hlen h hh L hL
    have hL0 : (0 : ℝ) < L := lt_of_lt_of_le (by positivity) h4
    have h5 := mul_le_mul_of_nonneg_left h4 hx.le
    have h6 := mul_le_mul_of_nonneg_right hM hh0.le
    refine hw.low_le (u := 63 / 64 * x) ha.le hb.le hN hκ1 hκ2 hθ0 hθ1 hθ2 (Nat.cast_pos.1 hL0)
      (h1.trans (min_le_right _ _)) (by positivity) (by linarith) ?_ he he' hee ?_
    · linarith
    · have h7 := mul_le_mul_of_nonneg_left hu1 (div_nonneg hL0.le hN0.le)
      have h8 := hrate h L h2
      have h9 : 0 ≤ (L : ℝ) / N * f := by positivity
      linarith
  · have h1 : |(Y' : ℝ) / L - Y / N| ≤ min ρ₀ θ := hdir
    obtain ⟨hh0, h2, h3, h4, -⟩ := hlen h hh L hL
    have hL0 : (0 : ℝ) < L := lt_of_lt_of_le (by positivity) h4
    have h5 := mul_le_mul_of_nonneg_left h4 hx.le
    refine hw.low_le (u := 21 / 10 * x) ha.le hb.le hN hκ1 hκ2 hθ0 hθ1 hθ2 (Nat.cast_pos.1 hL0)
      (h1.trans (min_le_right _ _)) (by positivity) (by linarith) ?_ he he' hee ?_
    · linarith
    · have h7 := mul_le_mul_of_nonneg_left hu2 (div_nonneg hL0.le hN0.le)
      have h8 := hrate h L h2
      have h9 : 0 ≤ (L : ℝ) / N * f := by positivity
      linarith

/-! ### K-exclusion at a corner of the flux -/

variable {K : ℕ} {p : ℝ}

/-- **One cheap way against two**, for every rational direction inside the cone. -/
theorem HeightsArePrices.exists_serves (H : HeightsArePrices K p) (hp : p ∈ Ioo 0 (K : ℝ))
    (hN : 1 ≤ N) (hlo : coneLo (speed K) p < Y / N) (hhi : Y / N < coneHi (speed K) K p)
    {M b₀ : ℝ} (hM : 400 ≤ M) (hb₀ : 0 < b₀) :
    ∃ x β ρ θ h₁ : ℝ, 0 < x ∧ 0 < β ∧ β ≤ b₀ ∧ 0 < ρ ∧ 0 < θ ∧ 0 < h₁ ∧
      Serves (K - p) p M x β θ h₁ {v | |v - Y / N| ≤ ρ} := by
  have ha : 0 < K - p := sub_pos.2 hp.2
  have hb : 0 < p := hp.1
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hM0 : 0 < M := by linarith
  have hf := shape_speed K
  have hw := H.level hp
  have hlo1 := neg_one_lt_coneLo hf hp
  have hhi1 := coneHi_lt_one hf hp
  obtain ⟨w, hw'⟩ : ∃ w, w = speed K p := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = min (Y / N - coneLo (speed K) p) (coneHi (speed K) K p - Y / N) / 2 :=
    ⟨_, rfl⟩
  have hδ0 : 0 < δ := by
    rw [hδ]
    exact half_pos (lt_min (sub_pos.2 hlo) (sub_pos.2 hhi))
  have hδ1 : coneLo (speed K) p + δ + δ ≤ Y / N := by
    linarith [min_le_left (Y / N - coneLo (speed K) p) (coneHi (speed K) K p - Y / N)]
  have hδ2 : Y / N ≤ coneHi (speed K) K p - δ - δ := by
    linarith [min_le_right (Y / N - coneLo (speed K) p) (coneHi (speed K) K p - Y / N)]
  obtain ⟨r, hr⟩ : ∃ r, r = min (K - p) p * δ := ⟨_, rfl⟩
  have hr0 : 0 < r := by
    rw [hr]
    exact mul_pos (lt_min ha hb) hδ0
  have hroom := H.roomy hp hδ0.le
  rw [← hr] at hroom
  have hsm : Smooth (K - p) p (coneLo (speed K) p + δ) (coneHi (speed K) K p - δ) := by
    refine Level.smooth (w := speed K p) fun n y hn h1 h2 ↦ hw n y hn ?_ ?_
    · linarith [mul_pos hδ0 (Nat.cast_pos.2 hn : (0 : ℝ) < n)]
    · linarith [mul_pos hδ0 (Nat.cast_pos.2 hn : (0 : ℝ) < n)]
  obtain ⟨x₀, hx₀, hsave⟩ := rate_saving_le ha hb (by linarith) (by linarith) hδ0 hr0 hroom hsm
    (div_pos hb₀ hM0)
  rw [← hw'] at hw
  have hY1 : (coneLo (speed K) p + δ + δ) * N ≤ Y := (le_div_iff₀ hN0).1 hδ1
  have hY2 : (Y : ℝ) ≤ (coneHi (speed K) K p - δ - δ) * N := (div_le_iff₀ hN0).1 hδ2
  have hδN : 0 < δ * N := mul_pos hδ0 hN0
  have hNY : typical (K - p) p N Y = w * N := hw N Y hN (by linarith) (by linarith)
  have hsteps : toll (K - p) p 0 Y + r * N ≤ w * N := by
    rw [← hNY]
    exact hroom N Y (by linarith) (by linarith)
  -- the saving
  obtain ⟨x₁, hx₁⟩ : ∃ x₁, x₁ = min x₀ (min 1 (r / 4)) := ⟨_, rfl⟩
  have hx₁0 : 0 < x₁ := by
    rw [hx₁]
    exact lt_min hx₀ (lt_min one_pos (by linarith))
  have hx₁1 : x₁ ≤ x₀ := hx₁.le.trans (min_le_left _ _)
  have hx₁2 : x₁ ≤ 1 := hx₁.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hx₁3 : x₁ ≤ r / 4 := hx₁.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hprice : ∀ x, typical (K - p) p N Y - x * N = (w - x) * N := fun x ↦ by
    rw [hNY, sub_mul]
  have hsmall : ∀ x, x < r → toll (K - p) p 0 Y < (w - x) * N := by
    intro x hx
    linarith [mul_lt_mul_of_pos_right hx hN0]
  have hup : ∀ x, 0 < x → x ≤ x₁ →
      rate (K - p) p N Y ((w - x) * N) ≤ b₀ / M * N * x := by
    intro x hx hxx
    have h1 := hsave N Y x hN hY1 hY2 hx (hxx.trans hx₁1)
    rw [hprice] at h1
    linarith
  have hdown : ∀ x, 0 < x → x ≤ x₁ →
      1 / 4 * N * x ^ 2 ≤ rate (K - p) p N Y ((w - x) * N) := by
    intro x hx hxx
    have h1 := H.sq_le_rate hp hN Y hx.le (hxx.trans hx₁2) (by
      rw [hprice]
      exact hsmall x (by linarith))
    rw [hprice] at h1
    linarith
  obtain ⟨x, hx, hx2, h5⟩ := exists_saving (F := fun x ↦ rate (K - p) p N Y ((w - x) * N))
    (by positivity : (0 : ℝ) < 1 / 4 * N) hx₁0 (hup x₁ hx₁0 le_rfl) hdown
  have hxx : x ≤ x₁ := by linarith
  obtain ⟨f, hf'⟩ : ∃ f, f = rate (K - p) p N Y ((w - x) * N) := ⟨_, rfl⟩
  have h1 := hup x hx hxx
  have h2 := hdown x hx hxx
  rw [← hf'] at h1 h2
  have hf0 : 0 < f := lt_of_lt_of_le (by positivity) h2
  have h5' : rate (K - p) p N Y ((w - 2 * x) * N) ≤ 5 * f := by
    rw [hf']
    exact h5
  obtain ⟨ρ, θ, h₁, hρ, hθ, hh₁, hserves⟩ := hw.exists_serves ha hb hN hlo hhi hM hx hf0
    (hsmall (3 * x) (by linarith)) hf'.symm h5' (β := M * f / (x * N)) rfl
  refine ⟨x, M * f / (x * N), ρ, θ, h₁, hx, by positivity, ?_, hρ, hθ, hh₁, hserves⟩
  rw [div_le_iff₀ (mul_pos hx hN0)]
  have h3 := mul_le_mul_of_nonneg_left h1 hM0.le
  have h4 : M * (b₀ / M * N * x) = b₀ * (x * N) := by
    field_simp
  rwa [h4] at h3

/-- **One cheap way against two at a corner of the flux**, for some direction inside the cone. -/
theorem HeightsArePrices.exists_serves_of_corner (H : HeightsArePrices K p)
    (hp : p ∈ Ioo 0 (K : ℝ)) (hlt : coneLo (speed K) p < coneHi (speed K) K p) :
    ∃ v ∈ Ioo (coneLo (speed K) p) (coneHi (speed K) K p), ∀ M b₀ : ℝ, 400 ≤ M → 0 < b₀ →
      ∃ x β ρ θ h₁ : ℝ, 0 < x ∧ 0 < β ∧ β ≤ b₀ ∧ 0 < ρ ∧ 0 < θ ∧ 0 < h₁ ∧
        Serves (K - p) p M x β θ h₁ {v' | |v' - v| ≤ ρ} := by
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
  have hq : ((q.num : ℤ) : ℝ) / (q.den : ℕ) = q := (Rat.cast_def q).symm
  refine ⟨q, ⟨hq1, hq2⟩, fun M b₀ hM hb₀ ↦ ?_⟩
  rw [← hq] at hq1 hq2 ⊢
  exact H.exists_serves hp (Nat.pos_of_ne_zero q.den_nz) hq1 hq2 hM hb₀

end KExclusionFlux.KExclusion.Price
