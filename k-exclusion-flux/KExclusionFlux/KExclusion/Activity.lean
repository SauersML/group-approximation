/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Noise
public import KExclusionFlux.KExclusion.Rough

/-!
# Somewhere the heights keep rising

The start is the straight line of a slope `u` that is at least `d` away from `0` and from `K`.  If a
ring of the bond `i` raises the height at `i` by less than `d / 2`, then the place `i` is nearly
full or the place `i + 1` is nearly empty.  If this holds for all `2 * N` bonds of a window,
then one half of the window is nearly full or the other half is nearly empty (`far_of_no_rise`).  So
the difference of the heights over one of the two halves is far from `u * N`.

If the mean squares of the deviations of these two differences are at most `C * N`, then for large
`N` this is not the usual case.  So at every time there is a place in the window where the mean
raise in a unit of time is at least `d / (8 * N)` (`exists_meanRaise_ge`).  Here `N` depends on `K`
and `d` only (`exists_eventually_active`).
-/

@[expose] public section

set_option autoImplicit false

open Filter

namespace KExclusionFlux.KExclusion

open Growth Growth.Rings

variable {K u d : ℝ} {N : ℕ}

/-- A ring that raises its height by little: the place on the right is nearly empty, or the place on
the left is nearly full. -/
theorem empty_or_full {g : ℤ → ℝ} {i : ℤ} (hd : d ≤ 1) (h : raised K i g - g i < d / 2) :
    g (i + 1) - g i < d / 2 ∨ K - d / 2 < g i - g (i - 1) := by
  by_contra hc
  obtain ⟨h1, h2⟩ := not_or.1 hc
  have h3 := not_lt.1 h1
  have h4 := not_lt.1 h2
  have h5 : g i + d / 2 ≤ raised K i g :=
    le_raised (by linarith) (by linarith) (by linarith)
  linarith

/-- If no ring in the window raises its height by much, then one half of the window has far too many
or far too few particles. -/
theorem far_of_no_rise {g : ℤ → ℝ} (hd0 : 0 < d) (hd : d ≤ 1) (h1 : d ≤ u) (h2 : u ≤ K - d)
    (h : ∀ i : ℤ, 0 ≤ i → i < 2 * N → raised K i g - g i < d / 2) :
    N * (d / 2) ≤ |g (-1 + N) - g (-1) - u * N| ∨
      N * (d / 2) ≤ |g (N - 1 + N) - g (N - 1) - u * N| := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have e1 := mul_le_mul_of_nonneg_left h1 hN
  have e2 := mul_le_mul_of_nonneg_left h2 hN
  obtain ⟨b, hb⟩ : ∃ b : ℤ, b = N - 1 := ⟨_, rfl⟩
  rw [← hb]
  have hb' : -1 + (N : ℤ) = b := by omega
  rw [hb']
  rcases lt_or_ge (g (b + 1) - g b) (d / 2) with hp | hp
  · -- the right half is nearly empty
    right
    have h3 : ∀ n : ℕ, n ≤ N → g (b + n + 1) - g (b + n) < d / 2 ∧
        g (b + n) - g b ≤ n * (d / 2) := by
      intro n
      induction n with
      | zero =>
        intro _
        rw [Nat.cast_zero, add_zero, sub_self, Nat.cast_zero, zero_mul]
        exact ⟨hp, le_rfl⟩
      | succ n ih =>
        intro hn
        obtain ⟨i1, i2⟩ := ih (by omega)
        have e3 : b + ((n + 1 : ℕ) : ℤ) = b + n + 1 := by
          push_cast
          ring
        have e4 : ((n + 1 : ℕ) : ℝ) * (d / 2) = n * (d / 2) + d / 2 := by
          push_cast
          ring
        have e5 : b + (n : ℤ) + 1 - 1 = b + n := by ring
        rw [e3, e4]
        have h4 := empty_or_full hd (h (b + n + 1) (by omega) (by omega))
        rw [e5] at h4
        refine ⟨h4.resolve_right fun h5 ↦ ?_, by linarith⟩
        linarith
    have h4 := (h3 N le_rfl).2
    have h5 := neg_abs_le (g (b + N) - g b - u * N)
    linarith
  · -- the left half is nearly full
    left
    have h3 : ∀ n : ℕ, n ≤ N → d / 2 ≤ g (b - n + 1) - g (b - n) ∧
        n * (K - d / 2) ≤ g b - g (b - n) := by
      intro n
      induction n with
      | zero =>
        intro _
        rw [Nat.cast_zero, sub_zero, sub_self, Nat.cast_zero, zero_mul]
        exact ⟨hp, le_rfl⟩
      | succ n ih =>
        intro hn
        obtain ⟨i1, i2⟩ := ih (by omega)
        have e3 : b - ((n + 1 : ℕ) : ℤ) = b - n - 1 := by
          push_cast
          ring
        have e4 : ((n + 1 : ℕ) : ℝ) * (K - d / 2) = n * (K - d / 2) + (K - d / 2) := by
          push_cast
          ring
        have e5 : b - (n : ℤ) - 1 + 1 = b - n := by ring
        rw [e3, e4, e5]
        have h4 := (empty_or_full hd (h (b - n) (by omega) (by omega))).resolve_left
          (not_lt.2 i1)
        exact ⟨by linarith, by linarith⟩
    have h4 := (h3 N le_rfl).2
    have e6 : b - (N : ℤ) = -1 := by omega
    rw [e6] at h4
    have h5 := le_abs_self (g b - g (-1) - u * N)
    linarith

/-- **At the time `t` the height rises at some place of the window.** -/
theorem exists_meanRaise_ge {C t : ℝ} {s : Finset ℤ} (hN : 0 < N) (hd0 : 0 < d) (hd : d ≤ 1)
    (h1 : d ≤ u) (h2 : u ≤ K - d) (ht : 0 ≤ t) (hs : ∀ i : ℤ, 0 ≤ i → i < 2 * N → i ∈ s)
    (hm : ∀ z : ℤ, z = -1 ∨ z = N - 1 →
      (box K s).semi t (fun g ↦ |g (z + N) - g z - u * N| ^ 2) (line u) ≤ C * N)
    (hC : 16 * C ≤ d ^ 2 * N) :
    ∃ i : ℤ, (0 ≤ i ∧ i < 2 * N) ∧ d / (8 * N) ≤ meanRaise K s t i (line u) := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hu0 : 0 ≤ u := hd0.le.trans h1
  have huK : u ≤ K := by linarith
  have hK : 0 ≤ K := hu0.trans huK
  obtain ⟨W, hW⟩ : ∃ W : Finset ℤ, W = Finset.Ico 0 (2 * (N : ℤ)) := ⟨_, rfl⟩
  have hWm : ∀ i, i ∈ W ↔ 0 ≤ i ∧ i < 2 * (N : ℤ) := fun i ↦ by rw [hW, Finset.mem_Ico]
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = 2 / (d * N ^ 2) := ⟨_, rfl⟩
  have hκ0 : 0 ≤ κ := by
    rw [hκ]
    positivity
  have hκ1 : κ * (N * (d / 2)) ^ 2 = d / 2 := by
    rw [hκ, div_mul_eq_mul_div, div_eq_div_iff (by positivity) two_ne_zero]
    ring
  have hκ2 : κ * (C * N) ≤ d / 8 := by
    rw [hκ, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    have h3 := mul_le_mul_of_nonneg_right hC hN0.le
    have h4 : 2 * (C * (N : ℝ)) * 8 = 16 * C * N := by ring
    have h5 : d * (d * (N : ℝ) ^ 2) = d ^ 2 * N * N := by ring
    rw [h4, h5]
    exact h3
  -- the two deviations
  obtain ⟨D, hD⟩ : ∃ D : ℤ → (ℤ → ℝ) → ℝ, D = fun (z : ℤ) (g : ℤ → ℝ) ↦
      |g (z + N) - g z - u * N| ^ 2 := ⟨_, rfl⟩
  have hDt : ∀ z, (box K s).Tame (D z) := fun z ↦ by
    rw [hD]
    exact tame_abs_pow (tame_sub_const (tame_sub (tame_height K s (z + N)) (tame_height K s z)) _) 2
  -- one state
  have h3 : ∀ g, Admissible K g → d / 2 ≤
      ∑ i ∈ W, (box K s).gen (fun g ↦ g i) g + (κ * D (-1) g + κ * D (N - 1) g) := by
    intro g hg
    have h4 : ∀ i ∈ W, 0 ≤ (box K s).gen (fun g ↦ g i) g := fun i _ ↦ (hg.gen_height_mem s i).1
    have h5 : ∀ z, 0 ≤ κ * D z g := fun z ↦ by
      rw [hD]
      exact mul_nonneg hκ0 (pow_nonneg (abs_nonneg _) 2)
    by_cases h6 : ∃ i ∈ W, d / 2 ≤ (box K s).gen (fun g ↦ g i) g
    · obtain ⟨i, hi, h7⟩ := h6
      have h8 := Finset.single_le_sum (f := fun i ↦ (box K s).gen (fun g ↦ g i) g) h4 hi
      have h9 := h5 (-1)
      have h10 := h5 (N - 1)
      linarith
    · have h7 : ∀ i : ℤ, 0 ≤ i → i < 2 * N → raised K i g - g i < d / 2 := by
        intro i hi0 hi1
        by_contra h8
        refine h6 ⟨i, (hWm i).2 ⟨hi0, hi1⟩, ?_⟩
        rw [gen_height, if_pos (hs i hi0 hi1)]
        exact not_lt.1 h8
      have h8 : ∀ z, N * (d / 2) ≤ |g (z + N) - g z - u * N| → d / 2 ≤ κ * D z g := by
        intro z hz
        rw [hD, ← hκ1]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hz 2) hκ0
      have h9 := Finset.sum_nonneg h4
      have h10 := h5 (-1)
      have h11 := h5 (N - 1)
      rcases far_of_no_rise hd0 hd h1 h2 h7 with h12 | h12
      · have h13 := h8 (-1) h12
        linarith
      · have h13 := h8 (N - 1) h12
        linarith
  -- the mean over all states
  have h4 : 1 * (d / 2) ≤ ∑ i ∈ W, meanRaise K s t i (line u) +
      (κ * (box K s).semi t (D (-1)) (line u) + κ * (box K s).semi t (D (N - 1)) (line u)) := by
    have h5 := (hasSum_weight (box K s) t).mul_right (d / 2)
    have h6 : HasSum (fun l ↦ ∑ i ∈ W, (box K s).weight t l *
        (box K s).gen (fun g ↦ g i) ((box K s).run (line u) l))
        (∑ i ∈ W, meanRaise K s t i (line u)) :=
      hasSum_sum fun i _ ↦ ((tame_height K s i).gen.summable t (line u)).hasSum
    have h7 := h6.add ((((hDt (-1)).summable t (line u)).hasSum.mul_left κ).add
      (((hDt (N - 1)).summable t (line u)).hasSum.mul_left κ))
    refine hasSum_le (fun l ↦ ?_) h5 h7
    have h8 := mul_le_mul_of_nonneg_left (h3 _ ((admissible_line hu0 huK).run_box hK l))
      (weight_nonneg (box_nonneg K s) ht l)
    refine h8.trans (le_of_eq ?_)
    rw [← Finset.mul_sum]
    ring
  have h5 : ∀ z : ℤ, z = -1 ∨ z = N - 1 → κ * (box K s).semi t (D z) (line u) ≤ d / 8 := by
    intro z hz
    rw [hD]
    exact (mul_le_mul_of_nonneg_left (hm z hz) hκ0).trans hκ2
  have h6 := h5 (-1) (Or.inl rfl)
  have h7 := h5 (N - 1) (Or.inr rfl)
  -- one of the terms is large enough
  by_contra hc
  have h8 : ∀ i ∈ W, meanRaise K s t i (line u) ≤ d / (8 * N) := fun i hi ↦
    (not_le.1 fun h ↦ hc ⟨i, (hWm i).1 hi, h⟩).le
  have h9 : ∃ i ∈ W, meanRaise K s t i (line u) < d / (8 * N) :=
    ⟨0, (hWm 0).2 ⟨le_rfl, by omega⟩, not_le.1 fun h ↦ hc ⟨0, ⟨le_rfl, by omega⟩, h⟩⟩
  have h10 := Finset.sum_lt_sum h8 h9
  have h11 : ∑ _i ∈ W, d / (8 * (N : ℝ)) = d / 4 := by
    have h12 : W.card = 2 * N := by
      rw [hW, Int.card_Ico]
      omega
    rw [Finset.sum_const, nsmul_eq_mul, h12, mul_div_assoc', div_eq_div_iff (by positivity)
      (by norm_num)]
    push_cast
    ring
  rw [h11] at h10
  linarith

/-- **In every large box, at every time up to `T`, some place of a fixed window rises at a speed of
at least `a`.**  The place may depend on the time and on the box. -/
theorem exists_eventually_active (K : ℕ) {d : ℝ} (hd : 0 < d) : ∃ (N : ℕ) (a : ℝ), 0 < a ∧
    ∀ u, d ≤ u → u ≤ K - d → ∀ T : ℝ, ∀ᶠ n : ℕ in atTop, ∀ t ∈ Set.Icc 0 T,
      ∃ i : ℤ, |i| ≤ N ∧ a ≤ meanRaise K (wide n) t i (line u) := by
  obtain ⟨C, -, hr⟩ := exists_eventually_rough K
  obtain ⟨d', hd'⟩ : ∃ d', d' = min d 1 := ⟨_, rfl⟩
  have hd0 : 0 < d' := by
    rw [hd']
    exact lt_min hd one_pos
  have hd1 : d' ≤ 1 := by
    rw [hd']
    exact min_le_right _ _
  have hdd : d' ≤ d := by
    rw [hd']
    exact min_le_left _ _
  obtain ⟨M, hM⟩ := exists_nat_ge (16 * C / d' ^ 2)
  obtain ⟨N, hN⟩ : ∃ N, N = M + 1 := ⟨_, rfl⟩
  have hN0 : 0 < N := by omega
  have hN1 : (0 : ℝ) < N := Nat.cast_pos.2 hN0
  have hCN : 16 * C ≤ d' ^ 2 * N := by
    have h1 : 16 * C / d' ^ 2 ≤ N := by
      refine hM.trans (Nat.cast_le.2 ?_)
      omega
    rw [div_le_iff₀ (pow_pos hd0 2)] at h1
    linarith
  refine ⟨2 * N, d' / (8 * N), by positivity, fun u h1 h2 T ↦ ?_⟩
  filter_upwards [hr u (hd.le.trans h1) (by linarith) T (2 * N),
    eventually_ge_atTop (2 * N)] with n gr hn t ht
  obtain ⟨i, hi, h3⟩ := exists_meanRaise_ge (K := (K : ℝ)) (s := wide n) (C := C) hN0 hd0 hd1
    (hdd.trans h1) (by linarith) ht.1
    (fun i h3 h4 ↦ mem_wide.2 ⟨by omega, by omega⟩)
    (fun z hz ↦ (gr t ht z (by
      rw [abs_le]
      push_cast
      rcases hz with rfl | rfl <;> constructor <;> omega) N (by omega) (by omega)).1) hCN
  refine ⟨i, ?_, h3⟩
  rw [abs_le]
  push_cast
  constructor <;> omega

end KExclusionFlux.KExclusion
