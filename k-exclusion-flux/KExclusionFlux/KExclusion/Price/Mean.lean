/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Price.Contact
public import KExclusionFlux.KExclusion.Price.Corner
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Probability.Moments.Basic

/-!
# Prices are typical in every direction

The mean excess of the best way from `0` to `y` in `n` units of time is at least `n * gap (y / n)`.
Here it is shown that it is not much larger: for every `δ > 0` it is at most
`n * gap (y / n) + δ * (n + |y|) + C` (`SharpExcess.le_mul_gap`).  So prices are close to
`n * (speed K p + gap (y / n))`, up to an exponentially small probability
(`HeightsArePrices.typicalPrices`).

*Proof.*  Take densities `u₀ < u₁ < ... < u_M` close to each other, where `u₀` is close to `0` and
`u_M` is close to `K`.  For one large time `n` there are places `Y i` at which the mean excess is
close to its lower bound for the density `u i`.  Let `N` be about `j * n`.  If `y` lies between
`j * Y i` and `j * Y (i + 1)`, go to `y` in `j` pieces, each to `Y i` or to `Y (i + 1)`.  If `y`
lies beyond all `j * Y i`, use only the last one, and pay for the remaining steps.
-/

@[expose] public section

set_option autoImplicit false

open Filter MeasureTheory ProbabilityTheory Set

namespace KExclusionFlux.KExclusion.Price

variable {f : ℝ → ℝ} {K p D : ℝ} {e : ℕ → ℤ → ℝ}

/-! ### Pieces -/

theorem mul_le_gap (hf : Shape f K) {u : ℝ} (hu : u ∈ Icc 0 K) (p : ℝ) {n : ℕ} (hn : 1 ≤ n)
    (y : ℤ) : n * (f u - f p) + (u - p) * y ≤ n * gap f K p (y / n) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have h1 := mul_le_mul_of_nonneg_left (le_gap hf hu p ((y : ℝ) / n)) hn0.le
  have h2 : (n : ℝ) * (f u - f p + (u - p) * ((y : ℝ) / n)) =
      n * (f u - f p) + (u - p) * ((y : ℝ) / n * n) := by ring
  rwa [h2, div_mul_cancel₀ _ hn0.ne'] at h1

/-- A place at which the bound for the density `u` is nearly attained isn't far away. -/
theorem MeanExcess.place_le (he : MeanExcess f K p D e) (hf : Shape f K) {u ε : ℝ}
    (hu : u ∈ Icc 0 K) (hε : ε ≤ 1) {n : ℕ} {y : ℤ}
    (hy : e n y ≤ n * (f u - f p + ε) + (u - p) * y) :
    (K - u) * y ≤ n * (K + 1) ∧ u * -(y : ℝ) ≤ n * (K + 1) := by
  have hK : 0 ≤ K := hu.1.trans hu.2
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 := he.line_le K ⟨hK, le_rfl⟩ n y
  have h2 := he.line_le 0 ⟨le_rfl, hK⟩ n y
  have h3 := mul_le_mul_of_nonneg_left ((hf.le_left u hu).trans hu.2) hn0
  have h4 := mul_nonneg hn0 (hf.nonneg K ⟨hK, le_rfl⟩)
  have h5 := mul_nonneg hn0 (hf.nonneg 0 ⟨le_rfl, hK⟩)
  have h6 := mul_le_mul_of_nonneg_left hε hn0
  constructor <;> linarith

theorem SharpExcess.mul_le (he : SharpExcess f K p D e) (n : ℕ) (y : ℤ) (s : ℕ) :
    e (s * n) (s * y) ≤ s * e n y := by
  induction s with
  | zero =>
    have h1 := he.le_abs 0 0
    rw [Int.cast_zero, abs_zero, mul_zero, Nat.cast_zero, add_zero] at h1
    rw [Nat.cast_zero, Nat.cast_zero, zero_mul, zero_mul, zero_mul]
    exact h1
  | succ s ih =>
    have h1 := he.add_le (s * n) n (s * y) y
    have h2 : (s + 1) * n = s * n + n := by ring
    have h3 : ((s + 1 : ℕ) : ℤ) * y = s * y + y := by
      push_cast
      ring
    have h4 : ((s + 1 : ℕ) : ℝ) = s + 1 := Nat.cast_succ s
    rw [h2, h3, h4]
    linarith

/-- `S` pieces of one kind, `T` pieces of another kind, and a rest. -/
theorem SharpExcess.pieces_le (he : SharpExcess f K p D e) (n S T r : ℕ) (y y' ρ : ℤ) :
    e ((S + T) * n + r) (S * y + T * y' + ρ) ≤
      S * e n y + T * e n y' + (D * |(ρ : ℝ)| + r) := by
  have h1 := he.add_le (S * n + T * n) r (S * y + T * y') ρ
  have h2 := he.add_le (S * n) (T * n) (S * y) (T * y')
  have h3 := he.mul_le n y S
  have h4 := he.mul_le n y' T
  have h5 := he.le_abs r ρ
  have h6 : (S + T) * n + r = S * n + T * n + r := by ring
  rw [h6]
  linarith

/-! ### Numbers -/

theorem mul_le_of_abs {x y a b : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b) : x * y ≤ a * b :=
  (le_abs_self _).trans ((abs_mul x y).le.trans
    (mul_le_mul hx hy (abs_nonneg y) ((abs_nonneg x).trans hx)))

/-- The numbers in the case of a place between two others. -/
theorem between_le {α j n N r F F' G ε η R u u' y Y Y' ρ : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (hj : 0 ≤ j) (hr : 0 ≤ r) (hrn : r ≤ n) (hN : N = j * n + r) (hε : 0 ≤ ε)
    (hy : y = j * (α * Y + (1 - α) * Y') + ρ) (h1 : N * F + (u - p) * y ≤ G)
    (h2 : N * F' + (u' - p) * y ≤ G) (hF : |F| ≤ K) (hF' : |F'| ≤ K) (hu : |u - p| ≤ K)
    (hu' : |u' - p| ≤ K) (huu : |u - u'| ≤ η) (hYY : |Y - Y'| ≤ R) (hρ : |ρ| ≤ R) :
    j * α * (n * (F + ε) + (u - p) * Y) + j * (1 - α) * (n * (F' + ε) + (u' - p) * Y') ≤
      G + ε * N + j * (η * R) + n * K + R * K := by
  have hβ : 0 ≤ 1 - α := by linarith
  have comb : ∀ {x x' : ℝ}, |x| ≤ K → |x'| ≤ K → |α * x + (1 - α) * x'| ≤ K := by
    intro x x' hx hx'
    have g1 := mul_le_mul_of_nonneg_left (abs_le.1 hx).1 hα
    have g2 := mul_le_mul_of_nonneg_left (abs_le.1 hx).2 hα
    have g3 := mul_le_mul_of_nonneg_left (abs_le.1 hx').1 hβ
    have g4 := mul_le_mul_of_nonneg_left (abs_le.1 hx').2 hβ
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have h3 := mul_le_mul_of_nonneg_left h1 hα
  have h4 := mul_le_mul_of_nonneg_left h2 hβ
  have hr' : |-r| ≤ n := by rwa [abs_neg, abs_of_nonneg hr]
  have t1 := mul_le_of_abs hr' (comb hF hF')
  have hρ' : |-ρ| ≤ R := by rwa [abs_neg]
  have t2 := mul_le_of_abs hρ' (comb hu hu')
  have t3 := mul_le_of_abs huu hYY
  have hηR : 0 ≤ η * R := mul_nonneg ((abs_nonneg _).trans huu) ((abs_nonneg _).trans hYY)
  have hαβ : 0 ≤ α * (1 - α) := mul_nonneg hα hβ
  have hαβ1 : α * (1 - α) ≤ 1 := mul_le_one₀ hα1 hβ (by linarith)
  have t4 : j * (α * (1 - α) * ((u - u') * (Y - Y'))) ≤ j * (η * R) := by
    refine mul_le_mul_of_nonneg_left ?_ hj
    exact (mul_le_mul_of_nonneg_left t3 hαβ).trans (mul_le_of_le_one_left hηR hαβ1)
  have t5 : ε * (j * n) ≤ ε * N := mul_le_mul_of_nonneg_left (by linarith) hε
  have key : j * α * (n * (F + ε) + (u - p) * Y) + j * (1 - α) * (n * (F' + ε) + (u' - p) * Y') =
      α * (N * F + (u - p) * y) + (1 - α) * (N * F' + (u' - p) * y) +
        -r * (α * F + (1 - α) * F') + ε * (j * n) +
          j * (α * (1 - α) * ((u - u') * (Y - Y'))) +
            -ρ * (α * (u - p) + (1 - α) * (u' - p)) := by
    rw [hy, hN]
    ring
  rw [key]
  linarith

/-- The numbers in the case of a place beyond all others. -/
theorem beyond_le {j n N r F G ε d κ s u y Y E : ℝ} (hr : 0 ≤ r) (hrn : r ≤ n)
    (hN : N = j * n + r) (hε : 0 ≤ ε) (hdκ : 0 ≤ d * κ)
    (hE : E ≤ j * (n * (F + ε) + (u - p) * Y) + r + (u - p + s) * (y - j * Y))
    (hs : s * (y - j * Y) ≤ d * |y| + d * κ * (j * n)) (h1 : N * F + (u - p) * y ≤ G)
    (hF : |F| ≤ K) : E ≤ G + ε * N + d * |y| + d * κ * N + n * K + n := by
  have hr' : |-r| ≤ n := by rwa [abs_neg, abs_of_nonneg hr]
  have t1 := mul_le_of_abs hr' hF
  have t2 : ε * (j * n) ≤ ε * N := mul_le_mul_of_nonneg_left (by linarith) hε
  have t3 : d * κ * (j * n) ≤ d * κ * N := mul_le_mul_of_nonneg_left (by linarith) hdκ
  have key : j * (n * (F + ε) + (u - p) * Y) + r + (u - p + s) * (y - j * Y) =
      N * F + (u - p) * y + -r * F + ε * (j * n) + s * (y - j * Y) + r := by
    rw [hN]
    ring
  rw [key] at hE
  linarith

theorem exists_step {g : ℕ → ℤ} {y : ℤ} (h0 : g 0 ≤ y) :
    ∀ M, y < g M → ∃ i < M, g i ≤ y ∧ y < g (i + 1)
  | 0, h => absurd h (not_lt.2 h0)
  | M + 1, h => by
    rcases le_or_gt (g M) y with h1 | h1
    · exact ⟨M, Nat.lt_succ_self M, h1, h⟩
    · obtain ⟨i, hi, h2⟩ := exists_step h0 M h1
      exact ⟨i, hi.trans (Nat.lt_succ_self M), h2⟩

/-! ### The mean excess in every direction -/

/-- **The mean excess is hardly larger than the gap for each unit of time,** in every direction. -/
theorem SharpExcess.le_mul_gap (he : SharpExcess f K p D e) (hf : Shape f K) (hp : p ∈ Ioo 0 K)
    (hD : 0 ≤ D) (ht : ∀ (n : ℕ) (y y' : ℤ), e n y' ≤ e n y + toll (K - p) p y y') {δ : ℝ}
    (hδ : 0 < δ) : ∃ C : ℝ, ∀ (n : ℕ) (y : ℤ), 1 ≤ n →
      e n y ≤ n * gap f K p (y / n) + δ * (n + |(y : ℝ)|) + C := by
  have hK : 0 < K := hp.1.trans hp.2
  have hK1 : 0 < K + 1 := by linarith
  -- the constants
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = 2 * (K + 1) / K := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by
    rw [hκ]
    exact div_pos (by linarith) hK
  have hκK : κ * K = 2 * (K + 1) := by rw [hκ, div_mul_cancel₀ _ hK.ne']
  obtain ⟨d, hd⟩ : ∃ d, d = min (K / 4) (δ / (4 * (1 + κ))) := ⟨_, rfl⟩
  have hd0 : 0 < d := by
    rw [hd]
    exact lt_min (by linarith) (div_pos hδ (by linarith))
  have hdK : d ≤ K / 4 := by
    rw [hd]
    exact min_le_left _ _
  have hdδ : d * (1 + κ) ≤ δ / 4 := by
    have h1 : d ≤ δ / (4 * (1 + κ)) := by
      rw [hd]
      exact min_le_right _ _
    rw [le_div_iff₀ (by linarith)] at h1
    linarith
  have hdκ : 0 < d * κ := mul_pos hd0 hκ0
  obtain ⟨B, hB⟩ : ∃ B, B = (K + 1) / d := ⟨_, rfl⟩
  have hB0 : 0 < B := by
    rw [hB]
    exact div_pos hK1 hd0
  have hBd : B * d = K + 1 := by rw [hB, div_mul_cancel₀ _ hd0.ne']
  obtain ⟨M, hM⟩ := exists_nat_gt (8 * K * B / δ)
  have hM0 : (0 : ℝ) < M := (div_pos (by positivity) hδ).trans hM
  obtain ⟨η, hη⟩ : ∃ η, η = (K - 2 * d) / M := ⟨_, rfl⟩
  have hη0 : 0 ≤ η := by
    rw [hη]
    exact div_nonneg (by linarith) hM0.le
  have hηM : η * M = K - 2 * d := by rw [hη, div_mul_cancel₀ _ hM0.ne']
  have hηB : η * (2 * B) ≤ δ / 4 := by
    rw [div_lt_iff₀ hδ] at hM
    have h1 : η * (2 * B) * M ≤ δ / 4 * M := by
      have h2 : η * (2 * B) * M = (K - 2 * d) * (2 * B) := by
        rw [← hηM]
        ring
      have h3 : (K - 2 * d) * (2 * B) ≤ K * (2 * B) :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      rw [h2]
      linarith
    exact le_of_mul_le_mul_right h1 hM0
  obtain ⟨u, hu⟩ : ∃ u : ℕ → ℝ, ∀ i, u i = d + i * η := ⟨fun i ↦ d + i * η, fun _ ↦ rfl⟩
  have hu0 : u 0 = d := by rw [hu, Nat.cast_zero, zero_mul, add_zero]
  have huM : u M = K - d := by
    rw [hu]
    linarith
  have hus : ∀ i, u (i + 1) = u i + η := by
    intro i
    rw [hu, hu, Nat.cast_add_one]
    ring
  have hud : ∀ i ≤ M, d ≤ u i ∧ u i ≤ K - d := by
    intro i hi
    rw [hu]
    have h1 : (i : ℝ) * η ≤ M * η := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hi) hη0
    have h2 : 0 ≤ (i : ℝ) * η := mul_nonneg (Nat.cast_nonneg i) hη0
    exact ⟨by linarith, by linarith⟩
  have huI : ∀ i ≤ M, u i ∈ Icc 0 K := fun i hi ↦
    ⟨hd0.le.trans (hud i hi).1, (hud i hi).2.trans (by linarith)⟩
  obtain ⟨ε, hε⟩ : ∃ ε, ε = min 1 (δ / 4) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by
    rw [hε]
    exact lt_min one_pos (by linarith)
  have hε1 : ε ≤ 1 := by
    rw [hε]
    exact min_le_left _ _
  have hεδ : ε ≤ δ / 4 := by
    rw [hε]
    exact min_le_right _ _
  -- one large time
  have h1 : ∀ᶠ n : ℕ in atTop, ∀ i ∈ Finset.range (M + 1), ∃ y : ℤ,
      e n y ≤ n * (f (u i) - f p + ε) + (u i - p) * y :=
    (eventually_all_finset _).2 fun i hi ↦ by
      have h2 := hud i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
      exact he.exists_le (u i) ⟨hd0.trans_le h2.1, h2.2.trans_lt (by linarith)⟩ ε hε0
  obtain ⟨n, hn1, hn⟩ := ((eventually_ge_atTop 1).and h1).exists
  have h2 : ∀ i, ∃ y : ℤ, i ≤ M → e n y ≤ n * (f (u i) - f p + ε) + (u i - p) * y := by
    intro i
    by_cases hi : i ≤ M
    · obtain ⟨y, hy⟩ := hn i (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
      exact ⟨y, fun _ ↦ hy⟩
    · exact ⟨0, fun h ↦ absurd h hi⟩
  choose Y hY using h2
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn1
  have hYB : ∀ i ≤ M, |(Y i : ℝ)| ≤ B * n := by
    intro i hi
    obtain ⟨h3, h4⟩ := he.toMeanExcess.place_le hf (huI i hi) hε1 (hY i hi)
    have h5 : |(Y i : ℝ)| * d ≤ B * n * d := by
      have h6 : B * n * d = n * (K + 1) := by
        rw [← hBd]
        ring
      rw [h6]
      rcases le_total 0 (Y i : ℝ) with h7 | h7
      · rw [abs_of_nonneg h7]
        have h8 := mul_le_mul_of_nonneg_right (by linarith [(hud i hi).2] : d ≤ K - u i) h7
        linarith
      · rw [abs_of_nonpos h7]
        have h8 := mul_le_mul_of_nonneg_right (hud i hi).1 (neg_nonneg.2 h7)
        linarith
    exact le_of_mul_le_mul_right h5 hd0
  have hF : ∀ i ≤ M, |f (u i) - f p| ≤ K := by
    intro i hi
    have hp' : p ∈ Icc 0 K := ⟨hp.1.le, hp.2.le⟩
    have h3 := hf.nonneg _ (huI i hi)
    have h4 := (hf.le_left _ (huI i hi)).trans (huI i hi).2
    have h5 := hf.nonneg p hp'
    have h6 := (hf.le_left p hp').trans hp'.2
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hup : ∀ i ≤ M, |u i - p| ≤ K := fun i hi ↦
    abs_le.2 ⟨by linarith [(huI i hi).1, hp.2], by linarith [(huI i hi).2, hp.1]⟩
  have hBn : 0 ≤ 2 * B * n := by positivity
  have hDBn := mul_nonneg hD hBn
  have hKBn := mul_nonneg hBn hK.le
  have hnK := mul_nonneg hn0.le hK.le
  refine ⟨D * (2 * B * n) + n + n * K + 2 * B * n * K, fun N y hN ↦ ?_⟩
  obtain ⟨j, hj⟩ : ∃ j, j = N / n := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = N % n := ⟨_, rfl⟩
  have hNj : N = j * n + r := by
    rw [hj, hr]
    exact (Nat.div_add_mod' N n).symm
  have hrn : (r : ℝ) ≤ n := by
    rw [hr]
    exact Nat.cast_le.2 (Nat.mod_lt N hn1).le
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hNr : (N : ℝ) = j * n + r := by
    rw [hNj, Nat.cast_add, Nat.cast_mul]
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hy0 : 0 ≤ |(y : ℝ)| := abs_nonneg _
  have hεN := mul_le_mul_of_nonneg_right hεδ hN0
  -- beyond all places
  have far : ∀ i ≤ M, ∀ s : ℝ, toll (K - p) p (j * Y i) y ≤ (u i - p + s) * (y - j * Y i) →
      s * (y - j * Y i) ≤ d * |(y : ℝ)| + d * κ * (j * n) →
        e N y ≤ N * gap f K p (y / N) + δ * (N + |(y : ℝ)|) +
          (D * (2 * B * n) + n + n * K + 2 * B * n * K) := by
    intro i hi s hs1 hs2
    have h3 : e N (j * Y i) ≤ j * e n (Y i) + r := by
      have g1 := he.add_le (j * n) r (j * Y i) 0
      have g2 := he.mul_le n (Y i) j
      have g3 := he.le_abs r 0
      rw [Int.cast_zero, abs_zero, mul_zero, zero_add] at g3
      rw [add_zero, ← hNj] at g1
      linarith
    have h5 := ht N (j * Y i) y
    have h6 := mul_le_mul_of_nonneg_left (hY i hi) hj0
    have h7 := beyond_le (p := p) hr0 hrn hNr hε0.le hdκ.le (E := e N y) (s := s) (by linarith) hs2
      (mul_le_gap hf (huI i hi) p hN y) (hF i hi)
    have h8 := mul_le_mul_of_nonneg_right (by linarith : d * κ ≤ δ / 4) hN0
    have h9 := mul_le_mul_of_nonneg_right (by linarith : d ≤ δ / 4) hy0
    have h10 := mul_nonneg hδ.le hN0
    have h11 := mul_nonneg hδ.le hy0
    linarith
  rcases le_or_gt ((j : ℤ) * Y M) y with hb | hb
  · -- to the right of all places
    have hb' : (j : ℝ) * Y M ≤ y := by
      have h3 : (((j : ℤ) * Y M : ℤ) : ℝ) ≤ y := Int.cast_le.2 hb
      rwa [Int.cast_mul, Int.cast_natCast] at h3
    refine far M le_rfl d ?_ ?_
    · have h3 : u M - p + d = K - p := by
        rw [huM]
        ring
      rw [h3]
      unfold toll
      rw [Int.cast_mul, Int.cast_natCast]
      refine max_le le_rfl ?_
      have h4 := mul_nonneg hp.1.le (sub_nonneg.2 hb')
      have h5 := mul_nonneg (sub_nonneg.2 hp.2.le) (sub_nonneg.2 hb')
      linarith
    · obtain ⟨_, h3⟩ := he.toMeanExcess.place_le hf (huI M le_rfl) hε1 (hY M le_rfl)
      have h4 : -(Y M : ℝ) ≤ κ * n := by
        rcases le_total 0 (Y M : ℝ) with h5 | h5
        · have h6 := mul_nonneg hκ0.le hn0.le
          linarith
        · rw [huM] at h3
          have h6 := mul_le_mul_of_nonneg_right (by linarith : K / 2 ≤ K - d) (neg_nonneg.2 h5)
          have h7 : -(Y M : ℝ) * K ≤ κ * n * K := by
            have h8 : κ * n * K = n * (2 * (K + 1)) := by
              rw [← hκK]
              ring
            rw [h8]
            linarith
          exact le_of_mul_le_mul_right h7 hK
      have h5 := mul_le_mul_of_nonneg_left h4 (mul_nonneg hd0.le hj0)
      have h6 := mul_le_mul_of_nonneg_left (le_abs_self (y : ℝ)) hd0.le
      linarith
  · rcases lt_or_ge y ((j : ℤ) * Y 0) with hb0 | hb0
    · -- to the left of all places
      have hb' : (y : ℝ) ≤ j * Y 0 := by
        have h3 : (y : ℝ) ≤ (((j : ℤ) * Y 0 : ℤ) : ℝ) := Int.cast_le.2 hb0.le
        rwa [Int.cast_mul, Int.cast_natCast] at h3
      refine far 0 (Nat.zero_le M) (-d) ?_ ?_
      · have h3 : (u 0 - p + -d) * ((y : ℝ) - j * Y 0) = p * (j * Y 0 - y) := by
          rw [hu0]
          ring
        rw [h3]
        unfold toll
        rw [Int.cast_mul, Int.cast_natCast]
        refine max_le ?_ le_rfl
        have h4 := mul_nonneg hp.1.le (sub_nonneg.2 hb')
        have h5 := mul_nonneg (sub_nonneg.2 hp.2.le) (sub_nonneg.2 hb')
        linarith
      · obtain ⟨h3, _⟩ := he.toMeanExcess.place_le hf (huI 0 (Nat.zero_le M)) hε1
          (hY 0 (Nat.zero_le M))
        have h4 : (Y 0 : ℝ) ≤ κ * n := by
          rcases le_total (Y 0 : ℝ) 0 with h5 | h5
          · have h6 := mul_nonneg hκ0.le hn0.le
            linarith
          · rw [hu0] at h3
            have h6 := mul_le_mul_of_nonneg_right (by linarith : K / 2 ≤ K - d) h5
            have h7 : (Y 0 : ℝ) * K ≤ κ * n * K := by
              have h8 : κ * n * K = n * (2 * (K + 1)) := by
                rw [← hκK]
                ring
              rw [h8]
              linarith
            exact le_of_mul_le_mul_right h7 hK
        have h5 := mul_le_mul_of_nonneg_left h4 (mul_nonneg hd0.le hj0)
        have h6 := mul_le_mul_of_nonneg_left (neg_abs_le (y : ℝ)) hd0.le
        linarith
    · -- between two places
      obtain ⟨i, hi, h3, h4⟩ := exists_step (g := fun i ↦ (j : ℤ) * Y i) hb0 M hb
      have h3 : (j : ℤ) * Y i ≤ y := h3
      have h4 : y < (j : ℤ) * Y (i + 1) := h4
      have hi' : i ≤ M := hi.le
      have hi1 : i + 1 ≤ M := hi
      have hjz : (0 : ℤ) ≤ j := Int.natCast_nonneg j
      have hj1 : 1 ≤ j := by
        by_contra h5
        have h6 : j = 0 := by omega
        rw [h6, Nat.cast_zero, zero_mul] at h3 h4
        omega
      have hΔ : 0 < Y (i + 1) - Y i := by
        by_contra h5
        have h6 := mul_le_mul_of_nonneg_left (by omega : Y (i + 1) ≤ Y i) hjz
        omega
      obtain ⟨t, ht'⟩ : ∃ t, t = (y - j * Y i) / (Y (i + 1) - Y i) := ⟨_, rfl⟩
      obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = (y - j * Y i) % (Y (i + 1) - Y i) := ⟨_, rfl⟩
      have ht0 : 0 ≤ t := by
        rw [ht']
        exact Int.ediv_nonneg (by omega) hΔ.le
      have htj : t < j := by
        rw [ht']
        refine Int.ediv_lt_of_lt_mul hΔ ?_
        have h5 : (j : ℤ) * (Y (i + 1) - Y i) = j * Y (i + 1) - j * Y i := by ring
        rw [h5]
        omega
      have hρ0 : 0 ≤ ρ := by
        rw [hρ]
        exact Int.emod_nonneg _ hΔ.ne'
      have hρ1 : ρ < Y (i + 1) - Y i := by
        rw [hρ]
        exact Int.emod_lt_of_pos _ hΔ
      have hyt : y - j * Y i = (Y (i + 1) - Y i) * t + ρ := by
        rw [ht', hρ]
        exact (Int.mul_ediv_add_emod _ _).symm
      obtain ⟨T, hT⟩ := Int.eq_ofNat_of_zero_le ht0
      have hTj : T ≤ j := by omega
      obtain ⟨S, hS⟩ := Nat.exists_eq_add_of_le' hTj
      have hSz : (j : ℤ) = S + T := by
        rw [hS, Nat.cast_add]
      have hSr : (j : ℝ) = S + T := by
        rw [hS, Nat.cast_add]
      have hy1 : y = S * Y i + T * Y (i + 1) + ρ := by
        have h5 : y = j * Y i + ((Y (i + 1) - Y i) * t + ρ) := by rw [← hyt]; ring
        rw [h5, hSz, hT]
        ring
      have h5 := he.pieces_le n S T r (Y i) (Y (i + 1)) ρ
      rw [← hy1, ← hS, ← hNj] at h5
      have h6 := mul_le_mul_of_nonneg_left (hY i hi') (Nat.cast_nonneg (α := ℝ) S)
      have h7 := mul_le_mul_of_nonneg_left (hY (i + 1) hi1) (Nat.cast_nonneg (α := ℝ) T)
      have hjr : (0 : ℝ) < j := Nat.cast_pos.2 hj1
      obtain ⟨α, hα⟩ : ∃ α, α = (S : ℝ) / j := ⟨_, rfl⟩
      have hα0 : 0 ≤ α := by
        rw [hα]
        exact div_nonneg (Nat.cast_nonneg S) hjr.le
      have hjα : (j : ℝ) * α = S := by rw [hα, mul_div_cancel₀ _ hjr.ne']
      have hα1 : α ≤ 1 := by
        rw [hα, div_le_one hjr, hSr]
        exact le_add_of_nonneg_right (Nat.cast_nonneg T)
      have hjβ : (j : ℝ) * (1 - α) = T := by
        rw [mul_sub, mul_one, hjα, hSr]
        ring
      have hYY : |(Y i : ℝ) - Y (i + 1)| ≤ 2 * B * n := by
        have h8 := abs_sub (Y i : ℝ) (Y (i + 1))
        have h9 := hYB i hi'
        have h10 := hYB (i + 1) hi1
        linarith
      have hρR : |(ρ : ℝ)| ≤ 2 * B * n := by
        refine le_trans ?_ hYY
        have h8 : (ρ : ℝ) ≤ Y (i + 1) - Y i := by
          rw [← Int.cast_sub]
          exact Int.cast_le.2 hρ1.le
        have h9 : (0 : ℝ) ≤ ρ := by exact_mod_cast hρ0
        rw [abs_of_nonneg h9, abs_sub_comm]
        exact h8.trans (le_abs_self _)
      have h8 := between_le (p := p) (K := K) (ε := ε) (η := η) hα0 hα1 hj0 hr0 hrn hNr hε0.le
        (y := y) (Y := Y i) (Y' := Y (i + 1)) (ρ := ρ) (u := u i) (u' := u (i + 1)) (by
          have h9 : (y : ℝ) = S * Y i + T * Y (i + 1) + ρ := by
            have h10 := congrArg (Int.cast : ℤ → ℝ) hy1
            rw [Int.cast_add, Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_natCast,
              Int.cast_natCast] at h10
            exact h10
          rw [h9, ← hjα, ← hjβ]
          ring)
        (mul_le_gap hf (huI i hi') p hN y) (mul_le_gap hf (huI (i + 1) hi1) p hN y) (hF i hi')
        (hF (i + 1) hi1) (hup i hi') (hup (i + 1) hi1) (by
          rw [hus, sub_add_cancel_left, abs_neg, abs_of_nonneg hη0]) hYY hρR
      rw [hjα, hjβ] at h8
      have h9 := mul_le_mul_of_nonneg_left hρR hD
      have h10 : (j : ℝ) * (η * (2 * B * n)) ≤ δ / 4 * N := by
        have h11 : (j : ℝ) * (η * (2 * B * n)) = η * (2 * B) * (j * n) := by ring
        rw [h11]
        exact mul_le_mul hηB (by linarith) (mul_nonneg hj0 hn0.le) (by linarith)
      have h11 := mul_nonneg hδ.le hN0
      have h12 := mul_nonneg hδ.le hy0
      linarith

/-! ### Typical prices -/

theorem HeightsArePrices.exists_meanExcess_le_gap {K : ℕ} (H : HeightsArePrices K p)
    (hp : p ∈ Ioo 0 (K : ℝ)) {δ : ℝ} (hδ : 0 < δ) : ∃ C : ℝ, ∀ (n : ℕ) (y : ℤ), 1 ≤ n →
      meanExcess K p n y ≤ n * gap (speed K) K p (y / n) + δ * (n + |(y : ℝ)|) + C := by
  refine (H.sharpExcess hp.1.le hp.2.le).le_mul_gap (shape_speed K) hp (Nat.cast_nonneg K)
    (fun n y y' ↦ ?_) hδ
  rw [meanExcess_eq hp.1.le hp.2.le, meanExcess_eq hp.1.le hp.2.le]
  have h1 : ∫ ω, price (K - p) p Set.univ ω 0 n 0 y' ∂blockLaw ≤
      ∫ ω, (price (K - p) p Set.univ ω 0 n 0 y + toll (K - p) p y y') ∂blockLaw := by
    refine integral_mono (integrable_price_univ hp.1.le hp.2.le n 0 y')
      ((integrable_price_univ hp.1.le hp.2.le n 0 y).add (integrable_const _)) fun ω ↦ ?_
    exact price_le_add_toll (sub_nonneg.2 hp.2.le) hp.1.le (fun _ ↦ ⟨0, Set.mem_univ _⟩)
      ω 0 n 0 y y'
  rw [integral_add (integrable_price_univ hp.1.le hp.2.le n 0 y) (integrable_const _),
    integral_const, probReal_univ, one_smul] at h1
  linarith

/-- **Chernoff's bound for a price,** on both sides of its mean. -/
theorem HeightsArePrices.price_far_le {K : ℝ} (H : HeightsArePrices K p) (hp : 0 ≤ p) (hpK : p ≤ K)
    (n : ℕ) (x y : ℤ) {θ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (s : ℝ) :
    blockLaw.real {ω | s ≤ |price (K - p) p Set.univ ω 0 n x y -
      ∫ ω', price (K - p) p Set.univ ω' 0 n x y ∂blockLaw|} ≤
        2 * Real.exp (n * θ ^ 2 - θ * s) := by
  obtain ⟨X, hX⟩ : ∃ X : Blocks → ℝ, X = fun ω ↦ price (K - p) p Set.univ ω 0 n x y := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = ∫ ω', price (K - p) p Set.univ ω' 0 n x y ∂blockLaw := ⟨_, rfl⟩
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h0 : ∀ θ : ℝ, |θ| ≤ 1 → mgf X blockLaw θ ≤ Real.exp (θ * m + n * θ ^ 2) := by
    intro θ h
    have h1 := H.integral_exp_price_le hp hpK n x y θ
    rw [← hm] at h1
    have h2 : mgf X blockLaw θ =
        ∫ ω, Real.exp (θ * price (K - p) p Set.univ ω 0 n x y) ∂blockLaw := by
      rw [hX]
      rfl
    rw [h2]
    refine h1.trans (Real.exp_le_exp.2 (add_le_add_right (mul_le_mul_of_nonneg_left ?_ hn0) _))
    exact (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le h)
  have hi : ∀ θ : ℝ, Integrable (fun ω ↦ Real.exp (θ * X ω)) blockLaw := by
    intro θ
    rw [hX]
    exact integrable_exp_price_univ hp hpK n x y θ
  have hθa : |θ| ≤ 1 := by rwa [abs_of_nonneg hθ]
  have h1 : blockLaw.real {ω | m + s ≤ X ω} ≤ Real.exp (n * θ ^ 2 - θ * s) := by
    refine (measure_ge_le_exp_mul_mgf (m + s) hθ (hi θ)).trans ?_
    refine (mul_le_mul_of_nonneg_left (h0 θ hθa) (Real.exp_pos _).le).trans (le_of_eq ?_)
    rw [← Real.exp_add]
    congr 1
    ring
  have h2 : blockLaw.real {ω | X ω ≤ m - s} ≤ Real.exp (n * θ ^ 2 - θ * s) := by
    refine (measure_le_le_exp_mul_mgf (m - s) (neg_nonpos.2 hθ) (hi (-θ))).trans ?_
    refine (mul_le_mul_of_nonneg_left (h0 (-θ) (by rwa [abs_neg])) (Real.exp_pos _).le).trans
      (le_of_eq ?_)
    rw [← Real.exp_add]
    congr 1
    ring
  have h3 : {ω | s ≤ |price (K - p) p Set.univ ω 0 n x y - m|} ⊆
      {ω | m + s ≤ X ω} ∪ {ω | X ω ≤ m - s} := by
    intro ω hω
    have h4 : s ≤ |X ω - m| := by
      rw [hX]
      exact hω
    rcases le_abs.1 h4 with h5 | h5
    · exact Or.inl (by change m + s ≤ X ω; linarith)
    · exact Or.inr (by change X ω ≤ m - s; linarith)
  rw [← hm]
  have h4 := (measureReal_mono (μ := blockLaw) h3 (measure_ne_top _ _)).trans
    (measureReal_union_le _ _)
  linarith

/-- **Prices are typical in every direction.** -/
theorem HeightsArePrices.typicalPrices {K : ℕ} (H : HeightsArePrices K p)
    (hp : p ∈ Ioo 0 (K : ℝ)) : TypicalPrices K p := by
  intro δ hδ
  have hp0 : 0 ≤ p := hp.1.le
  have hpK : p ≤ K := hp.2.le
  obtain ⟨C, hC⟩ := H.exists_meanExcess_le_gap hp (half_pos hδ)
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = min 1 (δ / 4) := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by
    rw [hθ]
    exact lt_min one_pos (by linarith)
  have hθ1 : θ ≤ 1 := by
    rw [hθ]
    exact min_le_left _ _
  have hθδ : θ ≤ δ / 4 := by
    rw [hθ]
    exact min_le_right _ _
  refine ⟨θ * (δ / 4), 2 * Real.exp (θ * |C|), mul_pos hθ0 (by linarith), fun n y hn ↦ ?_⟩
  obtain ⟨s, hs⟩ : ∃ s, s = (n : ℝ) + |(y : ℝ)| := ⟨_, rfl⟩
  have hns : (n : ℝ) ≤ s := by
    rw [hs]
    exact le_add_of_nonneg_right (abs_nonneg _)
  have h1 := H.price_far_le hp0 hpK n 0 y hθ0.le hθ1 (δ / 2 * s - |C|)
  obtain ⟨m, hm⟩ : ∃ m, m = ∫ ω, price (K - p) p Set.univ ω 0 n 0 y ∂blockLaw := ⟨_, rfl⟩
  have h2 := meanExcess_eq hp0 hpK n y
  have h3 := hC n y hn
  have h4 := (H.meanExcess_mem hp0 hpK).mul_gap_le ⟨hp0, hpK⟩ hn y
  rw [← hm] at h1 h2
  rw [← hs] at h3 ⊢
  refine (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _)).trans (h1.trans ?_)
  · have h5 : δ * s ≤ |price (K - p) p Set.univ ω 0 n 0 y -
        n * (speed K p + gap (speed K) K p (y / n))| := hω
    change δ / 2 * s - |C| ≤ |price (K - p) p Set.univ ω 0 n 0 y - m|
    have h6 := abs_sub_le (price (K - p) p Set.univ ω 0 n 0 y) m
      (n * (speed K p + gap (speed K) K p (y / n)))
    have h7 : |m - n * (speed K p + gap (speed K) K p (y / n))| ≤ δ / 2 * s + |C| := by
      have h8 := le_abs_self C
      have h9 := abs_nonneg C
      have h10 : 0 ≤ δ / 2 * s := mul_nonneg (by linarith) ((Nat.cast_nonneg n).trans hns)
      exact abs_le.2 ⟨by linarith, by linarith⟩
    linarith
  · rw [mul_assoc (2 : ℝ), ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) zero_le_two
    have h5 : θ * (n * θ) ≤ θ * (s * (δ / 4)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hns hθδ hθ0.le ((Nat.cast_nonneg n).trans hns)) hθ0.le
    linarith

end KExclusionFlux.KExclusion.Price
