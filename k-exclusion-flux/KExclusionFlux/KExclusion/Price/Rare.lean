/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Apart.TwoInTube
public import KExclusionFlux.KExclusion.Price.Slab
public import KExclusionFlux.KExclusion.Price.Typical

/-!
# Bad slabs are rare

Let `Serves` hold for the directions in `V`, and take a tube of the length `L`, about `M * h / x`,
with a direction in `V`.  A slab begins with the tube and lasts at most `A * h`.  For a way that
goes in the slab at most as far, the probability that the slab is not good (`GoodSlab`) is at most
`exp (-c * h)`, for a constant `c > 0` that depends only on the constants before
(`HeightsArePrices.exists_bad_slab_le`).

A slab can be bad for four reasons.
* One of two prices is not close to the typical one.  This is `HeightsArePrices.exists_price_near`.
* In the tube some price is too high, or some clock at one of its ends rings too often
  (`HeightsArePrices.exists_not_calm_le`).
* Given the clocks outside the tube, two savings are too likely with new clocks in it.  On average
  they have probability at most `exp (-1.7 * β * h)`, by `Serves.exists_two_le`.  So they have
  probability more than `exp (-1.5 * β * h)` only with probability `exp (-0.2 * β * h)`
  (`blockLaw_two_given_le`).
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace KExclusionFlux.KExclusion.Price

variable {K : ℕ} {p : ℝ}

/-! ### Calm tubes -/

/-- Two points of a tube are not farther apart than the tube is long, up to a constant. -/
theorem abs_sub_le_of_mem_tubeClocks {z : ℤ} {m L : ℕ} {Y : ℤ} {θ v₀ : ℝ} (hv : |(Y : ℝ) / L| ≤ v₀)
    {e e' : ℤ × ℕ} (he : e ∈ tubeClocks z m L Y (θ * L)) (he' : e' ∈ tubeClocks z m L Y (θ * L)) :
    |(e'.1 : ℝ) - e.1| ≤ (2 * θ + v₀) * L := by
  obtain ⟨⟨h1, h2, h3⟩, -⟩ := he
  obtain ⟨⟨h1', h2', h3'⟩, -⟩ := he'
  have hm : ∀ {k : ℕ}, m ≤ k → k ≤ m + L → (0 : ℝ) ≤ (k : ℝ) - m ∧ (k : ℝ) - m ≤ L := by
    intro k g1 g2
    have g3 : (m : ℝ) ≤ k := Nat.cast_le.2 g1
    have g4 : (k : ℝ) ≤ ((m + L : ℕ) : ℝ) := Nat.cast_le.2 g2
    rw [Nat.cast_add] at g4
    exact ⟨by linarith, by linarith⟩
  obtain ⟨i1, i2⟩ := hm h1 h2
  obtain ⟨i3, i4⟩ := hm h1' h2'
  have h4 : |((e'.2 : ℝ) - m) - ((e.2 : ℝ) - m)| ≤ L := abs_le.2 ⟨by linarith, by linarith⟩
  have h5 : |(Y : ℝ) / L * (((e'.2 : ℝ) - m) - ((e.2 : ℝ) - m))| ≤ v₀ * L := by
    rw [abs_mul]
    exact mul_le_mul hv h4 (abs_nonneg _) ((abs_nonneg _).trans hv)
  have h6 : (e'.1 : ℝ) - e.1 = ((e'.1 : ℝ) - z - Y / L * ((e'.2 : ℝ) - m)) -
      ((e.1 : ℝ) - z - Y / L * ((e.2 : ℝ) - m)) +
        Y / L * (((e'.2 : ℝ) - m) - ((e.2 : ℝ) - m)) := by ring
  rw [h6]
  obtain ⟨j1, j2⟩ := abs_le.1 h3
  obtain ⟨j3, j4⟩ := abs_le.1 h3'
  obtain ⟨j5, j6⟩ := abs_le.1 h5
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **A tube is calm,** up to a small probability. -/
theorem HeightsArePrices.exists_not_calm_le (H : HeightsArePrices K p) (hp : p ∈ Ioo 0 (K : ℝ))
    {θ v₀ B : ℝ} (hθ : 0 < θ) (hv₀ : 0 ≤ v₀) (hB : 1 ≤ B) :
    ∃ c h₁ : ℝ, 0 < c ∧ 0 < h₁ ∧ ∀ h : ℝ, h₁ ≤ h → ∀ (L : ℕ) (Y : ℤ), (L : ℝ) ≤ B * h →
      |(Y : ℝ) / L| ≤ v₀ → ∀ (z : ℤ) (m : ℕ),
        blockLaw.real {ω | ¬ Calm (K - p) p (typical (K - p) p) (tubeClocks z m L Y (θ * L))
          (h / 4) ω} ≤ Real.exp (-(c * h)) := by
  classical
  obtain ⟨D, hD⟩ : ∃ D, D = (2 * θ + v₀ + 1) * B := ⟨_, rfl⟩
  have hD1 : 1 ≤ D := by
    rw [hD]
    exact one_le_mul_of_one_le_of_one_le (by linarith) hB
  obtain ⟨c₁, h₁, hc₁, hh₁, h1⟩ := H.exists_price_near hp hD1 (by norm_num : (0 : ℝ) < 1 / 8)
  obtain ⟨c₂, h₂, hc₂, hh₂, h2⟩ := exists_rings_le (by norm_num : (0 : ℝ) < 1 / 16)
  obtain ⟨c, hc⟩ : ∃ c, c = min c₁ c₂ := ⟨_, rfl⟩
  have hc0 : 0 < c := by
    rw [hc]
    exact lt_min hc₁ hc₂
  obtain ⟨h₃, hh₃, h3⟩ := exists_mul_pow_le_exp (3 * ((B + 1) * (2 * θ * B + 1)) ^ 2)
    (half_pos hc0) 4
  refine ⟨c / 2, max h₁ (max h₂ (max h₃ 1)), half_pos hc0, lt_max_of_lt_left hh₁,
    fun h hh L Y hL hY z m ↦ ?_⟩
  obtain ⟨hh1, hh'⟩ := max_le_iff.1 hh
  obtain ⟨hh2, hh''⟩ := max_le_iff.1 hh'
  obtain ⟨hh3, hh4⟩ := max_le_iff.1 hh''
  have hh0 : 0 < h := zero_lt_one.trans_le hh4
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  obtain ⟨q, hq⟩ : ∃ q, q = Real.exp (-(c * h)) := ⟨_, rfl⟩
  have hq0 : 0 < q := by
    rw [hq]
    exact Real.exp_pos _
  have hq1 : Real.exp (-(c₁ * h)) ≤ q := by
    rw [hq, hc]
    exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) hh0.le))
  have hq2 : Real.exp (-(c₂ * h)) ≤ q := by
    rw [hq, hc]
    exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) hh0.le))
  obtain ⟨F, hF, hcard⟩ := exists_finset_tube z m L Y (d := θ * L) (by positivity)
  -- the event for two points
  obtain ⟨E, hE⟩ : ∃ E : (ℤ × ℕ) × (ℤ × ℕ) → Set Blocks, ∀ r, E r =
      if r.1 ∈ tubeClocks z m L Y (θ * L) ∧ r.2 ∈ tubeClocks z m L Y (θ * L) then
        ({ω | 1 / 16 * h ≤ ((ω r.1).1 : ℝ)} ∪ {ω | 1 / 16 * h ≤ ((ω r.2).1 : ℝ)}) ∪
          {ω | 1 / 8 * h ≤ |price (K - p) p univ ω (r.1.2 + 1) (r.2.2 - (r.1.2 + 1)) r.1.1 r.2.1 -
            typical (K - p) p (r.2.2 - (r.1.2 + 1)) (r.2.1 - r.1.1)|} else ∅ := ⟨_, fun _ ↦ rfl⟩
  have hE1 : ∀ r, blockLaw.real (E r) ≤ 3 * q := by
    intro r
    rw [hE]
    split_ifs with hr
    · have g1 := (h2 h hh2 r.1).trans hq2
      have g2 := (h2 h hh2 r.2).trans hq2
      have g3 : ((r.2.2 - (r.1.2 + 1) : ℕ) : ℝ) ≤ D * h := by
        have g4 : r.2.2 - (r.1.2 + 1) ≤ L := by
          have g5 := hr.1.1.1
          have g6 := hr.2.2
          omega
        have g5 : B * h ≤ D * h := by
          refine mul_le_mul_of_nonneg_right ?_ hh0.le
          rw [hD]
          exact le_mul_of_one_le_left hB0.le (by linarith)
        exact (Nat.cast_le.2 g4).trans (hL.trans g5)
      have g4 : |(r.2.1 : ℝ) - r.1.1| ≤ D * h := by
        have g5 := abs_sub_le_of_mem_tubeClocks hY hr.1 hr.2
        have g6 : (2 * θ + v₀) * L ≤ (2 * θ + v₀) * (B * h) :=
          mul_le_mul_of_nonneg_left hL (by positivity)
        have g7 : D * h = (2 * θ + v₀) * (B * h) + B * h := by
          rw [hD]
          ring
        have g8 := mul_pos hB0 hh0
        linarith
      have g5 := (h1 h hh1 (r.1.2 + 1) (r.2.2 - (r.1.2 + 1)) r.1.1 r.2.1 g3 g4).trans hq1
      refine (measureReal_union_le _ _).trans ?_
      have g6 := measureReal_union_le (μ := blockLaw) {ω | 1 / 16 * h ≤ ((ω r.1).1 : ℝ)}
        {ω | 1 / 16 * h ≤ ((ω r.2).1 : ℝ)}
      linarith
    · rw [measureReal_empty]
      linarith
  have hsub : {ω | ¬ Calm (K - p) p (typical (K - p) p) (tubeClocks z m L Y (θ * L)) (h / 4) ω} ⊆
      ⋃ r ∈ F ×ˢ F, E r := by
    intro ω hω
    by_contra hcon
    refine hω fun u v k₁ k₂ g1 g2 _ ↦ ?_
    have g3 : ω ∉ E ((u, k₁), (v, k₂)) := fun g4 ↦ hcon (mem_iUnion₂.2
      ⟨_, Finset.mem_product.2 ⟨(hF _).2 g1.1, (hF _).2 g2.1⟩, g4⟩)
    rw [hE, if_pos ⟨g1, g2⟩] at g3
    have g4 : ((ω (u, k₁)).1 : ℝ) < 1 / 16 * h := not_le.1 fun g5 ↦ g3 (Or.inl (Or.inl g5))
    have g5 : ((ω (v, k₂)).1 : ℝ) < 1 / 16 * h := not_le.1 fun g6 ↦ g3 (Or.inl (Or.inr g6))
    have g6 : |price (K - p) p univ ω (k₁ + 1) (k₂ - (k₁ + 1)) u v -
        typical (K - p) p (k₂ - (k₁ + 1)) (v - u)| < 1 / 8 * h :=
      not_le.1 fun g7 ↦ g3 (Or.inr g7)
    have g7 := (abs_lt.1 g6).2
    linarith
  have hFh : (F.card : ℝ) ≤ (B + 1) * (2 * θ * B + 1) * h ^ 2 := by
    refine hcard.trans ?_
    have g1 : (L : ℝ) + 1 ≤ (B + 1) * h := by linarith
    have g2 : 2 * (θ * L) + 1 ≤ (2 * θ * B + 1) * h := by
      have g3 : θ * L ≤ θ * (B * h) := mul_le_mul_of_nonneg_left hL hθ.le
      linarith
    calc ((L : ℝ) + 1) * (2 * (θ * L) + 1) ≤ (B + 1) * h * ((2 * θ * B + 1) * h) :=
          mul_le_mul g1 g2 (by positivity) (by positivity)
      _ = (B + 1) * (2 * θ * B + 1) * h ^ 2 := by ring
  calc blockLaw.real {ω | ¬ Calm (K - p) p (typical (K - p) p) (tubeClocks z m L Y (θ * L))
        (h / 4) ω} ≤ blockLaw.real (⋃ r ∈ F ×ˢ F, E r) := measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ r ∈ F ×ˢ F, blockLaw.real (E r) := measureReal_biUnion_finset_le _ _
    _ ≤ (F ×ˢ F).card • (3 * q) := Finset.sum_le_card_nsmul _ _ _ fun r _ ↦ hE1 r
    _ = 3 * q * (F.card : ℝ) ^ 2 := by
      rw [Finset.card_product, nsmul_eq_mul, Nat.cast_mul]
      ring
    _ ≤ 3 * q * ((B + 1) * (2 * θ * B + 1) * h ^ 2) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hFh 2) (by linarith)
    _ = 3 * ((B + 1) * (2 * θ * B + 1)) ^ 2 * h ^ 4 * q := by ring
    _ ≤ Real.exp (c / 2 * h) * q := mul_le_mul_of_nonneg_right (h3 h hh3) hq0.le
    _ = Real.exp (-(c / 2 * h)) := by
      rw [hq, ← Real.exp_add]
      congr 1
      ring

/-! ### Two savings, given the clocks outside -/

/-- If an event has probability at most `P * Q`, then with new clocks in a region it has probability
more than `P`, given the clocks outside the region, with probability at most `Q`. -/
theorem blockLaw_given_le (H : Set (ℤ × ℕ)) {F : Set Blocks} {P Q : ℝ} (hP : 0 < P)
    (h : blockLaw F ≤ ENNReal.ofReal (P * Q)) :
    blockLaw {ω | ¬ blockLaw {ω' | renewOn H ω ω' ∈ F} ≤ ENNReal.ofReal P} ≤ ENNReal.ofReal Q := by
  have h1 := mul_blockLaw_le_of_renew H (g := ENNReal.ofReal P) (F' := F)
    (F := {ω | ¬ blockLaw {ω' | renewOn H ω ω' ∈ F} ≤ ENNReal.ofReal P}) fun ω hω ↦ (not_le.1 hω).le
  have h2 := h1.trans h
  rw [ENNReal.ofReal_mul hP.le] at h2
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hP).ne' ENNReal.ofReal_ne_top).1 h2

/-! ### Good slabs -/

/-- **Bad slabs are rare.** -/
theorem HeightsArePrices.exists_bad_slab_le (H : HeightsArePrices K p) (hp : p ∈ Ioo 0 (K : ℝ))
    {M x β θ h₀ v₀ A : ℝ} {V : Set ℝ} (hS : Serves (K - p) p M x β θ h₀ V) (hM : 0 < M)
    (hx : 0 < x) (hβ : 0 < β) (hθ : 0 < θ) (hV : ∀ v ∈ V, |v| ≤ v₀) (hv₀ : 0 ≤ v₀) (hA : 1 ≤ A) :
    ∃ c h₁ : ℝ, 0 < c ∧ 0 < h₁ ∧ ∀ h : ℝ, h₁ ≤ h → ∀ (L T : ℕ) (Y : ℤ), L = ⌈M * h / x⌉₊ →
      (Y : ℝ) / L ∈ V → L ≤ T → (T : ℝ) ≤ A * h → ∀ (u d : ℤ) (t : ℕ), |(d : ℝ)| ≤ A * h →
        blockLaw {ω | ¬ GoodSlab (K - p) p (typical (K - p) p) (tubeClocks u t L Y (θ * L)) t T L
          u Y d (h / 4) ((M - 4) * h) (11 / 5 * (M * h))
            (ENNReal.ofReal (Real.exp (-(3 / 2 * (β * h))))) ω} ≤
              ENNReal.ofReal (Real.exp (-(c * h))) := by
  have ha : 0 ≤ (K : ℝ) - p := (sub_pos.2 hp.2).le
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  have hD : 1 ≤ (1 + v₀) * A := one_le_mul_of_one_le_of_one_le (by linarith) hA
  obtain ⟨c₁, h₁, hc₁, hh₁, h1⟩ := H.exists_price_near hp hD (by norm_num : (0 : ℝ) < 1 / 4)
  obtain ⟨c₂, h₂, hc₂, hh₂, h2⟩ := H.exists_not_calm_le hp hθ hv₀ hA
  obtain ⟨h₃, -, h3⟩ := hS.exists_two_le ha hp.1.le hM hx hβ hθ hV
  obtain ⟨c, hc⟩ : ∃ c, c = min c₁ (min c₂ (β / 5)) := ⟨_, rfl⟩
  have hc0 : 0 < c := by
    rw [hc]
    exact lt_min hc₁ (lt_min hc₂ (by positivity))
  refine ⟨c / 2, max h₁ (max h₂ (max h₃ (6 / c))), half_pos hc0, lt_max_of_lt_left hh₁,
    fun h hh L T Y hL hY hLT hT u d t hd ↦ ?_⟩
  obtain ⟨hh1, hh'⟩ := max_le_iff.1 hh
  obtain ⟨hh2, hh''⟩ := max_le_iff.1 hh'
  obtain ⟨hh3, hh4⟩ := max_le_iff.1 hh''
  have hh0 : 0 < h := hh₁.trans_le hh1
  obtain ⟨q, hq⟩ : ∃ q, q = Real.exp (-(c * h)) := ⟨_, rfl⟩
  have hqc : ∀ c' : ℝ, c ≤ c' → Real.exp (-(c' * h)) ≤ q := fun c' hc' ↦ by
    rw [hq]
    exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hc' hh0.le))
  have hc1 : c ≤ c₁ := by
    rw [hc]
    exact min_le_left _ _
  have hc2 : c ≤ c₂ := by
    rw [hc]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hc3 : c ≤ β / 5 := by
    rw [hc]
    exact (min_le_right _ _).trans (min_le_right _ _)
  have hAh : 0 < A * h := mul_pos hA0 hh0
  have hv₀h : 0 ≤ v₀ * (A * h) := mul_nonneg hv₀ hAh.le
  have hLA : (L : ℝ) ≤ A * h := (Nat.cast_le.2 hLT).trans hT
  have hDh : (1 + v₀) * A * h = A * h + v₀ * (A * h) := by ring
  -- the two prices
  obtain ⟨E₁, hE₁⟩ : ∃ E₁ : Set Blocks, E₁ = {ω | 1 / 4 * h ≤
      |price (K - p) p univ ω t T u (u + d) - typical (K - p) p T (u + d - u)|} := ⟨_, rfl⟩
  have b1 : blockLaw.real E₁ ≤ q := by
    rw [hE₁]
    refine (h1 h hh1 t T u (u + d) (by linarith) ?_).trans (hqc _ hc1)
    rw [Int.cast_add, add_sub_cancel_left]
    linarith
  obtain ⟨E₂, hE₂⟩ : ∃ E₂ : Set Blocks, E₂ = {ω | 1 / 4 * h ≤
      |price (K - p) p univ ω (t + L) (T - L) (u + Y) (u + d) -
        typical (K - p) p (T - L) (u + d - (u + Y))|} := ⟨_, rfl⟩
  have b2 : blockLaw.real E₂ ≤ q := by
    rw [hE₂]
    refine (h1 h hh1 (t + L) (T - L) (u + Y) (u + d) ?_ ?_).trans (hqc _ hc1)
    · have g1 : ((T - L : ℕ) : ℝ) ≤ T := Nat.cast_le.2 (Nat.sub_le T L)
      linarith
    · have g1 : |(Y : ℝ)| ≤ v₀ * (A * h) := by
        rcases Nat.eq_zero_or_pos L with g2 | g2
        · exfalso
          have g3 : 0 < M * h / x := by positivity
          rw [g2] at hL
          exact absurd (Nat.ceil_pos.2 g3) (by omega)
        · have g3 : (0 : ℝ) < L := Nat.cast_pos.2 g2
          have g4 := hV _ hY
          rw [abs_div, abs_of_pos g3, div_le_iff₀ g3] at g4
          exact g4.trans (mul_le_mul_of_nonneg_left hLA hv₀)
      have g2 : ((u + d : ℤ) : ℝ) - ((u + Y : ℤ) : ℝ) = d - Y := by
        rw [Int.cast_add, Int.cast_add]
        ring
      rw [g2, hDh]
      exact (abs_sub _ _).trans (add_le_add hd g1)
  -- the tube
  obtain ⟨E₃, hE₃⟩ : ∃ E₃ : Set Blocks, E₃ = {ω | ¬ Calm (K - p) p (typical (K - p) p)
      (tubeClocks u t L Y (θ * L)) (h / 4) ω} := ⟨_, rfl⟩
  have b3 : blockLaw.real E₃ ≤ q := by
    rw [hE₃]
    exact (h2 h hh2 L Y hLA (hV _ hY) u t).trans (hqc _ hc2)
  obtain ⟨S, hSS⟩ : ∃ S : Set Blocks, S = TwoSavings (K - p) p (typical (K - p) p)
      (tubeClocks u t L Y (θ * L)) t L ((M - 4) * h) (11 / 5 * (M * h)) := ⟨_, rfl⟩
  obtain ⟨E₄, hE₄⟩ : ∃ E₄ : Set Blocks, E₄ = {ω | ¬ blockLaw {ω' |
      renewOn (tubeClocks u t L Y (θ * L)) ω ω' ∈ S} ≤
        ENNReal.ofReal (Real.exp (-(3 / 2 * (β * h))))} := ⟨_, rfl⟩
  have b4 : blockLaw.real E₄ ≤ q := by
    refine le_trans ?_ (hqc _ hc3)
    rw [hE₄]
    refine ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le (blockLaw_given_le _
      (Real.exp_pos _) ?_)
    have g1 : Real.exp (-(3 / 2 * (β * h))) * Real.exp (-(β / 5 * h)) =
        Real.exp (-(17 / 10 * (β * h))) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [g1, ← ofReal_measureReal (measure_ne_top _ _)]
    refine ENNReal.ofReal_le_ofReal ((measureReal_mono ?_ (measure_ne_top _ _)).trans
      (h3 h hh3 L Y hL hY u t))
    rw [hSS]
    rintro ω (⟨q₁, q₂, -, -, g2, g3, g4⟩ | ⟨q₁, -, g2⟩)
    · exact Or.inl ⟨q₁, q₂, g2, g3, g4⟩
    · exact Or.inr ⟨q₁, g2⟩
  -- a slab that is not good has one of the four faults
  have hsub : {ω | ¬ GoodSlab (K - p) p (typical (K - p) p) (tubeClocks u t L Y (θ * L)) t T L
      u Y d (h / 4) ((M - 4) * h) (11 / 5 * (M * h))
        (ENNReal.ofReal (Real.exp (-(3 / 2 * (β * h))))) ω} ⊆ (E₁ ∪ E₂) ∪ (E₃ ∪ E₄) := by
    intro ω hω
    by_contra hcon
    rw [mem_union, mem_union, mem_union, not_or, not_or, not_or] at hcon
    obtain ⟨⟨g1, g2⟩, g3, g4⟩ := hcon
    rw [hE₁, mem_setOf_eq, not_le, add_sub_cancel_left] at g1
    rw [hE₂, mem_setOf_eq, not_le, add_sub_add_left_eq_sub] at g2
    rw [hE₃, mem_setOf_eq, not_not] at g3
    rw [hE₄, mem_setOf_eq, not_not, hSS] at g4
    have g5 := (abs_lt.1 g1).1
    have g6 := (abs_lt.1 g2).2
    exact hω ⟨by linarith, by linarith, g3, g4⟩
  rw [← ofReal_measureReal (measure_ne_top _ _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have u1 := measureReal_union_le (μ := blockLaw) (E₁ ∪ E₂) (E₃ ∪ E₄)
  have u2 := measureReal_union_le (μ := blockLaw) E₁ E₂
  have u3 := measureReal_union_le (μ := blockLaw) E₃ E₄
  have h5 : 4 ≤ Real.exp (c / 2 * h) := by
    have g1 := (div_le_iff₀ hc0).1 hh4
    have g2 := Real.add_one_le_exp (c / 2 * h)
    linarith
  have hq0 : 0 < q := by
    rw [hq]
    exact Real.exp_pos _
  calc blockLaw.real {ω | ¬ GoodSlab (K - p) p (typical (K - p) p) (tubeClocks u t L Y (θ * L))
        t T L u Y d (h / 4) ((M - 4) * h) (11 / 5 * (M * h))
          (ENNReal.ofReal (Real.exp (-(3 / 2 * (β * h))))) ω} ≤
        blockLaw.real ((E₁ ∪ E₂) ∪ (E₃ ∪ E₄)) := measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ 4 * q := by linarith
    _ ≤ Real.exp (c / 2 * h) * q := mul_le_mul_of_nonneg_right h5 hq0.le
    _ = Real.exp (-(c / 2 * h)) := by
      rw [hq, ← Real.exp_add]
      congr 1
      ring

end KExclusionFlux.KExclusion.Price
