/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Price.Place
public import KExclusionFlux.KExclusion.Price.Rare

/-!
# A best way passes a good slab

Take a place `z` at the time `k`, and cut the time after `k` into `I` slabs of the length `T`, about
`A₀ * h`.  `HasGoodSlab` says that a best way from `(z, k)` to the flat end crosses some good slab,
in a direction with a small gap.

`HeightsArePrices.exists_good_slab_le`: this fails with probability at most

`C / (I * T) ^ m + exp (-c * h * I)`,

for every power `m`.  The first term comes from the hypothesis that best ways are cheap from the
start.  The second one comes from `blockLaw_no_good_step_le`: a cheap way takes a direction with a
large gap only in some of the slabs, and in each of the others the slab is bad with probability at
most `exp (-c * h)`.

This is the step "A good piece" in Section 4 of the page
`k-exclusion-is-rough-at-every-density-proof` of this repository, with slabs of one length and one
direction for the tube.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace KExclusionFlux.KExclusion.Price

/-- A best way from `(z, k)` to the flat end crosses a good slab.  The slab begins at the time
`k + i * T`.  The way is at the place `u` then, and goes from there to `u + d`. -/
def HasGoodSlab (K p M θ h : ℝ) (P : ℝ≥0∞) (L T : ℕ) (Y : ℤ) (o R₀ S : ℝ) (k I N : ℕ) (z : ℤ)
    (ω : Blocks) : Prop :=
  ∃ i < I, ∃ u d : ℤ, |(u : ℝ) - z| ≤ S ∧ |(d : ℝ)| ≤ R₀ ∧ gap (speed K) K p (d / T) ≤ o ∧
    GoodSlab (K - p) p (typical (K - p) p) (tubeClocks u (k + i * T) L Y (θ * L)) (k + i * T) T L
      u Y d (h / 4) ((M - 4) * h) (11 / 5 * (M * h)) P ω ∧
    price (K - p) p univ ω k (i * T) z u + (price (K - p) p univ ω (k + i * T) T u (u + d) +
      flat K p ω (k + i * T + T) (N - (k + i * T + T)) (u + d)) ≤ flat K p ω k (N - k) z

theorem mem_tubeClocks_time {z : ℤ} {m L : ℕ} {Y : ℤ} {w : ℝ} :
    ∀ e ∈ tubeClocks z m L Y w, m ≤ e.2 ∧ e.2 < m + L :=
  fun _ he ↦ ⟨he.1.1, he.2⟩

/-- Whether there is a good slab depends only on the clocks after `k`. -/
theorem HasGoodSlab.congr {K p M θ h : ℝ} {P : ℝ≥0∞} {L T : ℕ} {Y : ℤ} {o R₀ S : ℝ} {k I N : ℕ}
    {z : ℤ} {ω ω' : Blocks} (hLT : L ≤ T) (h1 : ∀ e : ℤ × ℕ, k ≤ e.2 → ω e = ω' e)
    (h2 : HasGoodSlab K p M θ h P L T Y o R₀ S k I N z ω) :
    HasGoodSlab K p M θ h P L T Y o R₀ S k I N z ω' := by
  obtain ⟨i, hi, u, d, g1, g2, g3, g4, g5⟩ := h2
  have h3 : ∀ {t : ℕ}, k ≤ t → ∀ e : ℤ × ℕ, t ≤ e.2 → ω e = ω' e :=
    fun ht e he ↦ h1 e (ht.trans he)
  have h4 : k ≤ k + i * T := Nat.le_add_right _ _
  refine ⟨i, hi, u, d, g1, g2, g3, g4.congr hLT mem_tubeClocks_time fun e he _ ↦ h3 h4 e he, ?_⟩
  rwa [price_congr_late (K - p) p z u h1, price_congr_late (K - p) p u (u + d) (h3 h4),
    flat_congr K p _ (u + d) (h3 (h4.trans (Nat.le_add_right _ T))), flat_congr K p _ z h1] at g5

variable {K : ℕ} {p : ℝ}

/-- **A best way passes a good slab.** -/
theorem HeightsArePrices.exists_good_slab_le (H : HeightsArePrices K p) (hp : p ∈ Ioo 0 (K : ℝ))
    (hcheap : ∀ e : ℝ, 0 < e → ∀ m : ℕ, ∃ C : ℝ, ∀ R : ℕ, 1 ≤ R → ∀ (k n : ℕ) (x : ℤ),
      blockLaw.real {ω | ∃ y : ℤ, (speed K p + 2 * e) * R ≤ price (K - p) p univ ω k R x y ∧
        price (K - p) p univ ω k R x y + flat K p ω (k + R) n y ≤
          flat K p ω k (R + n) x + e * R} ≤ C / (R : ℝ) ^ m)
    {M x β θ h₀ v₀ o A₀ : ℝ} {V : Set ℝ} (hS : Serves (K - p) p M x β θ h₀ V) (hM : 0 < M)
    (hx : 0 < x) (hβ : 0 < β) (hθ : 0 < θ) (hV : ∀ v ∈ V, |v| ≤ v₀) (hv₀ : 0 ≤ v₀) (ho : 0 < o)
    (ho1 : o ≤ 1) (hA₀ : M / x + 1 ≤ A₀) (hoA : 1 ≤ A₀ * o) :
    ∃ A B c h₁ : ℝ, 1 ≤ A ∧ 0 < B ∧ 0 < c ∧ 1 ≤ h₁ ∧ ∀ m : ℕ, ∃ C : ℝ, ∀ h : ℝ, h₁ ≤ h →
      ∀ (L T : ℕ) (Y : ℤ), L = ⌈M * h / x⌉₊ → (Y : ℝ) / L ∈ V → T = ⌈A₀ * h⌉₊ →
        ∀ (k I N : ℕ) (z : ℤ), 1 ≤ I → k + I * T ≤ N →
          blockLaw {ω | ¬ HasGoodSlab K p M θ h (ENNReal.ofReal (Real.exp (-(3 / 2 * (β * h)))))
            L T Y o (A * h) (B * (I * T : ℕ)) k I N z ω} ≤
              ENNReal.ofReal (C / ((I * T : ℕ) : ℝ) ^ m) +
                ENNReal.ofReal (Real.exp (-(c * h * I))) := by
  have hp0 : 0 ≤ p := hp.1.le
  have hpK : p ≤ K := hp.2.le
  have ha : 0 < (K : ℝ) - p := sub_pos.2 hp.2
  obtain ⟨w, hw⟩ : ∃ w, w = speed K p := ⟨_, rfl⟩
  have hw0 : 0 ≤ w := by
    rw [hw]
    exact speed_nonneg hp0 hpK
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = min ((K : ℝ) - p) p := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by
    rw [hκ]
    exact lt_min ha hp.1
  have hκa : κ ≤ K - p := by
    rw [hκ]
    exact min_le_left _ _
  have hκb : κ ≤ p := by
    rw [hκ]
    exact min_le_right _ _
  have hMx : 0 < M / x := div_pos hM hx
  have hA₀1 : 1 ≤ A₀ := by linarith
  -- how far a step can go
  obtain ⟨A, hA⟩ : ∃ A, A = max (A₀ + 1) (2 * ((w + 1) * (A₀ + 1) + 1) / κ) := ⟨_, rfl⟩
  have hA1 : A₀ + 1 ≤ A := by
    rw [hA]
    exact le_max_left _ _
  have hA2 : 2 * ((w + 1) * (A₀ + 1) + 1) ≤ A * κ := by
    rw [← div_le_iff₀ hκ0, hA]
    exact le_max_right _ _
  have hA3 : 1 ≤ A := by linarith
  have hA0 : 0 < A := by linarith
  -- bad slabs are rare
  obtain ⟨c₁, h₁, hc₁, hh₁, hbad⟩ := H.exists_bad_slab_le hp hS hM hx hβ hθ hV hv₀ hA3
  -- the tilt
  have hwA : 0 < (w + 1) * (A₀ + 1) := by positivity
  obtain ⟨s, hs⟩ : ∃ s, s = c₁ / (2 * ((w + 1) * (A₀ + 1))) := ⟨_, rfl⟩
  have hs0 : 0 < s := by
    rw [hs]
    positivity
  have hs1 : s * ((w + 1) * (A₀ + 1)) = c₁ / 2 := by
    rw [hs, ← div_div, div_mul_cancel₀ _ hwA.ne']
  obtain ⟨C₂, hC₂, hfar⟩ := exists_tsum_far_le (mul_pos hs0 hκ0)
  obtain ⟨c₃, hc₃⟩ : ∃ c₃, c₃ = min (s / 4) (c₁ / 2) := ⟨_, rfl⟩
  have hc₃0 : 0 < c₃ := by
    rw [hc₃]
    exact lt_min (by positivity) (by positivity)
  have hc₃1 : c₃ ≤ s / 4 := by
    rw [hc₃]
    exact min_le_left _ _
  have hc₃2 : c₃ ≤ c₁ / 2 := by
    rw [hc₃]
    exact min_le_right _ _
  obtain ⟨h₂, -, hexp⟩ := exists_mul_pow_le_exp (2 * (2 * A + 1) + C₂) (half_pos hc₃0) 1
  refine ⟨A, (w + 1) / κ, c₃ / 2, max 1 (max h₁ h₂), hA3, by positivity, half_pos hc₃0,
    le_max_left _ _, fun m ↦ ?_⟩
  obtain ⟨C, hC⟩ := hcheap (o / 8) (by positivity) m
  refine ⟨C, fun h hh L T Y hL hY hT k I N z hI hN ↦ ?_⟩
  obtain ⟨hh1, hh'⟩ := max_le_iff.1 hh
  obtain ⟨hh2, hh3⟩ := max_le_iff.1 hh'
  have hh0 : 0 < h := zero_lt_one.trans_le hh1
  -- the lengths
  have hT1 : A₀ * h ≤ T := by
    rw [hT]
    exact Nat.le_ceil _
  have hT2 : (T : ℝ) ≤ (A₀ + 1) * h := by
    have g1 : (T : ℝ) < A₀ * h + 1 := by
      rw [hT]
      exact Nat.ceil_lt_add_one (by positivity)
    linarith
  have hT0 : (0 : ℝ) < T := (by positivity : (0 : ℝ) < A₀ * h).trans_le hT1
  have hTn : 1 ≤ T := Nat.cast_pos.1 hT0
  have hLT : L ≤ T := by
    have g1 : (L : ℝ) < M * h / x + 1 := by
      rw [hL]
      exact Nat.ceil_lt_add_one (by positivity)
    have g2 : (M / x + 1) * h ≤ A₀ * h := mul_le_mul_of_nonneg_right hA₀ hh0.le
    have g3 : (M / x + 1) * h = M * h / x + h := by ring
    exact Nat.cast_le.1 (by linarith : (L : ℝ) ≤ T)
  have hTA : (T : ℝ) ≤ A * h := hT2.trans (mul_le_mul_of_nonneg_right hA1 hh0.le)
  have hR₀ : 0 ≤ A * h := by positivity
  obtain ⟨P, hP⟩ : ∃ P, P = ENNReal.ofReal (Real.exp (-(3 / 2 * (β * h)))) := ⟨_, rfl⟩
  rw [← hP]
  -- the good events
  obtain ⟨G, hG⟩ : ∃ G : ℕ → ℤ → ℤ → Set Blocks, ∀ i u d, G i u d = {ω | GoodSlab (K - p) p
      (typical (K - p) p) (tubeClocks u (k + i * T) L Y (θ * L)) (k + i * T) T L u Y d (h / 4)
        ((M - 4) * h) (11 / 5 * (M * h)) P ω} := ⟨_, fun _ _ _ ↦ rfl⟩
  have hstep := blockLaw_no_good_step_le (a := K - p) (b := p) (κ := κ) (t := k) (T := T)
    (R₀ := A * h) (q := (w + o / 2) * T) (q₁ := Real.exp (-(c₁ * h))) (θ := s) (C := C₂) (G := G)
    (near := fun d ↦ gap (speed K) K p (d / T) ≤ o) ha.le hp0 hκ0 hκa hκb hR₀ hs0
    (Real.exp_pos _).le hC₂
    (fun i u d ω ω' g1 g2 ↦ by
      rw [hG] at g2 ⊢
      refine GoodSlab.congr hLT mem_tubeClocks_time (fun e g3 g4 ↦ g1 e g3 ?_) g2
      rwa [Nat.succ_mul, ← Nat.add_assoc])
    (fun i u d hd ↦ by
      rw [hG]
      have g1 := hbad h hh2 L T Y hL hY hLT hTA u d (k + i * T) hd
      rw [← hP] at g1
      exact g1)
    (fun i u d _ hd ω hω ↦ by
      rw [hG] at hω
      have g1 := GoodSlab.lower hω
      have g2 : o < gap (speed K) K p (d / T) := not_le.1 hd
      rw [H.typical_eq hp hTn d, ← hw] at g1
      have g3 : o * T ≤ gap (speed K) K p (d / T) * T := mul_le_mul_of_nonneg_right g2.le hT0.le
      have g4 : h ≤ o * T := by
        have g5 : 1 * h ≤ A₀ * o * h := mul_le_mul_of_nonneg_right hoA hh0.le
        have g6 : o * (A₀ * h) ≤ o * T := mul_le_mul_of_nonneg_left hT1 ho.le
        linarith
      linarith)
    (hfar (A * h) hR₀) I z ((w + o / 4) * (I * T : ℕ))
  -- a best way that is cheap from the start passes a good slab, or it is one of these ways
  have hsub : {ω | ¬ HasGoodSlab K p M θ h P L T Y o (A * h) ((w + 1) / κ * (I * T : ℕ))
      k I N z ω} ⊆
      {ω | ∃ y : ℤ, (speed K p + 2 * (o / 8)) * (I * T : ℕ) ≤
          price (K - p) p univ ω k (I * T) z y ∧ price (K - p) p univ ω k (I * T) z y +
            flat K p ω (k + I * T) (N - (k + I * T)) y ≤
              flat K p ω k (I * T + (N - (k + I * T))) z + o / 8 * (I * T : ℕ)} ∪
        {ω | ∃ y : ℕ → ℤ, y 0 = z ∧ ∑ i ∈ Finset.range I, price (K - p) p univ ω (k + i * T) T
          (y i) (y (i + 1)) ≤ (w + o / 4) * (I * T : ℕ) ∧
            ∀ i < I, ¬ (|((y (i + 1) - y i : ℤ) : ℝ)| ≤ A * h ∧
              gap (speed K) K p (((y (i + 1) - y i : ℤ) : ℝ) / T) ≤ o ∧
                ω ∈ G i (y i) (y (i + 1) - y i))} := by
    intro ω hω
    obtain ⟨y, hy0, hy⟩ := exists_best_places hp.1 hp.2 ω hN z
    have hR0 : (0 : ℝ) ≤ (I * T : ℕ) := Nat.cast_nonneg _
    have g1 := hy I le_rfl
    have g2 := price_le_sum_slabs ha.le hp0 ω k T y I
    rw [hy0] at g2
    rcases le_or_gt (∑ i ∈ Finset.range I, price (K - p) p univ ω (k + i * T) T (y i) (y (i + 1)))
      ((w + o / 4) * (I * T : ℕ)) with hc | hc
    · refine Or.inr ⟨y, hy0, hc, fun i hi hgood ↦ hω ⟨i, hi, y i, y (i + 1) - y i, ?_, hgood.1,
        hgood.2.1, ?_, ?_⟩⟩
      · have g3 := (min_mul_le_toll (K - p) p (y 0) (y i)).trans
          (toll_le_price ha.le hp0 mem_all ω k (i * T) (y 0) (y i))
        have g4 := price_le_sum_slabs ha.le hp0 ω k T y i
        have g5 : ∑ j ∈ Finset.range i, price (K - p) p univ ω (k + j * T) T (y j) (y (j + 1)) ≤
            ∑ j ∈ Finset.range I, price (K - p) p univ ω (k + j * T) T (y j) (y (j + 1)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hi.le)
            fun j _ _ ↦ price_nonneg _ _ _ _ _ _ _ _
        have g6 : (w + o / 4) * (I * T : ℕ) ≤ (w + 1) * (I * T : ℕ) :=
          mul_le_mul_of_nonneg_right (by linarith) hR0
        rw [← hκ, hy0] at g3
        rw [hy0] at g4
        have g7 : κ * |((y i : ℤ) : ℝ) - z| ≤ (w + 1) * (I * T : ℕ) := by linarith
        rw [div_mul_eq_mul_div, le_div_iff₀ hκ0]
        linarith
      · have g3 := hgood.2.2
        rw [hG] at g3
        exact g3
      · have g3 := hy (i + 1) hi
        have g4 := price_le_sum_slabs ha.le hp0 ω k T y i
        have g5 : k + (i + 1) * T = k + i * T + T := by
          rw [Nat.succ_mul, Nat.add_assoc]
        rw [Finset.sum_range_succ, g5] at g3
        rw [hy0] at g4
        rw [add_sub_cancel]
        linarith
    · have g3 := flat_le_via hp.1 hp.2 ω (Nat.le_add_right k (I * T)) hN z (y I)
      rw [Nat.add_sub_cancel_left] at g3
      have g4 : I * T + (N - (k + I * T)) = N - k := by omega
      have g5 : 0 ≤ o / 8 * (I * T : ℕ) := mul_nonneg (by positivity) hR0
      refine Or.inl ⟨y I, ?_, ?_⟩
      · rw [← hw]
        have g6 : (w + 2 * (o / 8)) * ((I * T : ℕ) : ℝ) = (w + o / 4) * (I * T : ℕ) := by ring
        rw [g6]
        linarith
      · rw [g4]
        linarith
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add ?_ (hstep.trans ?_)))
  · refine (ofReal_measureReal (measure_ne_top _ _)).symm.le.trans (ENNReal.ofReal_le_ofReal ?_)
    exact hC (I * T) (Nat.mul_pos hI hTn) k (N - (k + I * T)) z
  -- the bound for the ways without a good step
  · have hbase : 0 ≤ (2 * (A * h) + 1) * (Real.exp (-(s * ((w + o / 2) * T))) +
        Real.exp (-(c₁ * h))) + C₂ * Real.exp (-(s * κ / 2 * (A * h))) := by positivity
    rw [← ENNReal.ofReal_pow hbase, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (s * ((w + o / 4) * T)) := ⟨_, rfl⟩
    have hE0 : 0 < E := by
      rw [hE]
      exact Real.exp_pos _
    have e1 : Real.exp (s * ((w + o / 4) * (I * T : ℕ))) = E ^ I := by
      rw [hE, ← Real.exp_nat_mul, Nat.cast_mul]
      congr 1
      ring
    have e2 : Real.exp (-(c₃ / 2 * h * I)) = Real.exp (-(c₃ / 2 * h)) ^ I := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [e1, e2, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ I
    obtain ⟨q, hq⟩ : ∃ q, q = Real.exp (-(c₃ * h)) := ⟨_, rfl⟩
    have hq0 : 0 < q := by
      rw [hq]
      exact Real.exp_pos _
    have hc₃h1 : c₃ * h ≤ s / 4 * h := mul_le_mul_of_nonneg_right hc₃1 hh0.le
    have hc₃h2 : c₃ * h ≤ c₁ / 2 * h := mul_le_mul_of_nonneg_right hc₃2 hh0.le
    have hsT : s * ((w + o / 4) * T) ≤ c₁ / 2 * h := by
      have g1 : (w + o / 4) * T ≤ (w + 1) * ((A₀ + 1) * h) :=
        mul_le_mul (by linarith) hT2 hT0.le (by linarith)
      have g2 := mul_le_mul_of_nonneg_left g1 hs0.le
      have g3 : s * ((w + 1) * ((A₀ + 1) * h)) = s * ((w + 1) * (A₀ + 1)) * h := by ring
      rwa [g3, hs1] at g2
    -- dear steps
    have f1 : E * Real.exp (-(s * ((w + o / 2) * T))) ≤ q := by
      rw [hE, hq, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have g1 : 1 * h ≤ A₀ * o * h := mul_le_mul_of_nonneg_right hoA hh0.le
      have g2 : o * (A₀ * h) ≤ o * T := mul_le_mul_of_nonneg_left hT1 ho.le
      have g3 : s * h ≤ s * (o * T) := mul_le_mul_of_nonneg_left (by linarith) hs0.le
      linarith
    -- bad slabs
    have f2 : E * Real.exp (-(c₁ * h)) ≤ q := by
      rw [hE, hq, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    -- long steps
    have f3 : E * Real.exp (-(s * κ / 2 * (A * h))) ≤ q := by
      rw [hE, hq, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have g1 : s * h * (2 * ((w + 1) * (A₀ + 1) + 1)) ≤ s * h * (A * κ) :=
        mul_le_mul_of_nonneg_left hA2 (by positivity)
      have g2 : s * h * (2 * ((w + 1) * (A₀ + 1) + 1)) =
          2 * (s * ((w + 1) * (A₀ + 1)) * h) + 2 * (s * h) := by ring
      rw [g2, hs1] at g1
      have g3 := mul_pos hs0 hh0
      linarith
    calc E * ((2 * (A * h) + 1) * (Real.exp (-(s * ((w + o / 2) * T))) + Real.exp (-(c₁ * h))) +
          C₂ * Real.exp (-(s * κ / 2 * (A * h)))) =
        (2 * (A * h) + 1) * (E * Real.exp (-(s * ((w + o / 2) * T))) + E * Real.exp (-(c₁ * h))) +
          C₂ * (E * Real.exp (-(s * κ / 2 * (A * h)))) := by ring
      _ ≤ (2 * (A * h) + 1) * (q + q) + C₂ * q :=
        add_le_add (mul_le_mul_of_nonneg_left (add_le_add f1 f2) (by positivity))
          (mul_le_mul_of_nonneg_left f3 hC₂)
      _ ≤ (2 * (2 * A + 1) + C₂) * h ^ 1 * q := by
        have g1 : 2 * (A * h) + 1 ≤ (2 * A + 1) * h := by linarith
        have g2 : (2 * (A * h) + 1) * (q + q) ≤ (2 * A + 1) * h * (q + q) :=
          mul_le_mul_of_nonneg_right g1 (by linarith)
        have g3 : C₂ * q ≤ C₂ * h * q :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC₂ hh1) hq0.le
        linarith
      _ ≤ Real.exp (c₃ / 2 * h) * q := mul_le_mul_of_nonneg_right (hexp h hh3) hq0.le
      _ = Real.exp (-(c₃ / 2 * h)) := by
        rw [hq, ← Real.exp_add]
        congr 1
        ring

end KExclusionFlux.KExclusion.Price
