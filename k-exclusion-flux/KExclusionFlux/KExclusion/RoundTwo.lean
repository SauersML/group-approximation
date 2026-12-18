/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Activity
public import KExclusionFlux.KExclusion.Choice
public import KExclusionFlux.KExclusion.RoundOne

/-!
# Second round: the speed is bent on every interval

Suppose that the speed is hardly bent anywhere on an interval inside `[0, K]`, up to `1 / x ^ 60`.
By the first round the heights at the time `x ^ 60` have a variance of at most `C * x ^ 32`.  Here
it is shown that for one slope and one place the variance is at least `c * x ^ 33`.  This is a
contradiction, as soon as `x` is larger than a constant divided by the power 78 of the length of the
interval (`exists_curved`).  So the speed is not straight on any interval (`not_straight`).

*Proof.*  The mean rise minus the speed times the time lies between `0` and `C * x ^ 31`
(`mul_speed_le`, `exists_lineMean_le`).  So there is a slope in the interval where this difference
is hardly bent, if one compares with slopes at the distance `lam = 1 / x ^ 4`
(`exists_small_bend`).  There the characteristic line is determined up to about `x ^ 27`.  By the
first round, used once more for fourth moments, only rings of about `x ^ 27` bonds matter at every
time (`exists_strip`).  But the influences of all bonds together stay above a constant, because
at the last time some place of a fixed window rises (`exists_eventually_active`).  So at every time
few bonds have a large influence together, and this makes the variance at least of the order
`x ^ 60 / x ^ 27` (`mul_sq_div_le_moment_two`).
-/

@[expose] public section

set_option autoImplicit false

open Filter
open scoped Topology

namespace KExclusionFlux.KExclusion

open Growth Growth.Rings

variable {K u lam x : ℝ} {s : Finset ℤ}

/-- The characteristic line moves by at most the time divided by the distance of the slopes. -/
theorem abs_lag_sub_le {q T : ℝ} (h0 : 0 ≤ u - lam) (h1 : u + lam ≤ K) (hl : 0 < lam)
    (hq : q ∈ Set.Icc 0 T) : |lag K u lam T - lag K u lam q| ≤ T / lam := by
  have h2 := lineMean_time (by linarith : 0 ≤ u) (by linarith : u ≤ K) hq.1 hq.2
  have h3 := lineMean_time h0 (by linarith : u - lam ≤ K) hq.1 hq.2
  have hq0 := hq.1
  have h4 : lag K u lam T - lag K u lam q = ((lineMean K T u - lineMean K q u) -
      (lineMean K T (u - lam) - lineMean K q (u - lam))) / lam := by
    unfold lag
    ring
  rw [h4, abs_div, abs_of_pos hl]
  refine div_le_div_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) hl.le
  · linarith [h2.1, h3.2]
  · linarith [h2.2, h3.1]

/-- **At every time only the bonds of a narrow strip matter.** -/
theorem exists_strip {C₂ C₃ q : ℝ} {Z Y : ℕ} {z : ℤ} (h0 : 0 ≤ u - lam) (h1 : u + lam ≤ K)
    (hl : 0 < lam) (hx : 1 ≤ x) (hlx : lam * x ^ 4 = 1) (hC₂ : 0 ≤ C₂)
    (g : Good K s (x ^ 60) Z u) (g₁ : Good K s (x ^ 60) Z (u - lam))
    (g₂ : Good K s (x ^ 60) Z (u + lam)) (hz : |(z : ℝ)| + 6 * x ^ 60 / lam ≤ Z)
    (hY : |(z : ℝ)| + x ^ 60 / lam + C₃ * x ^ 27 + x ^ 46 ≤ Y)
    (hb : bend K u lam (x ^ 60) ≤ C₃ * x ^ 27)
    (hm : ∀ v, v = u ∨ v = u - lam ∨ v = u + lam → ∀ t ∈ Set.Icc 0 (x ^ 60), ∀ y : ℤ, |y| ≤ Y →
      moment K s 4 t y (line v) ≤ C₂ * x ^ 64)
    (hq : q ∈ Set.Icc 0 (x ^ 60)) :
    ∃ B ⊆ s, (B.card : ℝ) ≤ (C₃ + 17) * x ^ 27 ∧
      ∑ y ∈ s, meanInfluence K s q (x ^ 60 - q) y z (line u) ≤
        ∑ y ∈ B, meanInfluence K s q (x ^ 60 - q) y z (line u) + 4 ^ 10 * (C₂ + 144) / x := by
  classical
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hu0 : 0 ≤ u := by linarith
  have hu : u ≤ K := by linarith
  have hK : 0 ≤ K := hu0.trans hu
  have hT : 1 ≤ x ^ 60 := one_le_pow₀ hx
  have hT0 : 0 ≤ x ^ 60 := zero_le_one.trans hT
  have hTT : x ^ 60 ∈ Set.Icc 0 (x ^ 60) := ⟨hT0, le_rfl⟩
  have hx27 : 1 ≤ x ^ 27 := one_le_pow₀ hx
  have hx46 : 1 ≤ x ^ 46 := one_le_pow₀ hx
  have hw := bend_nonneg h0 h1 hl hT0
  have hθ := abs_lag_sub_le h0 h1 hl hq
  obtain ⟨θ, hθe⟩ : ∃ θ, θ = lag K u lam (x ^ 60) - lag K u lam q := ⟨_, rfl⟩
  obtain ⟨w, hwe⟩ : ∃ w, w = bend K u lam (x ^ 60) := ⟨_, rfl⟩
  rw [← hθe] at hθ
  rw [← hwe] at hw hb
  obtain ⟨p, hp⟩ : ∃ p : ℤ → ℝ, p = fun y ↦ meanInfluence K s q (x ^ 60 - q) y z (line u) :=
    ⟨_, rfl⟩
  have hpy : ∀ y, meanInfluence K s q (x ^ 60 - q) y z (line u) = p y := fun y ↦ by rw [hp]
  have hzY : |z| ≤ (Y : ℤ) := by
    have h2 : 0 ≤ x ^ 60 / lam := by positivity
    have h3 : |(z : ℝ)| ≤ (Y : ℝ) := by linarith
    exact_mod_cast h3
  -- one bond away from the strip
  have h2 : ∀ y ∈ s, ∀ ρ : ℝ, 8 * x ^ 27 ≤ ρ → (ρ ≤ y - z - θ ∨ ρ ≤ -(y - z - θ) - w) →
      ∀ G : ℝ, (∀ v, v = u ∨ v = u - lam ∨ v = u + lam →
        moment K s 4 (x ^ 60) z (line v) ≤ G ∧ moment K s 4 q y (line v) ≤ G) →
          p y * ρ ^ 4 ≤ 4 ^ 9 * x ^ 16 * G := by
    intro y hy ρ hρ hside G hG
    rw [hθe, hwe] at hside
    have h3 : 8 ≤ lam * ρ := by
      have h4 : lam * x ^ 4 * (8 * x ^ 23) ≤ lam * ρ := by
        have h5 : lam * x ^ 4 * (8 * x ^ 23) = lam * (8 * x ^ 27) := by ring
        rw [h5]
        exact mul_le_mul_of_nonneg_left hρ hl.le
      have h5 : 1 ≤ x ^ 23 := one_le_pow₀ hx
      rw [hlx, one_mul] at h4
      linarith
    have h4 := meanInfluence_line_mul_pow_le h0 h1 hl hq g g₁ g₂ hz hy h3 hside 4 hG
    rw [hpy] at h4
    have h5 : 0 ≤ (4 * x ^ 4) ^ 4 := by positivity
    have h6 := mul_le_mul_of_nonneg_right h4 h5
    have h7 : p y * (lam * ρ / 4) ^ 4 * (4 * x ^ 4) ^ 4 = p y * ((lam * x ^ 4) * ρ) ^ 4 := by ring
    have h8 : 4 ^ 4 * (4 * G) * (4 * x ^ 4) ^ 4 = 4 ^ 9 * x ^ 16 * G := by ring
    rw [h7, h8, hlx, one_mul] at h6
    exact h6
  -- the strip and the other bonds
  obtain ⟨P, hP⟩ : ∃ P : ℤ → Prop, ∀ y, P y ↔
      ¬ 8 * x ^ 27 ≤ y - z - θ ∧ ¬ 8 * x ^ 27 ≤ -(y - z - θ) - w := ⟨_, fun _ ↦ Iff.rfl⟩
  have hside : ∀ y, ¬ P y → 8 * x ^ 27 ≤ y - z - θ ∨ 8 * x ^ 27 ≤ -(y - z - θ) - w := by
    intro y hy
    by_contra h3
    exact hy ((hP y).2 (not_or.1 h3))
  refine ⟨s.filter P, Finset.filter_subset _ _, ?_, ?_⟩
  · -- how many bonds lie in the strip
    have h3 := card_le_of_between (B := s.filter P) (α := z + θ - w - 8 * x ^ 27)
      (β := z + θ + 8 * x ^ 27) (by linarith) fun y hy ↦ by
        obtain ⟨h4, h5⟩ := (hP y).1 (Finset.mem_filter.1 hy).2
        have h6 := not_le.1 h4
        have h7 := not_le.1 h5
        exact ⟨by linarith, by linarith⟩
    have h4 : (C₃ + 17) * x ^ 27 = C₃ * x ^ 27 + 17 * x ^ 27 := by ring
    rw [h4]
    linarith
  · simp only [hpy]
    rw [← Finset.sum_filter_add_sum_filter_not s P p]
    refine add_le_add le_rfl ?_
    rw [← Finset.sum_filter_add_sum_filter_not (s.filter fun y ↦ ¬ P y) (fun y ↦ |y| ≤ (Y : ℤ)) p]
    have hx16 : 0 ≤ 4 ^ 9 * x ^ 16 := by positivity
    -- the bonds that are not too far away
    have h3 : ∑ y ∈ (s.filter fun y ↦ ¬ P y).filter (fun y ↦ |y| ≤ (Y : ℤ)), p y ≤
        4 ^ 10 * C₂ / x := by
      have h4 := sum_le_of_two_sides
        (A := (s.filter fun y ↦ ¬ P y).filter fun y ↦ |y| ≤ (Y : ℤ)) (f := p) (θ := z + θ)
        (θ' := z + θ - w) (ℓ := 8 * x ^ 27) (G := 4 ^ 9 * x ^ 16 * (C₂ * x ^ 64)) (by linarith)
        (mul_nonneg hx16 (by positivity)) 2 fun y hy ↦ by
          obtain ⟨hy1, hy2⟩ := Finset.mem_filter.1 hy
          obtain ⟨hy3, hy4⟩ := Finset.mem_filter.1 hy1
          have hG : ∀ v, v = u ∨ v = u - lam ∨ v = u + lam →
              moment K s 4 (x ^ 60) z (line v) ≤ C₂ * x ^ 64 ∧
                moment K s 4 q y (line v) ≤ C₂ * x ^ 64 :=
            fun v hv ↦ ⟨hm v hv _ hTT z hzY, hm v hv q hq y hy2⟩
          rcases hside y hy4 with h5 | h5
          · left
            have h6 : (y : ℝ) - (z + θ) = y - z - θ := by ring
            rw [h6]
            exact ⟨h5, h2 y hy3 _ h5 (Or.inl le_rfl) _ hG⟩
          · right
            have h6 : z + θ - w - (y : ℝ) = -(y - z - θ) - w := by ring
            rw [h6]
            exact ⟨h5, h2 y hy3 _ h5 (Or.inr le_rfl) _ hG⟩
      refine h4.trans ?_
      rw [div_le_div_iff₀ (by positivity) hx0]
      have h5 : 4 * (4 ^ 9 * x ^ 16 * (C₂ * x ^ 64)) * x = 4 ^ 10 * C₂ * x ^ 81 := by ring
      have h6 : 4 ^ 10 * C₂ * (8 * x ^ 27) ^ (2 + 1) = 512 * (4 ^ 10 * C₂ * x ^ 81) := by ring
      have h7 : 0 ≤ 4 ^ 10 * C₂ * x ^ 81 := by positivity
      rw [h5, h6]
      linarith
    -- the bonds that are far away
    have h4 : ∑ y ∈ (s.filter fun y ↦ ¬ P y).filter (fun y ↦ ¬ |y| ≤ (Y : ℤ)), p y ≤
        4 ^ 10 * 144 / x := by
      have h4 := sum_le_of_two_sides
        (A := (s.filter fun y ↦ ¬ P y).filter fun y ↦ ¬ |y| ≤ (Y : ℤ)) (f := p) (θ := z + θ)
        (θ' := z + θ - w) (ℓ := x ^ 46) (G := 4 ^ 9 * x ^ 16 * (144 * (x ^ 60) ^ 2)) hx46
        (mul_nonneg hx16 (by positivity)) 2 fun y hy ↦ by
          obtain ⟨hy1, hy2⟩ := Finset.mem_filter.1 hy
          obtain ⟨hy3, hy4⟩ := Finset.mem_filter.1 hy1
          have hG : ∀ v, v = u ∨ v = u - lam ∨ v = u + lam →
              moment K s 4 (x ^ 60) z (line v) ≤ 144 * (x ^ 60) ^ 2 ∧
                moment K s 4 q y (line v) ≤ 144 * (x ^ 60) ^ 2 := by
            intro v hv
            have h5 : Admissible K (line v) := by
              rcases hv with h5 | h5 | h5
              · rw [h5]
                exact admissible_line hu0 hu
              · rw [h5]
                exact admissible_line h0 (by linarith)
              · rw [h5]
                exact admissible_line (by linarith) h1
            exact ⟨moment_four_le_sq h5 hK s z hT0 le_rfl hT,
              moment_four_le_sq h5 hK s y hq.1 hq.2 hT⟩
          have hyY : (Y : ℝ) ≤ |(y : ℝ)| := by
            have h5 : (Y : ℤ) ≤ |y| := (not_le.1 hy2).le
            exact_mod_cast h5
          have h5 := abs_le.1 hθ
          have h6 := abs_le.1 (le_refl |(z : ℝ)|)
          rcases hside y hy4 with h7 | h7
          · left
            have h8 : (y : ℝ) - (z + θ) = y - z - θ := by ring
            have h9 : x ^ 46 ≤ y - z - θ := by
              rcases le_total 0 (y : ℝ) with h10 | h10
              · rw [abs_of_nonneg h10] at hyY
                linarith [h5.2, h6.2]
              · rw [abs_of_nonpos h10] at hyY
                linarith [h5.1, h6.1]
            rw [h8]
            exact ⟨h9, h2 y hy3 _ h7 (Or.inl le_rfl) _ hG⟩
          · right
            have h8 : z + θ - w - (y : ℝ) = -(y - z - θ) - w := by ring
            have h9 : x ^ 46 ≤ -(y - z - θ) - w := by
              rcases le_total 0 (y : ℝ) with h10 | h10
              · rw [abs_of_nonneg h10] at hyY
                linarith [h5.2, h6.2]
              · rw [abs_of_nonpos h10] at hyY
                linarith [h5.1, h6.1]
            rw [h8]
            exact ⟨h9, h2 y hy3 _ h7 (Or.inr le_rfl) _ hG⟩
      refine h4.trans ?_
      rw [div_le_div_iff₀ (by positivity) hx0]
      have h5 : 4 * (4 ^ 9 * x ^ 16 * (144 * (x ^ 60) ^ 2)) * x = 4 ^ 10 * 144 * x ^ 137 := by ring
      have h6 : 4 ^ 10 * 144 * (x ^ 46) ^ (2 + 1) = 4 ^ 10 * 144 * x ^ 138 := by ring
      rw [h5, h6]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (by norm_num)) (by norm_num)
    refine (add_le_add h3 h4).trans (le_of_eq ?_)
    ring

/-- **The speed is bent on every interval inside `(0, K)`**, by at least a power of its length. -/
theorem exists_curved (K : ℕ) {d : ℝ} (hd : 0 < d) : ∃ C : ℝ, 1 ≤ C ∧ ∀ c L : ℝ, 0 < L → L ≤ 1 →
    d ≤ c - L → c + L ≤ K - d → ∃ u e : ℝ, 0 ≤ e ∧ |u - c| + e ≤ L ∧
      1 < (C / L ^ 78) ^ 60 * (2 * speed K u - speed K (u - e) - speed K (u + e)) := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_lineMean_le (K := (K : ℝ)) hd
  obtain ⟨D, hD, h2⟩ := exists_moments_le K hd
  obtain ⟨N, a, ha, h3⟩ := exists_eventually_active K hd
  -- the constants
  obtain ⟨P, hP⟩ : ∃ P, P = D * 16 ^ 76 := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := by
    rw [hP]
    positivity
  obtain ⟨R₁, hR₁⟩ : ∃ R, R = 2 * (4 ^ 10 * (P + 144)) / a := ⟨_, rfl⟩
  obtain ⟨R₂, hR₂⟩ : ∃ R, R = 4 * P * (8 * (C₁ + 2) + 17) / a ^ 2 := ⟨_, rfl⟩
  have hR₁0 : 0 ≤ R₁ := by
    rw [hR₁]
    positivity
  have hR₂0 : 0 ≤ R₂ := by
    rw [hR₂]
    positivity
  refine ⟨17 + R₁ + R₂, by linarith, fun c L hL hL1 hc hc' ↦ ?_⟩
  by_contra hcon
  obtain ⟨x, hx⟩ : ∃ x, x = (17 + R₁ + R₂) / L ^ 78 := ⟨_, rfl⟩
  have hs : ∀ u e : ℝ, 0 ≤ e → |u - c| + e ≤ L →
      x ^ 60 * (2 * speed K u - speed K (u - e) - speed K (u + e)) ≤ 1 := by
    intro u e he hue
    by_contra h
    rw [hx] at h
    exact hcon ⟨u, e, he, hue, not_le.1 h⟩
  obtain ⟨C₂, hC₂e⟩ : ∃ C₂, C₂ = D / (L / 16) ^ 76 := ⟨_, rfl⟩
  obtain ⟨C₃, hC₃⟩ : ∃ C₃, C₃ = 8 * (C₁ + 2) / L ^ 2 := ⟨_, rfl⟩
  have hC₂ : 0 ≤ C₂ := by
    rw [hC₂e]
    positivity
  have hC₃0 : 0 ≤ C₃ := by
    rw [hC₃]
    positivity
  -- the time is large enough
  obtain ⟨hx1, hx2, hx3, hx4⟩ : 1 ≤ x ∧ 16 / L ≤ x ∧ 2 * (4 ^ 10 * (C₂ + 144)) / a ≤ x ∧
      4 * C₂ * (C₃ + 17) / a ^ 2 < x := by
    obtain ⟨q, hq⟩ : ∃ q, q = L⁻¹ := ⟨_, rfl⟩
    have hq1 : 1 ≤ q := by
      rw [hq]
      exact (one_le_inv₀ hL).2 hL1
    obtain ⟨Q, hQ⟩ : ∃ Q, Q = q ^ 78 := ⟨_, rfl⟩
    have p1 : 1 ≤ Q := by
      rw [hQ]
      exact one_le_pow₀ hq1
    have p2 : q ≤ Q := by
      rw [hQ]
      exact le_self_pow₀ hq1 (by norm_num)
    have p3 : q ^ 76 ≤ Q := by
      rw [hQ]
      exact pow_le_pow_right₀ hq1 (by norm_num)
    have p4 : q ^ 76 * q ^ 2 = Q := by
      rw [hQ]
      ring
    have e1 : x = 17 * Q + R₁ * Q + R₂ * Q := by
      rw [hx, div_eq_mul_inv, ← inv_pow, ← hq, ← hQ]
      ring
    have e2 : C₂ = P * q ^ 76 := by
      rw [hC₂e, hP, hq, div_pow, div_div_eq_mul_div, div_eq_mul_inv, inv_pow]
    have e3 : C₃ = 8 * (C₁ + 2) * q ^ 2 := by
      rw [hC₃, hq, div_eq_mul_inv, inv_pow]
    have m1 : 0 ≤ R₁ * Q := mul_nonneg hR₁0 (zero_le_one.trans p1)
    have m2 : 0 ≤ R₂ * Q := mul_nonneg hR₂0 (zero_le_one.trans p1)
    have m3 := mul_le_mul_of_nonneg_left p3 hP0
    refine ⟨by linarith, ?_, ?_, ?_⟩
    · rw [div_eq_mul_inv, ← hq]
      linarith
    · have h4 : 2 * (4 ^ 10 * (C₂ + 144)) / a ≤ R₁ * Q := by
        rw [hR₁, div_mul_eq_mul_div]
        refine div_le_div_of_nonneg_right ?_ ha.le
        rw [e2]
        linarith
      linarith
    · have h4 : 4 * C₂ * (C₃ + 17) / a ^ 2 ≤ R₂ * Q := by
        rw [hR₂, div_mul_eq_mul_div]
        refine div_le_div_of_nonneg_right ?_ (sq_nonneg a)
        have h5 : 4 * C₂ * (C₃ + 17) =
            4 * P * (8 * (C₁ + 2)) * (q ^ 76 * q ^ 2) + 68 * (P * q ^ 76) := by
          rw [e2, e3]
          ring
        rw [h5, p4]
        linarith
      linarith
  have hx0 : 0 < x := zero_lt_one.trans_le hx1
  have hT0 : 0 ≤ x ^ 60 := by positivity
  have hTT : x ^ 60 ∈ Set.Icc 0 (x ^ 60) := ⟨hT0, le_rfl⟩
  -- the distance of the slopes
  obtain ⟨lam, hlam⟩ : ∃ lam, lam = (x ^ 4)⁻¹ := ⟨_, rfl⟩
  have hx4' : x ^ 4 ≠ 0 := (pow_pos hx0 4).ne'
  have hl : 0 < lam := by
    rw [hlam]
    positivity
  have hlx : lam * x ^ 4 = 1 := by
    rw [hlam]
    exact inv_mul_cancel₀ hx4'
  have hlL : lam ≤ L / 16 := by
    have h4 : 16 ≤ x * L := (div_le_iff₀ hL).1 hx2
    have h5 : lam * x ≤ 1 := by
      rw [← hlx]
      exact mul_le_mul_of_nonneg_left (le_self_pow₀ hx1 (by norm_num)) hl.le
    have h6 : lam * 16 ≤ lam * (x * L) := mul_le_mul_of_nonneg_left h4 hl.le
    have h7 : lam * (x * L) = lam * x * L := by ring
    have h8 := mul_le_mul_of_nonneg_right h5 hL.le
    rw [h7] at h6
    linarith
  -- the slope
  have hin : ∀ v, |v - c| ≤ L → d ≤ v ∧ v ≤ K - d := fun v hv ↦ by
    have h4 := abs_le.1 hv
    exact ⟨by linarith [h4.1], by linarith [h4.2]⟩
  have hxM : 0 < (C₁ + 1) * x ^ 31 := by positivity
  obtain ⟨u, hu, hub⟩ := exists_small_bend
    (E := fun v ↦ lineMean K (x ^ 60) v - x ^ 60 * speed K v) (c := c) hL hxM (fun v hv ↦ by
      obtain ⟨h4, h5⟩ := hin v hv
      have h6 := mul_speed_le (hd.le.trans h4) (by linarith : v ≤ K) hT0
      have h7 := h1 v h4 h5 x hx1
      have h8 : (C₁ + 1) * x ^ 31 = C₁ * x ^ 31 + x ^ 31 := by ring
      have h9 : 0 ≤ x ^ 31 := by positivity
      constructor
      · linarith
      · rw [h8]
        linarith) hl (by linarith)
  have hu3 : ∀ v, v = u ∨ v = u - lam ∨ v = u + lam → |v - c| ≤ L - L / 16 := by
    intro v hv
    have h4 := abs_le.1 hu
    rcases hv with h5 | h5 | h5 <;> rw [h5] <;>
      exact abs_le.2 ⟨by linarith [h4.1], by linarith [h4.2]⟩
  have hu4 : ∀ v, v = u ∨ v = u - lam ∨ v = u + lam → d ≤ v ∧ v ≤ K - d := fun v hv ↦
    hin v ((hu3 v hv).trans (by linarith))
  obtain ⟨hu5, hu6⟩ := hu4 u (Or.inl rfl)
  obtain ⟨hu7, hu8⟩ := hu4 (u - lam) (Or.inr (Or.inl rfl))
  obtain ⟨hu9, hu10⟩ := hu4 (u + lam) (Or.inr (Or.inr rfl))
  have h0 : 0 ≤ u - lam := hd.le.trans hu7
  have h0' : u + lam ≤ K := by linarith
  -- the characteristic line is determined up to about `x ^ 27`
  have hb : bend K u lam (x ^ 60) ≤ C₃ * x ^ 27 := by
    have h4 := hs u lam hl.le (by linarith)
    have h5 : x ^ 60 * (2 * speed K u - speed K (u - lam) - speed K (u + lam)) =
      2 * (x ^ 60 * speed K u) - x ^ 60 * speed K (u - lam) - x ^ 60 * speed K (u + lam) := by ring
    rw [h5] at h4
    have h6 : 1 ≤ 8 * x ^ 31 / L ^ 2 * lam ^ 2 := by
      have h7 : 8 * x ^ 31 / L ^ 2 * lam ^ 2 = 8 * x ^ 23 / L ^ 2 * (lam * x ^ 4) ^ 2 := by ring
      have h8 : L ^ 2 ≤ 1 := pow_le_one₀ hL.le hL1
      have h9 : 1 ≤ x ^ 23 := one_le_pow₀ hx1
      rw [h7, hlx, one_pow, mul_one, le_div_iff₀ (pow_pos hL 2), one_mul]
      linarith
    have h8 : 2 * lineMean K (x ^ 60) u - lineMean K (x ^ 60) (u - lam) -
        lineMean K (x ^ 60) (u + lam) ≤ 8 * ((C₁ + 2) * x ^ 31) / L ^ 2 * lam ^ 2 := by
      have h9 : 2 * (lineMean K (x ^ 60) u - x ^ 60 * speed K u) -
          (lineMean K (x ^ 60) (u - lam) - x ^ 60 * speed K (u - lam)) -
          (lineMean K (x ^ 60) (u + lam) - x ^ 60 * speed K (u + lam)) ≤
            8 * ((C₁ + 1) * x ^ 31) / L ^ 2 * lam ^ 2 := hub
      have h10 : 8 * ((C₁ + 2) * x ^ 31) / L ^ 2 * lam ^ 2 =
        8 * ((C₁ + 1) * x ^ 31) / L ^ 2 * lam ^ 2 + 8 * x ^ 31 / L ^ 2 * lam ^ 2 := by ring
      linarith
    unfold bend
    rw [div_le_iff₀ hl]
    refine h8.trans (le_of_eq ?_)
    have h9 : 8 * ((C₁ + 2) * x ^ 31) / L ^ 2 * lam ^ 2 =
        8 * (C₁ + 2) / L ^ 2 * x ^ 27 * lam * (lam * x ^ 4) := by ring
    rw [h9, hlx, mul_one, hC₃]
  -- a large box
  obtain ⟨Y, hY⟩ := exists_nat_ge (N + x ^ 60 / lam + C₃ * x ^ 27 + x ^ 46)
  obtain ⟨Z, hZ⟩ := exists_nat_ge (N + 6 * x ^ 60 / lam)
  have hr : ∀ v, v = u ∨ v = u - lam ∨ v = u + lam → ∀ᶠ n : ℕ in atTop,
      ∀ t ∈ Set.Icc 0 (x ^ 60), ∀ y : ℤ, |y| ≤ Y →
        moment K (wide n) 2 t y (line v) ≤ C₂ * x ^ 32 ∧
          moment K (wide n) 4 t y (line v) ≤ C₂ * x ^ 64 := by
    intro v hv
    have h4 := hu3 v hv
    have h5 := abs_le.1 h4
    rw [hC₂e]
    exact h2 (L / 16) (by positivity) (by linarith) v (by linarith [h5.1]) (by linarith [h5.2])
      x hx1 (hs v (L / 16) (by positivity) (by linarith)) Y
  obtain ⟨n, ⟨⟨g, g₁, g₂⟩, hact⟩, r, r₁, r₂⟩ :=
    ((((eventually_good (by linarith : 0 ≤ u) (by linarith : u ≤ K) (x ^ 60) Z).and
      ((eventually_good h0 (by linarith : u - lam ≤ K) (x ^ 60) Z).and
        (eventually_good (by linarith : 0 ≤ u + lam) h0' (x ^ 60) Z))).and
      (h3 u hu5 hu6 (x ^ 60))).and
      ((hr u (Or.inl rfl)).and ((hr (u - lam) (Or.inr (Or.inl rfl))).and
        (hr (u + lam) (Or.inr (Or.inr rfl)))))).exists
  obtain ⟨i, hi, hia⟩ := hact (x ^ 60) hTT
  have hiN : |(i : ℝ)| ≤ (N : ℝ) := by exact_mod_cast hi
  have hiY : |i| ≤ (Y : ℤ) := by
    have h4 : 0 ≤ x ^ 60 / lam := by positivity
    have h5 : 0 ≤ C₃ * x ^ 27 := by positivity
    have h6 : 0 ≤ x ^ 46 := by positivity
    have h7 : |(i : ℝ)| ≤ (Y : ℝ) := by linarith
    exact_mod_cast h7
  have hm : ∀ v, v = u ∨ v = u - lam ∨ v = u + lam → ∀ t ∈ Set.Icc 0 (x ^ 60), ∀ y : ℤ,
      |y| ≤ Y → moment K (wide n) 4 t y (line v) ≤ C₂ * x ^ 64 := by
    intro v hv t ht y hy
    rcases hv with h4 | h4 | h4 <;> rw [h4]
    · exact (r t ht y hy).2
    · exact (r₁ t ht y hy).2
    · exact (r₂ t ht y hy).2
  -- the variance from above and from below
  have h4 := (r (x ^ 60) hTT i hiY).1
  have hCx : 0 < (C₃ + 17) * x ^ 27 := by positivity
  have hrest : 4 ^ 10 * (C₂ + 144) / x ≤ a / 2 := by
    rw [div_le_iff₀ ha] at hx3
    rw [div_le_iff₀ hx0]
    linarith
  have h5 := mul_sq_div_le_moment_two (K := (K : ℝ)) (s := wide n) (z := i) (a := a / 2)
    (N := (C₃ + 17) * x ^ 27) (admissible_line (by linarith : 0 ≤ u) (by linarith : u ≤ (K : ℝ)))
    (Nat.cast_nonneg K) hT0 (by positivity) hCx fun q hq ↦ by
      obtain ⟨B, hB, h6, h7⟩ := exists_strip h0 h0' hl hx1 hlx hC₂ g g₁ g₂
        (by linarith : |(i : ℝ)| + 6 * x ^ 60 / lam ≤ Z) (by linarith) hb hm hq
      rw [sum_meanInfluence_sub] at h7
      exact ⟨B, hB, h6, by linarith⟩
  have h6 := h5.trans h4
  have h7 : ∀ D : ℝ, x ^ 60 * ((a / 2) ^ 2 / D) = x ^ 60 * a ^ 2 / (4 * D) := fun D ↦ by ring
  rw [h7, div_le_iff₀ (by positivity)] at h6
  have h8 : C₂ * x ^ 32 * (4 * ((C₃ + 17) * x ^ 27)) = 4 * C₂ * (C₃ + 17) * x ^ 59 := by ring
  have h9 : x ^ 60 * a ^ 2 = x * a ^ 2 * x ^ 59 := by ring
  rw [h8, h9] at h6
  have h10 := le_of_mul_le_mul_right h6 (pow_pos hx0 59)
  rw [div_lt_iff₀ (pow_pos ha 2)] at hx4
  linarith

/-- **The speed is not straight on any interval inside `(0, K)`**: the variance would be too
small. -/
theorem not_straight (K : ℕ) {d c L : ℝ} (hd : 0 < d) (hL : 0 < L) (hc : d ≤ c - L)
    (hc' : c + L ≤ K - d) (hs : ∀ u e : ℝ, 0 ≤ e → |u - c| + e ≤ L →
      2 * speed K u ≤ speed K (u - e) + speed K (u + e)) : False := by
  obtain ⟨C, -, h1⟩ := exists_curved K hd
  have h2 := min_le_left L 1
  obtain ⟨u, e, he, hue, h3⟩ := h1 c (min L 1) (lt_min hL one_pos) (min_le_right L 1) (by linarith)
    (by linarith)
  have h4 := hs u e he (hue.trans h2)
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (C / min L 1 ^ 78) ^ 60 := ⟨_, rfl⟩
  have h5 : 0 ≤ Q := by
    rw [hQ]
    exact Even.pow_nonneg (by decide) _
  rw [← hQ] at h3
  have h6 := mul_nonneg h5 (by linarith :
    0 ≤ -(2 * speed K u - speed K (u - e) - speed K (u + e)))
  rw [mul_neg] at h6
  linarith

end KExclusionFlux.KExclusion
