/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Influence
public import KExclusionFlux.KExclusion.Speed

/-!
# Only rings near the characteristic line matter

The start is the straight line of the slope `u`, and the height at the place `z` at the time `T` is
observed.  An additional ring of the bond `y` at the time `q` is hardly ever felt there, unless `y`
lies near a certain place, which moves with `q`.  This place is found by comparing with straight
starts of slopes `u - lam` and `u + lam`, which have everywhere fewer or everywhere more particles.

* `lag K u lam t` is the difference quotient of the mean rise at the time `t` to the left of `u`:
  how far the characteristic line runs up to the time `t`.
* `bend K u lam t` is the difference of the quotients to the left and to the right of `u`.  It is
  not negative and says how badly the characteristic line is determined.
* `meanInfluence_line_mul_pow_le`: let `D = y - z - (lag T - lag q)` and `8 ≤ lam * ρ`.  If `D` or
  `- D - bend T` is at least `ρ`, then the mean influence is at most `(16 / (lam * ρ)) ^ n` times
  four times a common bound of the `n`-th moments of the heights that are compared.

This holds for all bonds `y` of a large box, also for those near its ends: there the bounds
`u * y ≤ mean height ≤ u * y + q` are enough.
-/

@[expose] public section

set_option autoImplicit false

namespace KExclusionFlux.KExclusion

open Growth Growth.Rings

variable {K u lam T : ℝ} {s : Finset ℤ}

/-- The difference quotient of the mean rise to the left of `u`. -/
noncomputable def lag (K u lam t : ℝ) : ℝ :=
  (lineMean K t u - lineMean K t (u - lam)) / lam

/-- The difference of the two difference quotients of the mean rise at `u`. -/
noncomputable def bend (K u lam t : ℝ) : ℝ :=
  (2 * lineMean K t u - lineMean K t (u - lam) - lineMean K t (u + lam)) / lam

theorem mul_lag (hl : 0 < lam) (t : ℝ) :
    lam * lag K u lam t = lineMean K t u - lineMean K t (u - lam) :=
  mul_div_cancel₀ _ hl.ne'

theorem mul_bend (hl : 0 < lam) (t : ℝ) :
    lam * bend K u lam t = 2 * lineMean K t u - lineMean K t (u - lam) - lineMean K t (u + lam) :=
  mul_div_cancel₀ _ hl.ne'

/-- The mean rise is concave in the slope, so the bend is not negative. -/
theorem bend_nonneg (h0 : 0 ≤ u - lam) (h1 : u + lam ≤ K) (hl : 0 < lam) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ bend K u lam t := by
  have h2 := (concaveOn_lineMean (K := K) ht).2
    (show u - lam ∈ Set.Icc 0 K from ⟨h0, by linarith⟩)
    (show u + lam ∈ Set.Icc 0 K from ⟨by linarith, h1⟩)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at h2
  have h3 : 1 / 2 * (u - lam) + 1 / 2 * (u + lam) = u := by ring
  rw [h3] at h2
  refine div_nonneg ?_ hl.le
  linarith

theorem Good.of_le {T' : ℝ} {Z : ℕ} (h : Good K s T Z u) (hT : T' ≤ T) : Good K s T' Z u :=
  fun t ht z hz ↦ h t ⟨ht.1, ht.2.trans hT⟩ z hz

/-- How the mean gains of the height at `z` on the height at `y` differ for two straight starts.
Here `v` is the other slope, `lam` is the distance of the slopes, and `δ` is `y - z` or `z - y`,
depending on which of the two slopes is the larger one. -/
theorem compare_line {v q ρ : ℝ} {Z : ℕ} {y z : ℤ} (h0 : 0 ≤ u) (hu : u ≤ K) (hv0 : 0 ≤ v)
    (hv : v ≤ K) (hl : 0 < lam) (hq : q ∈ Set.Icc 0 T) (g : Good K s T Z u) (gv : Good K s T Z v)
    (hz : |(z : ℝ)| + 6 * T / lam ≤ Z) (hρ : 8 ≤ lam * ρ) {δ : ℝ} (hδ : |δ| = |(y : ℝ) - z|)
    (huv : (u - v) * (z - y) = -(lam * δ))
    (hside : lam * ρ ≤ lam * δ -
      ((lineMean K T u - lineMean K T v) - (lineMean K q u - lineMean K q v))) :
    meanHeight K s T z (line u) - meanHeight K s q y (line u) -
      (meanHeight K s T z (line v) - meanHeight K s q y (line v)) ≤ -(lam * ρ / 4) := by
  have hT : 0 ≤ T := hq.1.trans hq.2
  have hTT : T ∈ Set.Icc 0 T := ⟨hT, le_rfl⟩
  have hzZ : |z| ≤ (Z : ℤ) := by
    have h1 : 0 ≤ 6 * T / lam := by positivity
    have h2 : |(z : ℝ)| ≤ (Z : ℝ) := by linarith
    exact_mod_cast h2
  have e1 := meanHeight_line_le h0 hu hT s z
  have e2 := meanHeight_line_le hv0 hv hq.1 s y
  have e3 := gv T hTT z hzZ
  have huv' : u * z - u * y - (v * z - v * y) = -(lam * δ) := by
    rw [← huv]
    ring
  rcases le_or_gt (lam * |δ|) (6 * T) with hn | hf
  · -- near places: the box is good there
    have h1 : |(y : ℝ)| ≤ (Z : ℝ) := by
      have h2 : |(y : ℝ) - z| ≤ 6 * T / lam := by
        rw [← hδ, le_div_iff₀ hl]
        linarith
      have h3 := abs_add_le ((y : ℝ) - z) z
      rw [sub_add_cancel] at h3
      linarith
    have e4 := g q hq y (by exact_mod_cast h1)
    linarith
  · -- far places
    have f1 := (lineMean_mem h0 hu hT).2
    have f4 := (lineMean_mem hv0 hv hq.1).2
    have f5 := (lineMean_time h0 hu hq.1 hq.2).1
    have f6 := (lineMean_time hv0 hv hq.1 hq.2).2
    have hq1 := hq.1
    have hq2 := hq.2
    -- `δ` is positive
    have h1 : 0 ≤ δ := by
      by_contra h
      have h2 : |δ| = -δ := abs_of_neg (not_le.1 h)
      rw [h2] at hf
      have h3 : lam * -δ = -(lam * δ) := by ring
      linarith
    rw [abs_of_nonneg h1] at hf
    have e4 : u * y ≤ meanHeight K s q y (line u) :=
      (meanHeight_mem (admissible_line h0 hu) (h0.trans hu) hq.1 s y).1
    have e5 : v * z ≤ meanHeight K s T z (line v) :=
      (meanHeight_mem (admissible_line hv0 hv) (h0.trans hu) hT s z).1
    linarith

/-- **Only rings near the characteristic line matter.** -/
theorem meanInfluence_line_mul_pow_le {q ρ : ℝ} {Z : ℕ} {y z : ℤ} (h0 : 0 ≤ u - lam)
    (h1 : u + lam ≤ K) (hl : 0 < lam) (hq : q ∈ Set.Icc 0 T) (g : Good K s T Z u)
    (g₁ : Good K s T Z (u - lam)) (g₂ : Good K s T Z (u + lam))
    (hz : |(z : ℝ)| + 6 * T / lam ≤ Z) (hy : y ∈ s) (hρ : 8 ≤ lam * ρ)
    (hside : ρ ≤ y - z - (lag K u lam T - lag K u lam q) ∨
      ρ ≤ -(y - z - (lag K u lam T - lag K u lam q)) - bend K u lam T)
    (n : ℕ) {G : ℝ} (hG : ∀ v, v = u ∨ v = u - lam ∨ v = u + lam →
      moment K s n T z (line v) ≤ G ∧ moment K s n q y (line v) ≤ G) :
    meanInfluence K s q (T - q) y z (line u) * (lam * ρ / 4) ^ n ≤ 4 ^ n * (4 * G) := by
  have hu0 : 0 ≤ u := by linarith
  have hu : u ≤ K := by linarith
  have hr : 0 ≤ T - q := sub_nonneg.2 hq.2
  have hρ0 : 0 ≤ lam * ρ / 4 := by linarith
  have hqr : q + (T - q) = T := by ring
  have hGu := hG u (Or.inl rfl)
  rcases hside with h2 | h2
  · have h3 := mul_le_mul_of_nonneg_left h2 hl.le
    have h4 : lam * (y - z - (lag K u lam T - lag K u lam q)) = lam * ((y : ℝ) - z) -
        (lam * lag K u lam T - lam * lag K u lam q) := by ring
    rw [h4, mul_lag hl, mul_lag hl] at h3
    have h5 := compare_line (δ := (y : ℝ) - z) hu0 hu h0 (by linarith : u - lam ≤ K) hl hq g g₁ hz
      hρ rfl (by ring) h3
    have hd : Monotone fun x ↦ line u x - line (u - lam) x := by
      intro x x' hx
      have h6 : lam * (x : ℝ) ≤ lam * x' := mul_le_mul_of_nonneg_left (Int.cast_le.2 hx) hl.le
      change u * (x : ℝ) - (u - lam) * x ≤ u * (x' : ℝ) - (u - lam) * x'
      linarith
    have h6 := meanInfluence_mul_pow_le (K := K) (s := s) (z := z) hq.1 hr hρ0 hy (Or.inl hd)
      (by rwa [hqr]) n
    rw [hqr] at h6
    have hG1 := hG (u - lam) (Or.inr (Or.inl rfl))
    refine h6.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    linarith [hGu.1, hGu.2, hG1.1, hG1.2]
  · have h3 := mul_le_mul_of_nonneg_left h2 hl.le
    have h4 : lam * (-(y - z - (lag K u lam T - lag K u lam q)) - bend K u lam T) =
        lam * ((z : ℝ) - y) + (lam * lag K u lam T - lam * lag K u lam q) -
          lam * bend K u lam T := by ring
    rw [h4, mul_lag hl, mul_lag hl, mul_bend hl] at h3
    have h7 := mul_nonneg hl.le (bend_nonneg h0 h1 hl hq.1)
    rw [mul_bend hl] at h7
    have h5 := compare_line (δ := (z : ℝ) - y) hu0 hu (by linarith : 0 ≤ u + lam) h1 hl hq g g₂ hz
      hρ (abs_sub_comm _ _) (by ring) (by linarith)
    have hd : Monotone fun x ↦ line (u + lam) x - line u x := by
      intro x x' hx
      have h6 : lam * (x : ℝ) ≤ lam * x' := mul_le_mul_of_nonneg_left (Int.cast_le.2 hx) hl.le
      change (u + lam) * (x : ℝ) - u * x ≤ (u + lam) * (x' : ℝ) - u * x'
      linarith
    have h6 := meanInfluence_mul_pow_le (K := K) (s := s) (z := z) hq.1 hr hρ0 hy (Or.inr hd)
      (by rwa [hqr]) n
    rw [hqr] at h6
    have hG1 := hG (u + lam) (Or.inr (Or.inr rfl))
    refine h6.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    linarith [hGu.1, hGu.2, hG1.1, hG1.2]

end KExclusionFlux.KExclusion
