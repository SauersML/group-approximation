/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Boxes
public import KExclusionFlux.KExclusion.Jensen
public import Mathlib.Analysis.Subadditive

/-!
# The speed of a straight start

`lineMean K t u` is the rise of the mean height up to the time `t`, for the straight start of the
slope `u` on the whole line.

* It is subadditive in the time (`lineMean_add_le`), and it is a concave function of the slope
  (`concaveOn_lineMean`).
* So `lineMean K t u / t` converges, to `speed K u` (`tendsto_lineMean_div`).  The speed is concave
  in the slope, and `t * speed K u ≤ lineMean K t u` at every time (`concaveOn_speed`,
  `mul_speed_le`).

That the speed of a growth rule of this kind is a concave function of the slope is due to
T. Seppäläinen (Ann. Probab. 27 (1999), 361-415).
-/

@[expose] public section

set_option autoImplicit false

open Filter
open scoped Topology

namespace KExclusionFlux.KExclusion

open Growth Growth.Rings

variable {K u : ℝ}

/-! ### The mean rise -/

theorem tendsto_line_zero (h0 : 0 ≤ u) (hu : u ≤ K) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ ↦ meanHeight K (wide n) t 0 (line u)) atTop (𝓝 (lineMean K t u)) := by
  have h1 := tendsto_line h0 hu ht 0
  rwa [Int.cast_zero, mul_zero, zero_add] at h1

/-- **The mean rise is subadditive in the time.** -/
theorem lineMean_add_le (h0 : 0 ≤ u) (hu : u ≤ K) {S T : ℝ} (hS : 0 ≤ S) (hT : 0 ≤ T) :
    lineMean K (S + T) u ≤ lineMean K S u + lineMean K T u := by
  refine le_of_tendsto' (tendsto_line_zero h0 hu (add_nonneg hS hT)) fun n ↦ ?_
  have h1 := meanHeight_add_le (K := K) (s := wide n) hS hT 0 (line u)
  have h2 : (fun x ↦ meanHeight K (wide n) S x (line u)) ≤ fun x ↦ line u x + lineMean K S u :=
    fun x ↦ meanHeight_line_le h0 hu hS (wide n) x
  have h3 := meanHeight_mono (K := K) (s := wide n) hT 0 h2
  rw [meanHeight_add_const] at h3
  have h4 := meanHeight_line_le h0 hu hT (wide n) 0
  rw [Int.cast_zero, mul_zero, zero_add] at h4
  linarith

/-- **The mean rise is a concave function of the slope.** -/
theorem concaveOn_lineMean {t : ℝ} (ht : 0 ≤ t) :
    ConcaveOn ℝ (Set.Icc 0 K) (lineMean K t) := by
  refine ⟨convex_Icc 0 K, fun u hu v hv a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have h0 : 0 ≤ a * u + b * v := add_nonneg (mul_nonneg ha hu.1) (mul_nonneg hb hv.1)
  have h1 : a * u + b * v ≤ K := by
    have h2 := mul_le_mul_of_nonneg_left hu.2 ha
    have h3 := mul_le_mul_of_nonneg_left hv.2 hb
    have h4 : a * K + b * K = K := by rw [← add_mul, hab, one_mul]
    linarith
  refine le_of_tendsto_of_tendsto' (((tendsto_line_zero hu.1 hu.2 ht).const_mul a).add
    ((tendsto_line_zero hv.1 hv.2 ht).const_mul b)) (tendsto_line_zero h0 h1 ht) fun n ↦ ?_
  have h2 := meanHeight_concave (K := K) (s := wide n) ha hb hab ht 0 (line u) (line v)
  have h3 : (fun x ↦ a * line u x + b * line v x) = line (a * u + b * v) := by
    funext x
    unfold line
    ring
  rwa [h3] at h2

/-- A change of the slope by `lam` lowers the mean rise by at most `lam * T / d`, if the slope is
at least `d` away from `0` and `K`. -/
theorem lineMean_sub_le {d : ℝ} (hd : 0 < d) (h1 : d ≤ u) (h2 : u ≤ K - d) {lam T : ℝ}
    (hl : 0 ≤ lam) (hld : lam ≤ d) (hT : 0 ≤ T) :
    lineMean K T u - lam * T / d ≤ lineMean K T (u - lam) ∧
      lineMean K T u - lam * T / d ≤ lineMean K T (u + lam) := by
  have hu0 : 0 < u := hd.trans_le h1
  have hu1 : 0 < K - u := by linarith
  have hm := lineMean_mem hu0.le (by linarith : u ≤ K) hT
  -- between the slope `u` and an end `v`, where the mean rise is not negative
  have h3 : ∀ v ∈ Set.Icc 0 K, ∀ q, d ≤ q → lineMean K T u - lam * T / d ≤
      lineMean K T (lam / q * v + (1 - lam / q) * u) := by
    intro v hv q hq
    have hq0 : 0 < q := hd.trans_le hq
    have h4 : 0 ≤ lam / q := div_nonneg hl hq0.le
    have h5 : lam / q ≤ 1 := (div_le_one hq0).2 (hld.trans hq)
    have h6 := (concaveOn_lineMean (K := K) hT).2 hv
      (show u ∈ Set.Icc 0 K from ⟨hu0.le, by linarith⟩) h4 (sub_nonneg.2 h5) (by ring)
    simp only [smul_eq_mul] at h6
    have h7 := mul_nonneg h4 (lineMean_mem hv.1 hv.2 hT).1
    have h8 : lam / q * lineMean K T u ≤ lam * T / d := by
      calc lam / q * lineMean K T u ≤ lam / d * T :=
            mul_le_mul (div_le_div_of_nonneg_left hl hd hq) hm.2 hm.1 (div_nonneg hl hd.le)
        _ = lam * T / d := by ring
    have h9 : (1 - lam / q) * lineMean K T u =
        lineMean K T u - lam / q * lineMean K T u := by ring
    rw [h9] at h6
    linarith
  constructor
  · have h4 := h3 0 ⟨le_rfl, by linarith⟩ u h1
    have h5 : lam / u * 0 + (1 - lam / u) * u = u - lam := by
      have h6 : lam / u * u = lam := div_mul_cancel₀ lam hu0.ne'
      linarith
    rwa [h5] at h4
  · have h4 := h3 K ⟨by linarith, le_rfl⟩ (K - u) (by linarith)
    have h5 : lam / (K - u) * K + (1 - lam / (K - u)) * u = u + lam := by
      have h6 : lam / (K - u) * (K - u) = lam := div_mul_cancel₀ lam hu1.ne'
      linarith
    rwa [h5] at h4

/-! ### The speed -/

/-- The mean rise in a unit of time, in the long run, for the straight start of the slope `u`.
It is defined as an infimum over whole times; for `0 ≤ u ≤ K` it is the limit
(`tendsto_lineMean_div`). -/
noncomputable def speed (K u : ℝ) : ℝ :=
  sInf ((fun n : ℕ ↦ lineMean K n u / n) '' Set.Ici 1)

theorem subadditive_lineMean (h0 : 0 ≤ u) (hu : u ≤ K) :
    Subadditive fun n : ℕ ↦ lineMean K n u := by
  intro m n
  change lineMean K ((m + n : ℕ) : ℝ) u ≤ lineMean K m u + lineMean K n u
  rw [Nat.cast_add]
  exact lineMean_add_le h0 hu (Nat.cast_nonneg m) (Nat.cast_nonneg n)

theorem tendsto_lineMean_nat (h0 : 0 ≤ u) (hu : u ≤ K) :
    Tendsto (fun n : ℕ ↦ lineMean K n u / n) atTop (𝓝 (speed K u)) := by
  have h1 : (subadditive_lineMean h0 hu).lim = speed K u := by
    rw [Subadditive.lim]
    rfl
  rw [← h1]
  refine (subadditive_lineMean h0 hu).tendsto_lim ⟨0, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact div_nonneg (lineMean_mem h0 hu (Nat.cast_nonneg n)).1 (Nat.cast_nonneg n)

/-- **The mean rise divided by the time converges to the speed.** -/
theorem tendsto_lineMean_div (h0 : 0 ≤ u) (hu : u ≤ K) :
    Tendsto (fun t : ℝ ↦ lineMean K t u / t) atTop (𝓝 (speed K u)) := by
  have h1 : Tendsto (fun t : ℝ ↦ lineMean K (⌊t⌋₊ : ℝ) u / t) atTop (𝓝 (speed K u)) := by
    have h2 := ((tendsto_lineMean_nat h0 hu).comp (tendsto_nat_floor_atTop (α := ℝ))).mul
      (tendsto_nat_floor_div_atTop (R := ℝ))
    rw [mul_one] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have h3 : 1 ≤ ⌊t⌋₊ := Nat.le_floor (by rwa [Nat.cast_one])
    have h4 : (⌊t⌋₊ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    change lineMean K (⌊t⌋₊ : ℝ) u / (⌊t⌋₊ : ℝ) * ((⌊t⌋₊ : ℝ) / t) = _
    exact div_mul_div_cancel₀ h4
  have h2 : Tendsto (fun t : ℝ ↦ lineMean K (⌊t⌋₊ : ℝ) u / t + t⁻¹) atTop (𝓝 (speed K u)) := by
    have h3 := h1.add (tendsto_inv_atTop_zero (𝕜 := ℝ))
    rwa [add_zero] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have ht0 : 0 ≤ t := zero_le_one.trans ht
    exact div_le_div_of_nonneg_right
      (lineMean_time h0 hu (Nat.cast_nonneg _) (Nat.floor_le ht0)).1 ht0
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have ht0 : 0 ≤ t := zero_le_one.trans ht
    have h3 := (lineMean_time h0 hu (Nat.cast_nonneg _) (Nat.floor_le ht0)).2
    have h4 := (Nat.lt_floor_add_one t).le
    have h5 : lineMean K t u ≤ lineMean K (⌊t⌋₊ : ℝ) u + 1 := by linarith
    refine (div_le_div_of_nonneg_right h5 ht0).trans (le_of_eq ?_)
    rw [add_div, one_div]

theorem lineMean_nat_mul_le (h0 : 0 ≤ u) (hu : u ≤ K) {T : ℝ} (hT : 0 ≤ T) (n : ℕ) :
    lineMean K (n * T) u ≤ n * lineMean K T u := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_mul, zero_mul]
    exact (lineMean_mem h0 hu le_rfl).2
  | succ n ih =>
    have h1 : ((n + 1 : ℕ) : ℝ) * T = n * T + T := by
      push_cast
      ring
    have h2 : ((n + 1 : ℕ) : ℝ) * lineMean K T u = n * lineMean K T u + lineMean K T u := by
      push_cast
      ring
    rw [h1, h2]
    exact (lineMean_add_le h0 hu (mul_nonneg (Nat.cast_nonneg n) hT) hT).trans (by linarith)

/-- **At every time the mean rise is at least the one of the constant speed.** -/
theorem mul_speed_le (h0 : 0 ≤ u) (hu : u ≤ K) {T : ℝ} (hT : 0 ≤ T) :
    T * speed K u ≤ lineMean K T u := by
  rcases hT.eq_or_lt with rfl | hT0
  · rw [zero_mul]
    exact (lineMean_mem h0 hu le_rfl).1
  · have h1 := (tendsto_lineMean_div h0 hu).comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hT0)
    have h2 : speed K u ≤ lineMean K T u / T := by
      refine le_of_tendsto h1 (eventually_atTop.2 ⟨1, fun n hn ↦ ?_⟩)
      have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
      change lineMean K (n * T) u / (n * T) ≤ lineMean K T u / T
      rw [div_le_div_iff₀ (mul_pos hn0 hT0) hT0]
      have h3 := mul_le_mul_of_nonneg_right (lineMean_nat_mul_le h0 hu hT n) hT
      linarith
    rw [mul_comm]
    exact (le_div_iff₀ hT0).1 h2

theorem speed_nonneg (h0 : 0 ≤ u) (hu : u ≤ K) : 0 ≤ speed K u :=
  ge_of_tendsto' (tendsto_lineMean_nat h0 hu) fun n ↦
    div_nonneg (lineMean_mem h0 hu (Nat.cast_nonneg n)).1 (Nat.cast_nonneg n)

/-- **The speed is a concave function of the slope.** -/
theorem concaveOn_speed : ConcaveOn ℝ (Set.Icc 0 K) (speed K) := by
  refine ⟨convex_Icc 0 K, fun u hu v hv a b ha hb hab ↦ ?_⟩
  have h1 : a * u + b * v ∈ Set.Icc 0 K := (convex_Icc 0 K) hu hv ha hb hab
  change a * speed K u + b * speed K v ≤ speed K (a * u + b * v)
  refine le_of_tendsto_of_tendsto (((tendsto_lineMean_div hu.1 hu.2).const_mul a).add
    ((tendsto_lineMean_div hv.1 hv.2).const_mul b)) (tendsto_lineMean_div h1.1 h1.2) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have h2 := (concaveOn_lineMean (K := K) ht).2 hu hv ha hb hab
  have h3 := div_le_div_of_nonneg_right h2 ht
  refine (le_of_eq ?_).trans h3
  simp only [smul_eq_mul]
  ring

end KExclusionFlux.KExclusion
