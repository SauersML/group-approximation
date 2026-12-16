/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GroupApproximation.HaglundCat0Group.Defs
public import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Tactic

/-!
# CAT(0) spaces through the inequality of Stewart

A geodesic space is CAT(0) if and only if `Stewart` holds: for a point `x` that divides `[q, r]` in
the ratio `t : 1 - t`,

`d(p, x)² ≤ (1 - t) d(p, q)² + t d(p, r)² - t (1 - t) d(q, r)²`.

In the Euclidean plane this is an equality. The inequality passes to `ℓ²` products, and it follows
from the four-point condition of trees.
-/

@[expose] public section

set_option autoImplicit false

namespace HaglundCat0Group

/-- Any two points are joined by a geodesic. -/
def IsGeodesic (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ p q : X, ∃ c : ℝ → X, c 0 = p ∧ c (dist p q) = q ∧
    ∀ s ∈ Set.Icc 0 (dist p q), ∀ t ∈ Set.Icc 0 (dist p q), dist (c s) (c t) = |s - t|

/-- The inequality of Stewart. -/
def Stewart (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ (p q r x : X) (t : ℝ), 0 ≤ t → t ≤ 1 →
    dist q x = t * dist q r → dist x r = (1 - t) * dist q r →
    dist p x ^ 2 ≤ (1 - t) * dist p q ^ 2 + t * dist p r ^ 2 - t * (1 - t) * dist q r ^ 2

/-- The four-point condition: among the three sums of opposite distances of four points, none is
larger than both others. -/
def FourPoint (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ x y z w : X, dist x y + dist z w ≤ max (dist x z + dist y w) (dist x w + dist y z)

/-! ### Real numbers -/

theorem exists_param {a b D : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = D) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ a = t * D ∧ b = (1 - t) * D := by
  have hD : 0 ≤ D := by linarith
  rcases hD.eq_or_lt with h0 | h0
  · exact ⟨0, le_rfl, zero_le_one, by linarith, by linarith⟩
  · have e : a / D * D = a := div_mul_cancel₀ a h0.ne'
    exact ⟨a / D, div_nonneg ha hD, (div_le_one h0).mpr (by linarith), e.symm, by
      rw [sub_mul, one_mul, e]; linarith⟩

theorem eq_abs_of_sq {a b : ℝ} (ha : 0 ≤ a) (h : a ^ 2 = b ^ 2) : a = |b| := by
  rw [← abs_of_nonneg ha]
  exact (sq_eq_sq_iff_abs_eq_abs a b).mp h

theorem eq_of_sq_add_sq {a b u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (ha : u ≤ a) (hb : v ≤ b)
    (h : a ^ 2 + b ^ 2 = u ^ 2 + v ^ 2) : a = u ∧ b = v := by
  have h1 : u ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ hu ha 2
  have h2 : v ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hv hb 2
  constructor
  · by_contra hne
    have h3 : u ^ 2 < a ^ 2 := pow_lt_pow_left₀ (lt_of_le_of_ne ha (Ne.symm hne)) hu two_ne_zero
    linarith
  · by_contra hne
    have h3 : v ^ 2 < b ^ 2 := pow_lt_pow_left₀ (lt_of_le_of_ne hb (Ne.symm hne)) hv two_ne_zero
    linarith

/-- Equality in the triangle inequality of the plane, for nonnegative coordinates. -/
theorem prod_param {a₁ a₂ b₁ b₂ d₁ d₂ t : ℝ} (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂)
    (h₁ : d₁ ≤ a₁ + b₁) (h₂ : d₂ ≤ a₂ + b₂) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (ha : a₁ ^ 2 + a₂ ^ 2 = t ^ 2 * (d₁ ^ 2 + d₂ ^ 2))
    (hb : b₁ ^ 2 + b₂ ^ 2 = (1 - t) ^ 2 * (d₁ ^ 2 + d₂ ^ 2)) :
    (a₁ = t * d₁ ∧ a₂ = t * d₂) ∧ (b₁ = (1 - t) * d₁ ∧ b₂ = (1 - t) * d₂) := by
  have hs : 0 ≤ 1 - t := by linarith
  have s₁ : d₁ ^ 2 ≤ (a₁ + b₁) ^ 2 := pow_le_pow_left₀ hd₁ h₁ 2
  have s₂ : d₂ ^ 2 ≤ (a₂ + b₂) ^ 2 := pow_le_pow_left₀ hd₂ h₂ 2
  have hab : t * (1 - t) * (d₁ ^ 2 + d₂ ^ 2) ≤ a₁ * b₁ + a₂ * b₂ := by nlinarith
  have hz : ((1 - t) * a₁ - t * b₁) ^ 2 + ((1 - t) * a₂ - t * b₂) ^ 2 ≤ 0 := by
    have e : ((1 - t) * a₁ - t * b₁) ^ 2 + ((1 - t) * a₂ - t * b₂) ^ 2 =
        (1 - t) ^ 2 * (a₁ ^ 2 + a₂ ^ 2) + t ^ 2 * (b₁ ^ 2 + b₂ ^ 2) -
          2 * (t * (1 - t) * (a₁ * b₁ + a₂ * b₂)) := by ring
    have k := mul_le_mul_of_nonneg_left hab (mul_nonneg ht0 hs)
    rw [e, ha, hb]
    linarith
  have z₁ : (1 - t) * a₁ - t * b₁ = 0 := by
    have : ((1 - t) * a₁ - t * b₁) ^ 2 = 0 :=
      le_antisymm (by linarith [sq_nonneg ((1 - t) * a₂ - t * b₂)]) (sq_nonneg _)
    exact pow_eq_zero_iff two_ne_zero |>.mp this
  have z₂ : (1 - t) * a₂ - t * b₂ = 0 := by
    have : ((1 - t) * a₂ - t * b₂) ^ 2 = 0 :=
      le_antisymm (by linarith [sq_nonneg ((1 - t) * a₁ - t * b₁)]) (sq_nonneg _)
    exact pow_eq_zero_iff two_ne_zero |>.mp this
  have t₁ := mul_le_mul_of_nonneg_left h₁ ht0
  have t₂ := mul_le_mul_of_nonneg_left h₂ ht0
  have r₁ := mul_le_mul_of_nonneg_left h₁ hs
  have r₂ := mul_le_mul_of_nonneg_left h₂ hs
  constructor
  · exact eq_of_sq_add_sq (mul_nonneg ht0 hd₁) (mul_nonneg ht0 hd₂) (by linarith) (by linarith)
      (by rw [ha]; ring)
  · exact eq_of_sq_add_sq (mul_nonneg hs hd₁) (mul_nonneg hs hd₂) (by linarith) (by linarith)
      (by rw [hb]; ring)

/-! ### Inner product spaces -/

section Inner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem stewart_identity (p q r : E) (t : ℝ) :
    ‖p - ((1 - t) • q + t • r)‖ ^ 2 =
      (1 - t) * ‖p - q‖ ^ 2 + t * ‖p - r‖ ^ 2 - t * (1 - t) * ‖q - r‖ ^ 2 := by
  have h1 : p - ((1 - t) • q + t • r) = (1 - t) • (p - q) + t • (p - r) := by module
  have h2 : q - r = (p - r) - (p - q) := by abel
  rw [h1, h2]
  generalize p - q = u
  generalize p - r = v
  rw [norm_add_sq_real, norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right,
    norm_smul, norm_smul, real_inner_comm u v, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs]
  ring

theorem eq_combination (q r x : E) (t : ℝ) (h1 : dist q x = t * dist q r)
    (h2 : dist x r = (1 - t) * dist q r) : x = (1 - t) • q + t • r := by
  have h := stewart_identity x q r t
  rw [← dist_eq_norm x q, ← dist_eq_norm x r, ← dist_eq_norm q r, dist_comm x q, h1, h2] at h
  have h0 : ‖x - ((1 - t) • q + t • r)‖ ^ 2 = 0 := by rw [h]; ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h0))

theorem stewart_eq (p q r x : E) (t : ℝ) (h1 : dist q x = t * dist q r)
    (h2 : dist x r = (1 - t) * dist q r) :
    dist p x ^ 2 = (1 - t) * dist p q ^ 2 + t * dist p r ^ 2 - t * (1 - t) * dist q r ^ 2 := by
  have h := stewart_identity p q r t
  rw [← eq_combination q r x t h1 h2] at h
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, dist_eq_norm]
  exact h

variable (E) in
theorem stewart_of_inner : Stewart E :=
  fun p q r x t _ _ h1 h2 => (stewart_eq p q r x t h1 h2).le

variable (E) in
theorem isGeodesic_of_normed : IsGeodesic E := by
  intro p q
  rcases eq_or_ne p q with rfl | hne
  · refine ⟨fun _ => p, rfl, rfl, ?_⟩
    intro s hs t ht
    rw [dist_self] at hs ht
    rw [dist_self, le_antisymm hs.2 hs.1, le_antisymm ht.2 ht.1, sub_self, abs_zero]
  · have hD : 0 < dist p q := dist_pos.mpr hne
    refine ⟨fun s => p + (s / dist p q) • (q - p), by simp, ?_, ?_⟩
    · change p + (dist p q / dist p q) • (q - p) = q
      rw [div_self hD.ne', one_smul, add_sub_cancel]
    · intro s _ t _
      change dist (p + (s / dist p q) • (q - p)) (p + (t / dist p q) • (q - p)) = |s - t|
      rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, ← dist_eq_norm q p, dist_comm q p,
        ← sub_div, Real.norm_eq_abs, abs_div, abs_of_pos hD, div_mul_cancel₀ _ hD.ne']

end Inner

/-! ### The comparison triangle -/

theorem plane_dist (a b c d : ℝ) :
    dist (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) !₂[c, d] = √((a - c) ^ 2 + (b - d) ^ 2) := by
  rw [EuclideanSpace.dist_eq]
  simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]

/-- Three numbers that satisfy the triangle inequalities are the sides of a triangle in the
plane. -/
theorem exists_triangle {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h1 : a ≤ b + c)
    (h2 : b ≤ a + c) (h3 : c ≤ a + b) :
    ∃ p q r : EuclideanSpace ℝ (Fin 2), dist p q = a ∧ dist p r = b ∧ dist q r = c := by
  rcases ha.eq_or_lt with h0 | h0
  · have hbc : b = c := by linarith
    refine ⟨!₂[0, 0], !₂[0, 0], !₂[b, 0], ?_, ?_, ?_⟩
    · rw [dist_self]; exact h0
    · rw [plane_dist, show ((0 : ℝ) - b) ^ 2 + (0 - 0) ^ 2 = b ^ 2 by ring, Real.sqrt_sq hb]
    · rw [plane_dist, show ((0 : ℝ) - b) ^ 2 + (0 - 0) ^ 2 = b ^ 2 by ring, Real.sqrt_sq hb, hbc]
  · obtain ⟨u, hu⟩ : ∃ u : ℝ, u * (2 * a) = a ^ 2 + b ^ 2 - c ^ 2 :=
      ⟨(a ^ 2 + b ^ 2 - c ^ 2) / (2 * a), div_mul_cancel₀ _ (by positivity)⟩
    have k1 : 0 ≤ (c + a - b) * (c - a + b) := mul_nonneg (by linarith) (by linarith)
    have k2 : 0 ≤ (a + b - c) * (a + b + c) := mul_nonneg (by linarith) (by linarith)
    have k3 : u ≤ b := by
      by_contra hlt
      have : b * (2 * a) < u * (2 * a) := mul_lt_mul_of_pos_right (not_le.mp hlt) (by positivity)
      nlinarith
    have k4 : -b ≤ u := by
      by_contra hlt
      have : u * (2 * a) < -b * (2 * a) := mul_lt_mul_of_pos_right (not_le.mp hlt) (by positivity)
      nlinarith
    have k5 : 0 ≤ b ^ 2 - u ^ 2 := by nlinarith
    have k6 : √(b ^ 2 - u ^ 2) ^ 2 = b ^ 2 - u ^ 2 := Real.sq_sqrt k5
    refine ⟨!₂[0, 0], !₂[a, 0], !₂[u, √(b ^ 2 - u ^ 2)], ?_, ?_, ?_⟩
    · rw [plane_dist, show ((0 : ℝ) - a) ^ 2 + (0 - 0) ^ 2 = a ^ 2 by ring, Real.sqrt_sq ha]
    · rw [plane_dist, show ((0 : ℝ) - u) ^ 2 + (0 - √(b ^ 2 - u ^ 2)) ^ 2 =
        u ^ 2 + √(b ^ 2 - u ^ 2) ^ 2 by ring, k6, add_sub_cancel, Real.sqrt_sq hb]
    · rw [plane_dist, show (a - u) ^ 2 + (0 - √(b ^ 2 - u ^ 2)) ^ 2 =
        a ^ 2 - u * (2 * a) + u ^ 2 + √(b ^ 2 - u ^ 2) ^ 2 by ring, k6, hu,
        show a ^ 2 - (a ^ 2 + b ^ 2 - c ^ 2) + u ^ 2 + (b ^ 2 - u ^ 2) = c ^ 2 by ring,
        Real.sqrt_sq hc]

/-! ### CAT(0) and Stewart -/

section Cat0

variable {X : Type*} [MetricSpace X]

theorem isCAT0_of_stewart (hg : IsGeodesic X) (hs : Stewart X) : IsCAT0 X where
  geodesic := hg
  comparison := by
    intro p q r x y p' q' r' x' y' hpq hpr hqr hx hx1 hx2 hy hy1 hy2
    obtain ⟨s, hs0, hs1, hsx, hsq⟩ := exists_param dist_nonneg dist_nonneg hx
    obtain ⟨t, ht0, ht1, hty, htr⟩ := exists_param dist_nonneg dist_nonneg hy
    have e1 := hs x p r y t ht0 ht1 hty htr
    have e2 := hs r p q x s hs0 hs1 hsx hsq
    have f1 := stewart_eq x' p' r' y' t (by rw [hy1, hty, hpr]) (by rw [hy2, htr, hpr])
    have f2 := stewart_eq r' p' q' x' s (by rw [hx1, hsx, hpq]) (by rw [hx2, hsq, hpq])
    rw [dist_comm x' p', hx1, hpr] at f1
    rw [dist_comm r' p', hpr, dist_comm r' q', hqr, hpq, dist_comm r' x'] at f2
    rw [dist_comm x p] at e1
    rw [dist_comm r p, dist_comm r q, dist_comm r x] at e2
    have h2 : dist x r ^ 2 ≤ dist x' r' ^ 2 := by rw [f2]; exact e2
    have h3 := mul_le_mul_of_nonneg_left h2 ht0
    have h4 : dist x y ^ 2 ≤ dist x' y' ^ 2 := by linarith
    exact (pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).mp h4

theorem IsCAT0.stewart (h : IsCAT0 X) : Stewart X := by
  intro p q r x t ht0 ht1 h1 h2
  obtain ⟨q', r', p', e1, e2, e3⟩ := exists_triangle (dist_nonneg (x := q) (y := r))
    (dist_nonneg (x := q) (y := p)) (dist_nonneg (x := r) (y := p))
    (by rw [dist_comm r p]; exact dist_triangle q p r) (dist_triangle q r p)
    (by rw [dist_comm q r]; exact dist_triangle r q p)
  have g1 : dist q' ((1 - t) • q' + t • r') = t * dist q' r' := by
    rw [dist_eq_norm, show q' - ((1 - t) • q' + t • r') = t • (q' - r') by module, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg ht0, dist_eq_norm]
  have g2 : dist ((1 - t) • q' + t • r') r' = (1 - t) * dist q' r' := by
    rw [dist_eq_norm, show (1 - t) • q' + t • r' - r' = (1 - t) • (q' - r') by module, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (by linarith), dist_eq_norm]
  have k := h.comparison q r p x p q' r' p' ((1 - t) • q' + t • r') p' e1 e2 e3
    (by rw [h1, h2]; ring) (by rw [g1, e1, h1]) (by rw [g2, e1, h2])
    (by rw [dist_self, add_zero]) e2 (by rw [dist_self, dist_self])
  have k2 : dist x p ^ 2 ≤ dist ((1 - t) • q' + t • r') p' ^ 2 := pow_le_pow_left₀ dist_nonneg k 2
  have k3 := stewart_eq p' q' r' _ t g1 g2
  rw [dist_comm p' q', e2, dist_comm p' r', e3, e1] at k3
  rw [dist_comm p x, dist_comm p q, dist_comm p r, ← k3, dist_comm p']
  exact k2

theorem IsCAT0.exists_midpoint (h : IsCAT0 X) (q r : X) :
    ∃ m : X, dist q m = 1 / 2 * dist q r ∧ dist m r = (1 - 1 / 2) * dist q r := by
  obtain ⟨c, h0, h1, hc⟩ := h.geodesic q r
  have hD : 0 ≤ dist q r := dist_nonneg
  have m0 : (0 : ℝ) ∈ Set.Icc 0 (dist q r) := ⟨le_rfl, hD⟩
  have m1 : dist q r ∈ Set.Icc 0 (dist q r) := ⟨hD, le_rfl⟩
  have m2 : 1 / 2 * dist q r ∈ Set.Icc 0 (dist q r) := ⟨by linarith, by linarith⟩
  refine ⟨c (1 / 2 * dist q r), ?_, ?_⟩
  · have e := hc 0 m0 _ m2
    rw [h0, zero_sub, abs_neg, abs_of_nonneg m2.1] at e
    exact e
  · have e := hc _ m2 _ m1
    rw [h1, abs_of_nonpos (by linarith)] at e
    rw [e]
    ring

end Cat0

/-! ### Products -/

section Prod

variable {X Y : Type*}

theorem l2_dist_sq [PseudoMetricSpace X] [PseudoMetricSpace Y] (x y : WithLp 2 (X × Y)) :
    dist x y ^ 2 = dist x.fst y.fst ^ 2 + dist x.snd y.snd ^ 2 := by
  have h2 : (2 : ENNReal).toReal = 2 := by simp
  have h0 : 0 ≤ dist x.fst y.fst ^ 2 + dist x.snd y.snd ^ 2 := by positivity
  rw [WithLp.prod_dist_eq_add (by rw [h2]; norm_num), h2, Real.rpow_two, Real.rpow_two,
    ← Real.sqrt_eq_rpow, Real.sq_sqrt h0]

theorem stewart_prod [MetricSpace X] [MetricSpace Y] (hX : Stewart X) (hY : Stewart Y) :
    Stewart (WithLp 2 (X × Y)) := by
  intro p q r x t h0 h1 hq hr
  have D := l2_dist_sq q r
  have A : dist q.fst x.fst ^ 2 + dist q.snd x.snd ^ 2 =
      t ^ 2 * (dist q.fst r.fst ^ 2 + dist q.snd r.snd ^ 2) := by
    rw [← l2_dist_sq q x, ← l2_dist_sq q r, hq, mul_pow]
  have B : dist x.fst r.fst ^ 2 + dist x.snd r.snd ^ 2 =
      (1 - t) ^ 2 * (dist q.fst r.fst ^ 2 + dist q.snd r.snd ^ 2) := by
    rw [← l2_dist_sq x r, ← l2_dist_sq q r, hr, mul_pow]
  obtain ⟨⟨a1, a2⟩, b1, b2⟩ := prod_param dist_nonneg dist_nonneg
    (dist_triangle q.fst x.fst r.fst) (dist_triangle q.snd x.snd r.snd) h0 h1 A B
  have e1 := hX p.fst q.fst r.fst x.fst t h0 h1 a1 b1
  have e2 := hY p.snd q.snd r.snd x.snd t h0 h1 a2 b2
  rw [l2_dist_sq p x, l2_dist_sq p q, l2_dist_sq p r, D]
  linarith

theorem isGeodesic_prod [MetricSpace X] [MetricSpace Y] (hX : IsGeodesic X) (hY : IsGeodesic Y) :
    IsGeodesic (WithLp 2 (X × Y)) := by
  intro p q
  rcases eq_or_ne p q with rfl | hne
  · refine ⟨fun _ => p, rfl, rfl, ?_⟩
    intro s hs t ht
    rw [dist_self] at hs ht
    rw [dist_self, le_antisymm hs.2 hs.1, le_antisymm ht.2 ht.1, sub_self, abs_zero]
  · have hD : 0 < dist p q := dist_pos.mpr hne
    have hsq := l2_dist_sq p q
    obtain ⟨c, c0, c1, hc⟩ := hX p.fst q.fst
    obtain ⟨d, d0, d1, hd⟩ := hY p.snd q.snd
    have cancel : ∀ x : ℝ, dist p q * (x / dist p q) = x := fun x => mul_div_cancel₀ x hD.ne'
    have mem : ∀ x : ℝ, 0 ≤ x → ∀ s ∈ Set.Icc 0 (dist p q), s * (x / dist p q) ∈ Set.Icc 0 x := by
      intro x hx s hs
      have hx' : 0 ≤ x / dist p q := div_nonneg hx hD.le
      refine ⟨mul_nonneg hs.1 hx', ?_⟩
      calc s * (x / dist p q) ≤ dist p q * (x / dist p q) := mul_le_mul_of_nonneg_right hs.2 hx'
        _ = x := cancel x
    refine ⟨fun s => WithLp.toLp 2 (c (s * (dist p.fst q.fst / dist p q)),
      d (s * (dist p.snd q.snd / dist p q))), ?_, ?_, ?_⟩
    · change WithLp.toLp 2 (c (0 * _), d (0 * _)) = p
      rw [zero_mul, zero_mul, c0, d0]
      rfl
    · change WithLp.toLp 2 (c (dist p q * _), d (dist p q * _)) = q
      rw [cancel, cancel, c1, d1]
      rfl
    · intro s hs t ht
      have e := l2_dist_sq (WithLp.toLp 2 (c (s * (dist p.fst q.fst / dist p q)),
        d (s * (dist p.snd q.snd / dist p q)))) (WithLp.toLp 2
        (c (t * (dist p.fst q.fst / dist p q)), d (t * (dist p.snd q.snd / dist p q))))
      change _ = dist (c _) (c _) ^ 2 + dist (d _) (d _) ^ 2 at e
      rw [hc _ (mem _ dist_nonneg s hs) _ (mem _ dist_nonneg t ht),
        hd _ (mem _ dist_nonneg s hs) _ (mem _ dist_nonneg t ht), sq_abs, sq_abs,
        ← sub_mul, ← sub_mul, mul_pow, mul_pow, ← mul_add, div_pow, div_pow, ← add_div, ← hsq,
        div_self (pow_ne_zero 2 hD.ne'), mul_one] at e
      exact eq_abs_of_sq dist_nonneg e

end Prod

/-! ### Trees -/

theorem stewart_of_fourPoint {X : Type*} [PseudoMetricSpace X] (h : FourPoint X) : Stewart X := by
  intro p q r x t ht0 ht1 h1 h2
  have hs : 0 ≤ 1 - t := by linarith
  have t1 : dist p q ≤ dist p r + dist q r := by
    have := dist_triangle p r q
    rwa [dist_comm r q] at this
  have t2 : dist q r ≤ dist p q + dist p r := by
    have := dist_triangle q p r
    rwa [dist_comm q p] at this
  have t3 : dist p r ≤ dist p q + dist q r := dist_triangle p q r
  have hd : 0 ≤ dist p x := dist_nonneg
  rcases le_max_iff.mp (h p x q r) with k | k
  · rw [h2] at k
    have k1 : dist p x ^ 2 ≤ (dist p q - t * dist q r) ^ 2 := pow_le_pow_left₀ hd (by linarith) 2
    have k2 : 0 ≤ t * ((dist p r - dist p q + dist q r) * (dist p r + dist p q - dist q r)) :=
      mul_nonneg ht0 (mul_nonneg (by linarith) (by linarith))
    linarith
  · rw [dist_comm x q, h1] at k
    have k1 : dist p x ^ 2 ≤ (dist p r - (1 - t) * dist q r) ^ 2 :=
      pow_le_pow_left₀ hd (by linarith) 2
    have k2 : 0 ≤ (1 - t) * ((dist p q - dist p r + dist q r) * (dist p q + dist p r - dist q r)) :=
      mul_nonneg hs (mul_nonneg (by linarith) (by linarith))
    linarith

end HaglundCat0Group
