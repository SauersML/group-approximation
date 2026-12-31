/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Ch2.Short

/-!
# Chapter 2, §2: the first bound of Lemma 2.1

For two rectangles of half side `s / 256` along the line of their centres and `C₀ W_s` across, the
largest of `|T(v, w) - |v - w||` has norm at most `C Q_s`.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Metric Filter Real
open scoped ENNReal Topology

namespace ProximityRoutesKPZ
namespace Ch2

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {ω : Ω → Set ℂ}
  {E : Set ℂ → ℂ → ℂ → Prop} {V : Set ℂ} {μ α L A : ℝ}

/-- The difference between the cost and the distance has a bounded norm, plus one. -/
lemma Qs_pos (hL : 0 < L) (hA : 0 < A) {s : ℝ} (hs : 0 < s) : 0 < Qs α L A s :=
  mul_pos (rpow_pos_of_pos (div_pos hs hL) _) hA

/-- **The first bound of Lemma 2.1.** -/
theorem exists_first_bound (E : Set ℂ → ℂ → ℂ → Prop) (hE : IsNetworkRule E) (α : ℝ) (hα : 0 < α)
    (hα3 : α ≤ 1 / 3) (C0 : ℝ) (hC0 : 1 ≤ C0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ω : Ω → Set ℂ), IsPoissonProcess P ω → ∀ μ : ℝ, 1 ≤ μ → ∀ L A : ℝ,
        Setting E μ P ω α L A → ∀ (x f : ℂ), ‖f‖ = 1 → ∀ s : ℝ, 256 ≤ s → 9 / 8 * s ≤ L →
          ∃ Z : Ω → ℝ, ExpBound P Z (C * Qs α L A s) ∧
            ∀ᵐ a ∂P, ∀ a1 b1 a2 b2 : ℝ, |a1| ≤ s / 256 → |b1| ≤ C0 * √(s * Qs α L A s) →
              |a2| ≤ s / 256 → |b2| ≤ C0 * √(s * Qs α L A s) →
              (nearest (ω a) (x + f * ⟨a1, b1⟩)).Subsingleton →
              (nearest (ω a) (x + f * ⟨s + a2, b2⟩)).Subsingleton →
              |cst E μ (ω a) (x + f * ⟨a1, b1⟩) (x + f * ⟨s + a2, b2⟩)
                - dist (x + f * ⟨a1, b1⟩) (x + f * ⟨s + a2, b2⟩)| ≤ Z a := by
  obtain ⟨C1, hC1, hsh⟩ := exists_short.{u} E hE α hα hα3
  obtain ⟨C2, hC2, hdb⟩ := exists_dist_bound.{u} E hE α hα.le
  set D : ℝ := 16 * C0 with hD
  set K : ℝ := C1 * D ^ 2 + 2 * C0 ^ 2 + 1 with hK
  have hK0 : 0 < K := by positivity
  set C : ℝ := 2 * (8 * K) + 4 * (2 * C2) + 4 * C1 with hC
  refine ⟨C, by positivity, fun Ω _ P _ ω hω μ hμ L A hS x f hf s hs hsL => ?_⟩
  have hμ0 : 0 < μ := one_pos.trans_le hμ
  have hL0 : 0 < L := one_pos.trans_le hS.one_le
  have hA0 : 0 < A := (rpow_pos_of_pos hL0 _).trans_le hS.rpow_le
  have hs0 : (0 : ℝ) < s := by linarith
  set Q : ℝ := Qs α L A s with hQ
  have hQ1 : 1 ≤ Q :=
    (one_le_rpow (by linarith : (1 : ℝ) ≤ s) hα.le).trans (rpow_le_Qs hL0 hS.rpow_le hs0.le)
  have hQ0 : 0 < Q := one_pos.trans_le hQ1
  set t : ℝ := s / 16 with ht
  have ht16 : 16 ≤ t := by rw [ht]; linarith
  have htL : t ≤ L := by rw [ht]; linarith
  have ht0 : 0 < t := by linarith
  set W : ℝ := √(s * Q) with hW
  have hW2 : W ^ 2 = s * Q := sq_sqrt (by positivity)
  have hW0 : 0 ≤ W := sqrt_nonneg _
  have hQt : Qs α L A t ≤ Q := Qs_mono hα.le hL0 hA0.le ht0.le (by rw [ht]; linarith)
  have hQt0 : 0 < Qs α L A t := Qs_pos hL0 hA0 ht0
  -- the width of the connections
  have hwidth : |(0 : ℝ)| + C0 * W ≤ D * √(t * Qs α L A t) := by
    rw [abs_zero, zero_add]
    have h1 : Q / 16 ≤ Qs α L A t := by
      have e : t = 1 / 16 * s := by rw [ht]; ring
      rw [e, Qs_mul hL0 (by norm_num) hs0.le, ← hQ]
      have h2 : (1 / 16 : ℝ) ≤ (1 / 16 : ℝ) ^ α := by
        have := rpow_le_rpow_of_exponent_ge (show (0 : ℝ) < 1 / 16 by norm_num) (by norm_num)
          (show α ≤ 1 by linarith)
        rwa [rpow_one] at this
      have := mul_le_mul_of_nonneg_right h2 hQ0.le
      linarith
    have h3 : W / 16 ≤ √(t * Qs α L A t) := by
      refine le_sqrt_of_sq_le ?_
      have h4 := mul_le_mul_of_nonneg_left h1 ht0.le
      have e : (W / 16) ^ 2 = t * (Q / 16) := by rw [div_pow, hW2, ht]; ring
      rw [e]
      exact h4
    have h5 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ D by positivity)
    have e : D * (W / 16) = C0 * W := by rw [hD]; ring
    linarith
  have hD1 : 1 ≤ D := by rw [hD]; linarith
  -- the four connections
  have conn : ∀ (y e : ℂ), ‖e‖ = 1 → ∃ U : Ω → ℝ, ExpBound P U (C1 * Q) ∧
      ∀ᵐ a ∂P, ∀ a' b' : ℝ, |a'| ≤ s / 256 → |b'| ≤ C0 * W →
        cst E μ (ω a) y (y + e * ⟨t + a', b'⟩) - (t + a') ≤ C1 * D ^ 2 * Q + U a := by
    intro y e he
    obtain ⟨U, hU, h⟩ := hsh Ω P ω hω μ hμ L A hS y e he t (s / 256) (C0 * W) 0 D ht16 htL
      (by positivity) (le_of_eq (by rw [ht]; ring)) (by positivity) hD1 hwidth
    refine ⟨U, hU.mono (mul_le_mul_of_nonneg_left hQt hC1.le), h.mono fun a ha a' b' h1 h2 => ?_⟩
    have := ha a' b' h1 h2
    rw [zero_add] at this
    refine this.trans (add_le_add ?_ le_rfl)
    exact mul_le_mul_of_nonneg_left hQt (by positivity)
  have hfm : ‖-f‖ = 1 := by rw [norm_neg, hf]
  set v0 : ℂ := x + f * ((-t : ℝ) : ℂ) with hv0
  set w0 : ℂ := x + f * ((s + t : ℝ) : ℂ) with hw0
  set v1 : ℂ := x + f * ((t : ℝ) : ℂ) with hv1
  set w1 : ℂ := x + f * ((s - t : ℝ) : ℂ) with hw1
  obtain ⟨U1, hU1, h1⟩ := conn v0 f hf
  obtain ⟨U2, hU2, h2⟩ := conn w0 (-f) hfm
  obtain ⟨U3, hU3, h3⟩ := conn v1 (-f) hfm
  obtain ⟨U4, hU4, h4⟩ := conn w1 f hf
  have axis : ∀ p q : ℝ, dist (x + f * ((p : ℝ) : ℂ)) (x + f * ((q : ℝ) : ℂ)) = |p - q| := by
    intro p q
    rw [norm_unit_mul hf, ← Complex.ofReal_sub, Complex.norm_real, norm_eq_abs]
  have hd0 : dist v0 w0 = 9 / 8 * s := by
    rw [hv0, hw0, axis, abs_sub_comm, abs_of_nonneg (by rw [ht]; linarith)]
    rw [ht]; ring
  have hd1 : dist v1 w1 = 7 / 8 * s := by
    rw [hv1, hw1, axis, abs_sub_comm, abs_of_nonneg (by rw [ht]; linarith)]
    rw [ht]; ring
  have mid : ∀ (p q : ℂ) (d : ℝ), dist p q = d → 0 < d → d ≤ 9 / 8 * s →
      ExpBound P (fun a => cst E μ (ω a) p q - d) (C2 * (3 * Q)) := by
    intro p q d hd hd0' hds
    have h := hdb Ω P ω hω μ hμ L A hS p q (by rw [hd]; exact hds.trans hsL)
    rw [hd] at h
    refine h.mono (mul_le_mul_of_nonneg_left ?_ hC2.le)
    have h5 : Qs α L A d ≤ Qs α L A (2 * s) :=
      Qs_mono hα.le hL0 hA0.le hd0'.le (by linarith)
    have h6 : Qs α L A (2 * s) ≤ 2 * Q := by
      rw [Qs_mul hL0 two_pos.le hs0.le, ← hQ]
      refine mul_le_mul_of_nonneg_right ?_ hQ0.le
      have := rpow_le_rpow_of_exponent_le one_le_two (show α ≤ 1 by linarith)
      rwa [rpow_one] at this
    linarith
  have m0 := mid v0 w0 _ hd0 (by linarith) le_rfl
  have m1 := mid v1 w1 _ hd1 (by linarith) (by linarith)
  set k : ℝ := 2 * K * Q with hk
  have hk0 : 0 < k := by positivity
  -- the absolute values
  have abs_bound : ∀ {X : Ω → ℝ} {b : ℝ}, ExpBound P X b → ExpBound P (fun a => |X a|) b :=
    fun h => h.mono' (continuous_abs.comp_aestronglyMeasurable h.meas) le_rfl
      (ae_of_all _ fun a => by rw [abs_abs])
  set Z : Ω → ℝ := fun a => k + |U1 a| + |U2 a| + |U3 a| + |U4 a|
    + |cst E μ (ω a) v0 w0 - 9 / 8 * s| + |cst E μ (ω a) v1 w1 - 7 / 8 * s| with hZ
  have hZb : ExpBound P Z (C * Q) := by
    have h := (((((((expBound_const (P := P) (k := k) (b := 8 * K * Q)
      (by rw [abs_of_pos hk0, hk]; exact mul_le_mul_of_nonneg_right (by linarith) hQ0.le)
      (by positivity)).add (abs_bound hU1)).add (abs_bound hU2)).add (abs_bound hU3)).add
      (abs_bound hU4)).add (abs_bound m0)).add (abs_bound m1))
    refine h.mono ?_
    rw [hC]
    have := mul_nonneg hC2.le hQ0.le
    linarith
  refine ⟨Z, hZb, ?_⟩
  filter_upwards [h1, h2, h3, h4, Rate.ae_triangle_sub hω hE, Rate.ae_triangle_all hω hE v1,
    Rate.ae_triangle_all hω hE w1] with a c1 c2 c3 c4 htri t1 t1' a1 b1 a2 b2 ha1 hb1 ha2 hb2
  set v : ℂ := x + f * ⟨a1, b1⟩ with hv
  set w : ℂ := x + f * ⟨s + a2, b2⟩ with hw
  have tri : ∀ (p q y : ℂ), (∀ u z : ℂ, Rate.T E (ω a) u z
      ≤ Rate.T E (ω a) u y + Rate.T E (ω a) y z) →
      cst E μ (ω a) p q ≤ cst E μ (ω a) p y + cst E μ (ω a) y q := by
    intro p q y h
    unfold cst
    rw [← add_div]
    exact div_le_div_of_nonneg_right (h p q) hμ0.le
  have neg_abs : ∀ {p : ℝ}, |p| ≤ s / 256 → |-p| ≤ s / 256 := fun h => by rwa [abs_neg]
  have neg_abs' : ∀ {p : ℝ}, |p| ≤ C0 * W → |-p| ≤ C0 * W := fun h => by rwa [abs_neg]
  have pt : ∀ p q : ℝ, (⟨p, q⟩ : ℂ) = (p : ℂ) + q * Complex.I := fun p q => by
    apply Complex.ext <;> simp
  have E1 : v0 + f * ⟨t + a1, b1⟩ = v := by
    rw [hv0, hv, pt, pt]; push_cast; ring
  have E2 : w0 + -f * ⟨t + -a2, -b2⟩ = w := by
    rw [hw0, hw, pt, pt]; push_cast; ring
  have E3 : v1 + -f * ⟨t + -a1, -b1⟩ = v := by
    rw [hv1, hv, pt, pt]; push_cast; ring
  have E4 : w1 + f * ⟨t + a2, b2⟩ = w := by
    rw [hw1, hw, pt, pt]; push_cast; ring
  have g1 := c1 a1 b1 ha1 hb1
  have g2 := c2 (-a2) (-b2) (neg_abs ha2) (neg_abs' hb2)
  have g3 := c3 (-a1) (-b1) (neg_abs ha1) (neg_abs' hb1)
  have g4 := c4 a2 b2 ha2 hb2
  rw [E1] at g1
  rw [E2] at g2
  rw [E3] at g3
  rw [E4] at g4
  -- the distance
  set p : ℝ := s + a2 - a1 with hp
  have hp2 : s / 2 ≤ p := by
    have := (abs_le.1 ha1).2
    have := (abs_le.1 ha2).1
    linarith
  have hdist : dist v w = ‖(⟨p, b2 - b1⟩ : ℂ)‖ := by
    rw [hv, hw, norm_unit_mul hf]
    rw [← norm_neg]
    congr 1
    apply Complex.ext <;> simp [hp]
  have low : p ≤ dist v w := by
    rw [hdist]
    exact (le_abs_self _).trans (Complex.abs_re_le_norm (⟨p, b2 - b1⟩ : ℂ))
  have up : dist v w ≤ p + 4 * C0 ^ 2 * Q := by
    rw [hdist]
    refine (norm_le_re_add (p := s / 2) (by positivity)
      (show s / 2 ≤ (⟨p, b2 - b1⟩ : ℂ).re from hp2)).trans (add_le_add le_rfl ?_)
    change (b2 - b1) ^ 2 / (2 * (s / 2)) ≤ 4 * C0 ^ 2 * Q
    rw [div_le_iff₀ (by positivity)]
    have h5 : |b2 - b1| ≤ 2 * (C0 * W) := (abs_sub _ _).trans (by linarith)
    have h6 := pow_le_pow_left₀ (abs_nonneg _) h5 2
    rw [sq_abs] at h6
    have e : (2 * (C0 * W)) ^ 2 = 4 * C0 ^ 2 * Q * (2 * (s / 2)) := by
      rw [mul_pow, mul_pow, hW2]; ring
    exact h6.trans_eq e
  -- below
  intro hv1u hw1u
  have low1 : cst E μ (ω a) v0 w0
      ≤ cst E μ (ω a) v0 v + cst E μ (ω a) v w + cst E μ (ω a) w w0 := by
    have s1 := tri v0 w0 v (fun u z => htri u v z hv1u)
    have s2 := tri v w0 w (fun u z => htri u w z hw1u)
    linarith
  have up1 : cst E μ (ω a) v w
      ≤ cst E μ (ω a) v v1 + cst E μ (ω a) v1 w1 + cst E μ (ω a) w1 w := by
    have s1 := tri v w v1 (t1)
    have s2 := tri v1 w w1 (t1')
    linarith
  have c0 : cst E μ (ω a) w w0 = cst E μ (ω a) w0 w := cst_comm hE _ _ _
  have c1' : cst E μ (ω a) v v1 = cst E μ (ω a) v1 v := cst_comm hE _ _ _
  have z0 := neg_abs_le (cst E μ (ω a) v0 w0 - 9 / 8 * s)
  have z1 := le_abs_self (cst E μ (ω a) v1 w1 - 7 / 8 * s)
  have u1 := le_abs_self (U1 a)
  have u2 := le_abs_self (U2 a)
  have u3 := le_abs_self (U3 a)
  have u4 := le_abs_self (U4 a)
  have KQ : C1 * D ^ 2 * Q + 2 * C0 ^ 2 * Q ≤ K * Q := by
    have e : K * Q = C1 * D ^ 2 * Q + 2 * C0 ^ 2 * Q + Q := by rw [hK]; ring
    linarith
  have KQ' : 4 * C0 ^ 2 * Q ≤ 2 * (K * Q) := by
    have : 0 ≤ C1 * D ^ 2 * Q := by positivity
    have e : K * Q = C1 * D ^ 2 * Q + 2 * C0 ^ 2 * Q + Q := by rw [hK]; ring
    linarith
  have ek : k = 2 * (K * Q) := by rw [hk]; ring
  have hC0Q : 0 ≤ C0 ^ 2 * Q := by positivity
  have et : t = s / 16 := ht
  have n0 := abs_nonneg (cst E μ (ω a) v0 w0 - 9 / 8 * s)
  have n1 := abs_nonneg (cst E μ (ω a) v1 w1 - 7 / 8 * s)
  have n2 := abs_nonneg (U1 a)
  have n3 := abs_nonneg (U2 a)
  have n4 := abs_nonneg (U3 a)
  have n5 := abs_nonneg (U4 a)
  rw [abs_le]
  simp only [hZ]
  constructor <;> linarith

end Ch2
end ProximityRoutesKPZ
