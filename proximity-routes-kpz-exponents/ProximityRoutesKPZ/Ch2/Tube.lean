/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Ch2.Lower
public import ProximityRoutesKPZ.Ch2.First

/-!
# Chapter 2, §2: the tube (Lemma 2.2)

Outside an event of probability `≤ C exp (-c H²)`, for all `z` and `z'` within `W` of the two
centres every route between the points nearest to them whose length is within one of the smallest
stays within `H W` of the line through the centres.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Metric Filter Real
open ProximityRoutesKPZ.Grid ProximityRoutesKPZ.Good
open scoped ENNReal Topology

namespace ProximityRoutesKPZ
namespace Ch2

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {ω : Ω → Set ℂ}
  {E : Set ℂ → ℂ → ℂ → Prop} {V : Set ℂ} {μ α L A : ℝ}

/-- The two parts of a route through one of its vertices. -/
lemma split_route {s t : Set ℂ} {l : List ℂ} (hl : Connects E V s t l) {y : ℂ} (hy : y ∈ l) :
    ∃ m1 m2 : List ℂ, Connects E V s {y} m1 ∧ Connects E V {y} t m2 ∧
      pathLength m1 + pathLength m2 = pathLength l := by
  obtain ⟨n, hn, hny⟩ := List.getElem_of_mem hy
  have hg : l.getD n 0 = y := by rw [List.getD_eq_getElem _ _ hn, hny]
  obtain ⟨u, hu, hhead⟩ := hl.head
  obtain ⟨v, hv, hlast⟩ := hl.last
  have h0 : 0 < l.length := by omega
  have e0 : l.getD 0 0 = u := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem h0] at hhead
    rw [List.getD_eq_getElem _ _ h0]
    exact Option.some.inj hhead
  have hm : l.length - 1 < l.length := by omega
  have e1 : l.getD (l.length - 1) 0 = v := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hm] at hlast
    rw [List.getD_eq_getElem _ _ hm]
    exact Option.some.inj hlast
  obtain ⟨m1, h1, l1⟩ := sub_route (S := s) (T := {y}) 0 hl (Nat.zero_le n) hn (e0 ▸ hu) hg
  obtain ⟨m2, h2, l2⟩ := sub_route (S := {y}) (T := t) 0 hl (show n ≤ l.length - 1 by omega) hm hg
    (e1 ▸ hv)
  refine ⟨m1, m2, h1, h2, ?_⟩
  rw [l1, l2, pathLength_eq_sum 0 l, Finset.sum_Ico_consecutive _ (Nat.zero_le n)
    (show n ≤ l.length - 1 by omega), Finset.range_eq_Ico]

/-- The excess of the length of a vector over its first coordinate, from below. -/
lemma norm_ge_add {a h B : ℝ} (ha : 0 ≤ a) (hB : 0 < B) (h2 : ‖(⟨a, h⟩ : ℂ)‖ + a ≤ B) :
    a + h ^ 2 / B ≤ ‖(⟨a, h⟩ : ℂ)‖ := by
  set r : ℝ := ‖(⟨a, h⟩ : ℂ)‖ with hr
  have hr2 : r ^ 2 = a ^ 2 + h ^ 2 := by
    rw [hr, Complex.sq_norm, Complex.normSq_apply]
    ring
  have har : a ≤ r := (le_abs_self a).trans (Complex.abs_re_le_norm (⟨a, h⟩ : ℂ))
  have key : h ^ 2 ≤ (r - a) * B := by
    have e : h ^ 2 = (r - a) * (r + a) := by
      have : (r - a) * (r + a) = r ^ 2 - a ^ 2 := by ring
      rw [this, hr2]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left h2 (by linarith)
  have := (div_le_iff₀ hB).2 key
  linarith

set_option maxHeartbeats 1600000 in
/-- **Lemma 2.2**, for given places. -/
theorem exists_tube (E : Set ℂ → ℂ → ℂ → Prop) (hE : IsNetworkRule E) (α : ℝ) (hα : 0 < α)
    (hα3 : α ≤ 1 / 3) (μ : ℝ) (hμ : 1 ≤ μ) :
    ∃ c C B : ℝ, 0 < c ∧ 0 < C ∧ 1 ≤ B ∧ ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (ω : Ω → Set ℂ), IsPoissonProcess P ω → ∀ L A : ℝ,
        Setting E μ P ω α L A → ∀ (x f : ℂ), ‖f‖ = 1 → ∀ σ : ℝ, 1000000 ≤ σ →
          Qs α L A σ ≤ σ / 1000000 → B * σ ≤ L →
            ∀ H : ℝ, 0 ≤ H → H ≤ σ / √(σ * Qs α L A σ) →
              P {a | ∃ z z' : ℂ, dist z x ≤ √(σ * Qs α L A σ) ∧
                  dist z' (x + f * (σ : ℂ)) ≤ √(σ * Qs α L A σ) ∧
                  (nearest (ω a) z).Subsingleton ∧ (nearest (ω a) z').Subsingleton ∧
                  ∃ l, Connects E (ω a) (nearest (ω a) z) (nearest (ω a) z') l ∧
                    pathLength l ≤ Rate.T E (ω a) z z' + 1 ∧
                    ∃ y ∈ l, H * √(σ * Qs α L A σ) < |((starRingEnd ℂ) f * (y - x)).im|}
                ≤ ENNReal.ofReal (C * exp (-c * H ^ 2)) := by
  have hμ0 : 0 < μ := one_pos.trans_le hμ
  obtain ⟨C1, hC1, hfirst⟩ := exists_first_bound.{u} E hE α hα hα3 2 one_le_two
  obtain ⟨Ch, hCh, hhole⟩ := exists_hole.{u}
  set R : ℝ := 4 * μ + 4 with hR
  set D : ℝ := R + 2 with hD
  set M : ℝ := 2 * D + 2 * R + 4 with hM
  set Cg : ℝ := 3 * (D + R + 1) with hCg
  have hR4 : 4 ≤ R := by rw [hR]; linarith
  have hD0 : 0 < D := by rw [hD]; linarith
  have hM1 : 1 ≤ M := by rw [hM]; linarith
  have hCg0 : 0 < Cg := by rw [hCg]; linarith
  set κ : ℝ := min (1 / (20 * Cg * (C1 * M))) 1 with hκ
  have hκ0 : 0 < κ := lt_min (by positivity) one_pos
  have hκ1 : κ ≤ 1 := min_le_right _ _
  set H0 : ℝ := 28 * Cg + 2 with hH0
  set c : ℝ := min (min (κ / 8) (1 / (C1 * M))) (1 / Ch) with hc
  have hc0 : 0 < c := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  set f0 : ℤ → ℝ := fun j => exp (-(κ / 4) * |(j : ℝ)|) with hf0
  have hf0s : Summable f0 := summable_exp_abs (by positivity)
  set Sf : ℝ := ∑' j, f0 j with hSf
  have hSf0 : 0 ≤ Sf := tsum_nonneg fun _ => (exp_pos _).le
  set G : ℝ := 10 * (1024 * R + 5) * (4 / κ) * Sf with hG
  have hG0 : 0 ≤ G := by
    have : 0 ≤ 1024 * R + 5 := by linarith
    positivity
  set C : ℝ := exp (c * H0 ^ 2) + (4 + G) with hC
  have hC0 : 0 < C := by positivity
  clear_value M Cg κ H0 c G C
  refine ⟨c, C, 3 * M, hc0, hC0, by linarith,
    fun Ω _ P _ ω hω L A hS x f hf σ hσ hQσ hσL H hH hHW => ?_⟩
  have hL0 : 0 < L := one_pos.trans_le hS.one_le
  have hA0 : 0 < A := (rpow_pos_of_pos hL0 _).trans_le hS.rpow_le
  have hσ0 : (0 : ℝ) < σ := by linarith
  set Q : ℝ := Qs α L A σ with hQ
  set W : ℝ := √(σ * Q) with hW
  have hQ1 : 1 ≤ Q := by
    rw [hQ]
    exact (one_le_rpow (by linarith : (1 : ℝ) ≤ σ) hα.le).trans (rpow_le_Qs hL0 hS.rpow_le hσ0.le)
  have hQ0 : 0 < Q := one_pos.trans_le hQ1
  have hW2 : W ^ 2 = σ * Q := sq_sqrt (by positivity)
  have hW0 : 0 < W := sqrt_pos.2 (by positivity)
  have hWs : W ≤ σ / 1000 := by
    refine (sqrt_le_left (by positivity)).2 ?_
    have := mul_le_mul_of_nonneg_left hQσ hσ0.le
    exact this.trans_eq (by ring)
  have hQs' : ∀ s' : ℝ, σ ≤ s' → s' ≤ M * σ → Qs α L A s' ≤ M * Q ∧ Q ≤ Qs α L A s' := by
    intro s' h1 h2
    have hs'0 : 0 ≤ s' := hσ0.le.trans h1
    constructor
    · refine (Qs_mono hα.le hL0 hA0.le hs'0 h2).trans ?_
      rw [Qs_mul hL0 (zero_le_one.trans hM1) hσ0.le, ← hQ]
      refine mul_le_mul_of_nonneg_right ?_ hQ0.le
      have := rpow_le_rpow_of_exponent_le hM1 (show α ≤ 1 by linarith)
      rwa [rpow_one] at this
    · rw [hQ]
      exact Qs_mono hα.le hL0 hA0.le hσ0.le h1
  clear_value Q W
  -- the distances between points near two places, in one frame
  have pair : ∀ (p0 : ℂ) (Δt Δh : ℝ), σ ≤ ‖(⟨Δt, Δh⟩ : ℂ)‖ → ‖(⟨Δt, Δh⟩ : ℂ)‖ ≤ M * σ →
      ∃ Z : Ω → ℝ, ExpBound P Z (C1 * M * Q) ∧ ∀ᵐ a ∂P, ∀ b1 b2 b1' b2' : ℝ,
        |b1| ≤ σ / 512 → |b2| ≤ W → |b1'| ≤ σ / 512 → |b2'| ≤ W →
        |Δh| * |b1| ≤ ‖(⟨Δt, Δh⟩ : ℂ)‖ * (W / 2) →
        |Δh| * |b1'| ≤ ‖(⟨Δt, Δh⟩ : ℂ)‖ * (W / 2) →
          ∀ u v : ℂ, u = p0 + f * ⟨b1, b2⟩ → v = p0 + f * ⟨Δt + b1', Δh + b2'⟩ →
            (nearest (ω a) u).Subsingleton → (nearest (ω a) v).Subsingleton →
              |cst E μ (ω a) u v - dist u v| ≤ Z a := by
    intro p0 Δt Δh hlo hhi
    set w0 : ℂ := ⟨Δt, Δh⟩ with hw0
    set s' : ℝ := ‖w0‖ with hs'
    have hs'0 : 0 < s' := hσ0.trans_le hlo
    have hs'C : (s' : ℂ) ≠ 0 := by exact_mod_cast hs'0.ne'
    set g : ℂ := f * w0 / (s' : ℂ) with hg
    have hg1 : ‖g‖ = 1 := by
      rw [hg, norm_div, norm_mul, hf, one_mul, Complex.norm_real, norm_of_nonneg hs'0.le, ← hs',
        div_self hs'0.ne']
    have hgg : g * (starRingEnd ℂ) g = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hg1]
      simp
    have hgs : g * (s' : ℂ) = f * w0 := by rw [hg, div_mul_cancel₀ _ hs'C]
    have hsL : 9 / 8 * s' ≤ L := by
      have h1 : 0 ≤ M * σ := by have := zero_le_one.trans hM1; positivity
      linarith
    obtain ⟨Z, hZ, hZb⟩ := hfirst Ω P ω hω μ hμ L A hS p0 g hg1 s' (by linarith) hsL
    have hq := hQs' s' hlo hhi
    refine ⟨Z, hZ.mono ?_, hZb.mono fun a ha b1 b2 b1' b2' h1 h2 h1' h2' d d' u v hu hv n1 n2 => ?_⟩
    · rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hq.1 hC1.le
    have hWs' : W ≤ √(s' * Qs α L A s') := by
      rw [hW]
      exact sqrt_le_sqrt (mul_le_mul hlo hq.2 hQ0.le hs'0.le)
    have coord : ∀ c1 c2 : ℝ, |c1| ≤ σ / 512 → |c2| ≤ W → |Δh| * |c1| ≤ s' * (W / 2) →
        |((starRingEnd ℂ) g * (f * ⟨c1, c2⟩)).re| ≤ s' / 256 ∧
          |((starRingEnd ℂ) g * (f * ⟨c1, c2⟩)).im| ≤ 2 * √(s' * Qs α L A s') := by
      intro c1 c2 k1 k2 k3
      have hff : (starRingEnd ℂ) f * f = 1 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hf]
        simp
      have e : (starRingEnd ℂ) g * (f * ⟨c1, c2⟩)
          = (starRingEnd ℂ) w0 * ⟨c1, c2⟩ / (s' : ℂ) := by
        rw [hg, map_div₀, map_mul, Complex.conj_ofReal, div_mul_eq_mul_div]
        congr 1
        calc (starRingEnd ℂ) f * (starRingEnd ℂ) w0 * (f * ⟨c1, c2⟩)
            = ((starRingEnd ℂ) f * f) * ((starRingEnd ℂ) w0 * ⟨c1, c2⟩) := by ring
          _ = _ := by rw [hff, one_mul]
      have ere : ((starRingEnd ℂ) w0 * ⟨c1, c2⟩).re = Δt * c1 + Δh * c2 := by
        simp [hw0, Complex.mul_re]
      have eim : ((starRingEnd ℂ) w0 * ⟨c1, c2⟩).im = Δt * c2 - Δh * c1 := by
        simp [hw0, Complex.mul_im, sub_eq_add_neg]
      have bt : |Δt| ≤ s' := Complex.abs_re_le_norm w0
      have bh : |Δh| ≤ s' := Complex.abs_im_le_norm w0
      rw [e, Complex.div_ofReal_re, Complex.div_ofReal_im, ere, eim, abs_div, abs_div,
        abs_of_pos hs'0]
      constructor
      · rw [div_le_iff₀ hs'0]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        have m1 := mul_le_mul bt k1 (abs_nonneg _) hs'0.le
        have m2 := mul_le_mul bh k2 (abs_nonneg _) hs'0.le
        have m3 := mul_le_mul_of_nonneg_left (show σ / 512 + W ≤ s' / 256 by linarith) hs'0.le
        linarith
      · rw [div_le_iff₀ hs'0]
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_mul]
        have m1 := mul_le_mul bt k2 (abs_nonneg _) hs'0.le
        have m2 := mul_le_mul_of_nonneg_left hWs' hs'0.le
        have m3 : 0 ≤ s' * W := mul_nonneg hs'0.le hW0.le
        linarith
    set q : ℂ := (starRingEnd ℂ) g * (f * ⟨b1, b2⟩) with hqd
    set q' : ℂ := (starRingEnd ℂ) g * (f * ⟨b1', b2'⟩) with hqd'
    have eu : p0 + g * ⟨q.re, q.im⟩ = u := by
      rw [Complex.eta, hqd, ← mul_assoc, hgg, one_mul, hu]
    have ev : p0 + g * ⟨s' + q'.re, q'.im⟩ = v := by
      have e1 : (⟨s' + q'.re, q'.im⟩ : ℂ) = (s' : ℂ) + q' := by
        apply Complex.ext <;> simp
      have e2 : (⟨Δt + b1', Δh + b2'⟩ : ℂ) = w0 + ⟨b1', b2'⟩ := by
        apply Complex.ext <;> simp [hw0]
      rw [e1, mul_add, hgs, hqd', ← mul_assoc g, hgg, one_mul, hv, e2]
      ring
    have c1 := coord b1 b2 h1 h2 d
    have c2 := coord b1' b2' h1' h2' d'
    have := ha q.re q.im q'.re q'.im c1.1 c1.2 c2.1 c2.2
    rw [eu, ev] at this
    exact this n1 n2
  -- the three pieces on the line
  have nrm : ∀ t : ℝ, 0 ≤ t → ‖(⟨t, 0⟩ : ℂ)‖ = t := fun t ht => by
    have e : (⟨t, 0⟩ : ℂ) = (t : ℂ) := by apply Complex.ext <;> simp
    rw [e, Complex.norm_real, norm_of_nonneg ht]
  have hDM : D * σ ≤ M * σ := mul_le_mul_of_nonneg_right (by rw [hM]; linarith) hσ0.le
  have hD1 : σ ≤ D * σ := le_mul_of_one_le_left hσ0.le (by rw [hD]; linarith)
  set v0 : ℂ := x + f * ((-(D * σ) : ℝ) : ℂ) with hv0
  set x1 : ℂ := x + f * (σ : ℂ) with hx1
  set w0 : ℂ := x + f * (((1 + D) * σ : ℝ) : ℂ) with hw0
  obtain ⟨Z1, hZ1, b1⟩ := pair v0 (D * σ) 0 (by rw [nrm _ (by positivity)]; exact hD1)
    (by rw [nrm _ (by positivity)]; exact hDM)
  obtain ⟨Z2, hZ2, b2⟩ := pair x σ 0 (by rw [nrm _ hσ0.le])
    (by rw [nrm _ hσ0.le]; exact le_mul_of_one_le_left hσ0.le hM1)
  obtain ⟨Z3, hZ3, b3⟩ := pair x1 (D * σ) 0 (by rw [nrm _ (by positivity)]; exact hD1)
    (by rw [nrm _ (by positivity)]; exact hDM)
  -- the boxes
  set len : ℤ → ℝ := fun j => σ / (512 * (1 + |(j : ℝ)|)) with hlen
  set I : ℤ → ℤ := fun j => ⌈512 * R * (1 + |(j : ℝ)|)⌉ + 1 with hI
  have hlen0 : ∀ j, 0 < len j := fun j => by
    simp only [hlen]
    positivity
  have hlenσ : ∀ j, len j ≤ σ / 512 := fun j => by
    simp only [hlen]
    exact div_le_div_of_nonneg_left hσ0.le (by norm_num)
      (by linarith [abs_nonneg (j : ℝ)])
  set ok : ℤ → ℤ → Prop := fun i j => |(i : ℝ)| ≤ I j ∧ |(j : ℝ)| * W ≤ (R + 1) * σ with hok
  have box : ∀ i j, ok i j → ∃ Z4 Z5 : Ω → ℝ, ExpBound P Z4 (C1 * M * Q) ∧
      ExpBound P Z5 (C1 * M * Q) ∧
      (∀ᵐ a ∂P, ∀ β1 β2 : ℝ, |β1| ≤ len j / 2 → |β2| ≤ W / 2 →
        ∀ y : ℂ, y = x + f * ⟨i * len j + β1, j * W + β2⟩ → (nearest (ω a) y).Subsingleton →
          (nearest (ω a) v0).Subsingleton → (nearest (ω a) w0).Subsingleton →
            |cst E μ (ω a) v0 y - dist v0 y| ≤ Z4 a ∧ |cst E μ (ω a) y w0 - dist y w0| ≤ Z5 a) := by
    intro i j hij
    have hil : |(i : ℝ) * len j| ≤ (R + 1) * σ := by
      rw [abs_mul, abs_of_pos (hlen0 j)]
      refine (mul_le_mul_of_nonneg_right hij.1 (hlen0 j).le).trans ?_
      have hIj : ((I j : ℤ) : ℝ) ≤ 512 * R * (1 + |(j : ℝ)|) + 2 := by
        simp only [hI]
        push_cast
        have := Int.ceil_lt_add_one (512 * R * (1 + |(j : ℝ)|))
        linarith
      refine (mul_le_mul_of_nonneg_right hIj (hlen0 j).le).trans ?_
      have e : (512 * R * (1 + |(j : ℝ)|) + 2) * len j
          = R * σ + 2 * len j := by
        simp only [hlen]
        field_simp
      rw [e]
      have := hlenσ j
      linarith
    have hil' := abs_le.1 hil
    have hjW : |(j : ℝ) * W| ≤ (R + 1) * σ := by
      rw [abs_mul, abs_of_pos hW0]; exact hij.2
    have size : ∀ Δt : ℝ, σ ≤ Δt → Δt ≤ (D + R + 2) * σ → ∀ Δh : ℝ, |Δh| ≤ (R + 1) * σ →
        σ ≤ ‖(⟨Δt, Δh⟩ : ℂ)‖ ∧ ‖(⟨Δt, Δh⟩ : ℂ)‖ ≤ M * σ := by
      intro Δt h1 h2 Δh h3
      constructor
      · exact h1.trans ((le_abs_self _).trans (Complex.abs_re_le_norm (⟨Δt, Δh⟩ : ℂ)))
      · refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
        change |Δt| + |Δh| ≤ M * σ
        rw [abs_of_nonneg (hσ0.le.trans h1)]
        have h4 := mul_le_mul_of_nonneg_right (show D + R + 2 + (R + 1) ≤ M by
          rw [hM]; linarith) hσ0.le
        linarith
    have t4 : σ ≤ i * len j + D * σ ∧ i * len j + D * σ ≤ (D + R + 2) * σ := by
      have e : D * σ = R * σ + 2 * σ := by rw [hD]; ring
      constructor <;> linarith [hil'.1, hil'.2]
    have t5 : σ ≤ (1 + D) * σ - i * len j ∧ (1 + D) * σ - i * len j ≤ (D + R + 2) * σ := by
      have e : D * σ = R * σ + 2 * σ := by rw [hD]; ring
      constructor <;> linarith [hil'.1, hil'.2]
    have s4 := size _ t4.1 t4.2 _ hjW
    have s5 := size _ t5.1 t5.2 (-(j * W)) (by rw [abs_neg]; exact hjW)
    obtain ⟨Z4, hZ4, b4⟩ := pair v0 _ _ s4.1 s4.2
    obtain ⟨Z5, hZ5, b5⟩ := pair (x + f * ⟨i * len j, j * W⟩) _ _ s5.1 s5.2
    refine ⟨Z4, Z5, hZ4, hZ5, ?_⟩
    filter_upwards [b4, b5] with a c4 c5 β1 β2 h1 h2 y hy ny nv nw
    have hβ1 : |β1| ≤ σ / 512 := by linarith [hlenσ j, hlen0 j]
    have hβ2 : |β2| ≤ W := by linarith
    have z0 : |(0 : ℝ)| ≤ σ / 512 := by rw [abs_zero]; positivity
    have z1 : |(0 : ℝ)| ≤ W := by rw [abs_zero]; exact hW0.le
    have slope : ∀ Δt Δh : ℝ, σ ≤ ‖(⟨Δt, Δh⟩ : ℂ)‖ → |Δh| = |(j : ℝ)| * W →
        |Δh| * |β1| ≤ ‖(⟨Δt, Δh⟩ : ℂ)‖ * (W / 2) := by
      intro Δt Δh h3 h4
      rw [h4]
      have h5 : |(j : ℝ)| * len j ≤ σ / 512 := by
        simp only [hlen]
        rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
        have : 0 ≤ σ := hσ0.le
        linarith
      have h6 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ |(j : ℝ)| * W by positivity)
      have h7 := mul_le_mul_of_nonneg_right h5 (show 0 ≤ W / 2 by positivity)
      have h8 := mul_le_mul_of_nonneg_right (show σ / 512 ≤ ‖(⟨Δt, Δh⟩ : ℂ)‖ by linarith)
        (show 0 ≤ W / 2 by positivity)
      linarith
    have slope0 : ∀ Δt Δh : ℝ, |Δh| * |(0 : ℝ)| ≤ ‖(⟨Δt, Δh⟩ : ℂ)‖ * (W / 2) := by
      intro Δt Δh
      rw [abs_zero, mul_zero]
      positivity
    have h4j : |(j : ℝ) * W| = |(j : ℝ)| * W := by rw [abs_mul, abs_of_pos hW0]
    constructor
    · refine c4 0 0 β1 β2 z0 z1 hβ1 hβ2 (slope0 _ _) (slope _ _ s4.1 h4j) v0 y ?_ ?_ nv ny
      · have e : (⟨0, 0⟩ : ℂ) = 0 := rfl
        rw [e, mul_zero, add_zero]
      · have e : (⟨i * len j + D * σ + β1, j * W + β2⟩ : ℂ)
            = ⟨i * len j + β1, j * W + β2⟩ + ((D * σ : ℝ) : ℂ) := by
          apply Complex.ext
          · simp only [Complex.add_re, Complex.ofReal_re]; ring
          · simp only [Complex.add_im, Complex.ofReal_im, add_zero]
        rw [hy, hv0, e, Complex.ofReal_neg]
        ring
    · refine c5 β1 β2 0 0 hβ1 hβ2 z0 z1 (slope _ _ s5.1 (by rw [abs_neg]; exact h4j))
        (slope0 _ _) y w0 ?_ ?_ ny nw
      · have e : (⟨i * len j + β1, j * W + β2⟩ : ℂ)
            = ⟨i * len j, j * W⟩ + ⟨β1, β2⟩ := by
          apply Complex.ext <;> simp
        rw [hy, e]; ring
      · have e : (((1 + D) * σ : ℝ) : ℂ)
            = ⟨i * len j, j * W⟩ + ⟨(1 + D) * σ - i * len j + 0, -(j * W) + 0⟩ := by
          apply Complex.ext
          · simp only [Complex.ofReal_re, Complex.add_re]; ring
          · simp only [Complex.ofReal_im, Complex.add_im]; ring
        rw [hw0, e]; ring
  choose! Z4 Z5 hZ4 hZ5 hbox using box
  -- small values of `H`
  rcases lt_or_ge H H0 with hsmall | hbig
  · refine prob_le_one.trans (ENNReal.one_le_ofReal.2 ?_)
    have h1 : exp (c * H0 ^ 2) * exp (-c * H ^ 2) ≤ C * exp (-c * H ^ 2) := by
      refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
      rw [hC]
      have : 0 ≤ 4 + G := by positivity
      linarith
    refine le_trans ?_ h1
    rw [← exp_add]
    refine one_le_exp ?_
    have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hH hsmall.le 2) hc0.le
    linarith
  have hH2 : 2 ≤ H := by
    have : 0 ≤ 28 * Cg := by positivity
    linarith
  have hHσ : H ^ 2 ≤ σ := by
    have h1 := pow_le_pow_left₀ hH hHW 2
    rw [div_pow, hW2] at h1
    refine h1.trans ?_
    rw [div_le_iff₀ (by positivity), pow_two]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hσ0.le hQ1) hσ0.le
  obtain ⟨N, hNb, hN0, hNn⟩ := hhole Ω P ω hω x
  set Bad1 : Set Ω := {a | σ ≤ |N a|} with hBad1
  set Bad2 : Set Ω := {a | σ ≤ |Z2 a|} with hBad2
  set th : ℤ → ℝ := fun j => (j : ℝ) ^ 2 * Q / (20 * Cg) with hth
  set Ev : ℤ → ℤ → Set Ω := fun i j => {a | ok i j ∧ H / 2 ≤ |(j : ℝ)| ∧
    (th j ≤ |Z1 a| ∨ th j ≤ |Z2 a| ∨ th j ≤ |Z3 a| ∨ th j ≤ |Z4 i j a| ∨ th j ≤ |Z5 i j a|)}
    with hEv
  -- the event is inside the union of the bad ones
  have incl : ∀ᵐ a ∂P, a ∈ {a | ∃ z z' : ℂ, dist z x ≤ W ∧ dist z' (x + f * (σ : ℂ)) ≤ W ∧
        (nearest (ω a) z).Subsingleton ∧ (nearest (ω a) z').Subsingleton ∧
        ∃ l, Connects E (ω a) (nearest (ω a) z) (nearest (ω a) z') l ∧
          pathLength l ≤ Rate.T E (ω a) z z' + 1 ∧
          ∃ y ∈ l, H * W < |((starRingEnd ℂ) f * (y - x)).im|} →
      a ∈ Bad1 ∪ Bad2 ∪ ⋃ j : ℤ, ⋃ i ∈ Finset.Icc (-I j) (I j), Ev i j := by
    have allbox : ∀ᵐ a ∂P, ∀ i j, ok i j → ∀ β1 β2 : ℝ, |β1| ≤ len j / 2 → |β2| ≤ W / 2 →
        ∀ y : ℂ, y = x + f * ⟨i * len j + β1, j * W + β2⟩ → (nearest (ω a) y).Subsingleton →
          (nearest (ω a) v0).Subsingleton → (nearest (ω a) w0).Subsingleton →
            |cst E μ (ω a) v0 y - dist v0 y| ≤ Z4 i j a ∧
              |cst E μ (ω a) y w0 - dist y w0| ≤ Z5 i j a := by
      rw [ae_all_iff]
      intro i
      rw [ae_all_iff]
      intro j
      by_cases h : ok i j
      · exact (hbox i j h).mono fun a ha _ => ha
      · exact ae_of_all _ fun a h' => (h h').elim
    filter_upwards [allbox, b1, b2, b3, hNn, hω.ae_nearest, Rate.ae_nearest_unique hω v0,
      Rate.ae_nearest_unique hω w0, Rate.ae_triangle_sub hω hE] with a hb c1 c2 c3 hn hne nv nw tri
    rintro ⟨z, z', hz, hz', nz, nz', l, hl, hlT, y, hyl, hfar⟩
    by_cases h1 : a ∈ Bad1
    · exact Or.inl (Or.inl h1)
    by_cases h2 : a ∈ Bad2
    · exact Or.inl (Or.inr h2)
    refine Or.inr ?_
    have hNσ : N a < σ := (le_abs_self _).trans_lt (not_le.1 h1)
    have hZ2σ : |Z2 a| < σ := not_le.1 h2
    -- coordinates
    have hff : f * (starRingEnd ℂ) f = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hf]
      simp
    have back : ∀ p : ℂ, x + f * ((starRingEnd ℂ) f * (p - x)) = p := by
      intro p
      rw [← mul_assoc, hff, one_mul, add_sub_cancel]
    have len_c : ∀ p : ℂ, ‖(starRingEnd ℂ) f * (p - x)‖ = dist p x := by
      intro p
      rw [norm_mul, Complex.norm_conj, hf, one_mul, dist_eq_norm]
    set t : ℝ := ((starRingEnd ℂ) f * (y - x)).re with ht
    set h : ℝ := ((starRingEnd ℂ) f * (y - x)).im with hh
    have hyxy : y = x + f * ⟨t, h⟩ := by
      rw [ht, hh, Complex.eta, back]
    have hcost2 : Rate.T E (ω a) z z' ≤ 3 * (μ * σ) := by
      set zt : ℝ := ((starRingEnd ℂ) f * (z - x)).re with hzt
      set zh : ℝ := ((starRingEnd ℂ) f * (z - x)).im with hzh
      set zt' : ℝ := ((starRingEnd ℂ) f * (z' - x1)).re with hzt'
      set zh' : ℝ := ((starRingEnd ℂ) f * (z' - x1)).im with hzh'
      have ez : z = x + f * ⟨zt, zh⟩ := by rw [hzt, hzh, Complex.eta, back]
      have ez' : z' = x1 + f * ⟨zt', zh'⟩ := by
        rw [hzt', hzh', Complex.eta, ← mul_assoc, hff, one_mul, add_sub_cancel]
      have bz : ‖(starRingEnd ℂ) f * (z - x)‖ ≤ W := (len_c z).le.trans hz
      have bz' : ‖(starRingEnd ℂ) f * (z' - x1)‖ ≤ W := by
        rw [norm_mul, Complex.norm_conj, hf, one_mul, ← dist_eq_norm]
        exact hz'
      have azt : |zt| ≤ W := (Complex.abs_re_le_norm _).trans bz
      have azh : |zh| ≤ W := (Complex.abs_im_le_norm _).trans bz
      have azt' : |zt'| ≤ W := (Complex.abs_re_le_norm _).trans bz'
      have azh' : |zh'| ≤ W := (Complex.abs_im_le_norm _).trans bz'
      have sm : ∀ {r : ℝ}, |r| ≤ W → |r| ≤ σ / 512 := fun hr => by linarith
      have flat : ∀ Δt r : ℝ, |(0 : ℝ)| * |r| ≤ ‖(⟨Δt, 0⟩ : ℂ)‖ * (W / 2) := fun Δt r => by
        rw [abs_zero, zero_mul]
        positivity
      have l2 := c2 zt zh zt' zh' (sm azt) azh (sm azt') azh' (flat _ _) (flat _ _) z z' ez (by
          have e : (⟨σ + zt', 0 + zh'⟩ : ℂ) = (σ : ℂ) + ⟨zt', zh'⟩ := by
            apply Complex.ext
            · simp only [Complex.add_re, Complex.ofReal_re]
            · simp only [Complex.add_im, Complex.ofReal_im]
          rw [e]
          conv_lhs => rw [ez']
          rw [hx1]; ring) nz nz'
      have e : dist x x1 = σ := by
        rw [hx1, dist_eq_norm, sub_add_cancel_left, norm_neg, norm_mul, hf, one_mul,
          Complex.norm_real, norm_of_nonneg hσ0.le]
      have h3 := dist_triangle4 z x x1 z'
      rw [e, dist_comm x1 z'] at h3
      have h4 := (abs_le.1 (l2.trans (le_abs_self _))).2
      have h5 : cst E μ (ω a) z z' ≤ 3 * σ := by linarith
      unfold cst at h5
      rw [div_le_iff₀ hμ0] at h5
      linarith
    have hyx : dist y x ≤ R * σ := by
      obtain ⟨u, hu, hhead⟩ := hl.head
      obtain ⟨u0, hu0⟩ := (hne x).1
      have h3 := dist_le_pathLength_of_mem l u y hhead hyl
      have h4 := dist_triangle y u x
      rw [dist_comm y u] at h4
      have h5 := hn u0 hu0
      have h6 := hu.2 u0 hu0.1
      have h7 : dist z u0 ≤ W + N a := (dist_triangle z x u0).trans (add_le_add hz h5)
      have h8 := dist_triangle u z x
      rw [dist_comm u z] at h8
      have h9 : R * σ = 3 * (μ * σ) + μ * σ + 4 * σ := by rw [hR]; ring
      have h10 : σ ≤ μ * σ := le_mul_of_one_le_left hσ0.le hμ
      linarith
    have ht_le : |t| ≤ R * σ := (Complex.abs_re_le_norm _).trans ((len_c y).le.trans hyx)
    have hh_le : |h| ≤ R * σ := (Complex.abs_im_le_norm _).trans ((len_c y).le.trans hyx)
    -- the box of `y`
    set j : ℤ := round (h / W) with hj
    set i : ℤ := round (t / len j) with hi
    have hβ2 : |h - j * W| ≤ W / 2 := by
      have h3 := abs_sub_round (h / W)
      have e : h - j * W = (h / W - j) * W := by rw [sub_mul, div_mul_cancel₀ _ hW0.ne']
      rw [e, abs_mul, abs_of_pos hW0]
      have := mul_le_mul_of_nonneg_right h3 hW0.le
      rw [hj]
      linarith
    have hβ1 : |t - i * len j| ≤ len j / 2 := by
      have h3 := abs_sub_round (t / len j)
      have e : t - i * len j = (t / len j - i) * len j := by
        rw [sub_mul, div_mul_cancel₀ _ (hlen0 j).ne']
      rw [e, abs_mul, abs_of_pos (hlen0 j)]
      have := mul_le_mul_of_nonneg_right h3 (hlen0 j).le
      rw [hi]
      linarith
    have hjlo : |h| / W - 1 / 2 ≤ |(j : ℝ)| := by
      have h3 := abs_sub_abs_le_abs_sub h (j * W)
      rw [abs_mul, abs_of_pos hW0] at h3
      have h4 : |h| ≤ (|(j : ℝ)| + 1 / 2) * W := by
        rw [add_mul]
        linarith
      have := (div_le_iff₀ hW0).2 h4
      linarith
    have hHh : H < |h| / W := by
      rw [lt_div_iff₀ hW0]
      exact hfar
    have hjH : H - 1 / 2 ≤ |(j : ℝ)| := by linarith
    have hok' : ok i j := by
      constructor
      · have h3 : |(i : ℝ)| ≤ |t| / len j + 1 / 2 := by
          have h4 := abs_sub_abs_le_abs_sub ((i : ℝ) * len j) t
          rw [abs_sub_comm, abs_mul, abs_of_pos (hlen0 j)] at h4
          have h5 : (|(i : ℝ)| - 1 / 2) * len j ≤ |t| := by
            rw [sub_mul]
            linarith
          have := (le_div_iff₀ (hlen0 j)).2 h5
          linarith
        have h6 : |t| / len j ≤ 512 * R * (1 + |(j : ℝ)|) := by
          rw [div_le_iff₀ (hlen0 j)]
          have e : 512 * R * (1 + |(j : ℝ)|) * len j = R * σ := by
            simp only [hlen]
            field_simp
          rw [e]
          exact ht_le
        have h7 := Int.le_ceil (512 * R * (1 + |(j : ℝ)|))
        simp only [hI]
        push_cast
        linarith
      · have h3 := abs_sub_abs_le_abs_sub ((j : ℝ) * W) h
        rw [abs_sub_comm, abs_mul, abs_of_pos hW0] at h3
        rw [add_mul, one_mul]
        linarith
    refine mem_iUnion.2 ⟨j, mem_iUnion₂.2 ⟨i, ?_, hok', by linarith, ?_⟩⟩
    · have := abs_le.1 hok'.1
      rw [Finset.mem_Icc]
      exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
    -- one of the five errors is large
    by_contra hcon
    rw [not_or, not_or, not_or, not_or, not_le, not_le, not_le, not_le, not_le] at hcon
    obtain ⟨k1, k2, k3, k4, k5⟩ := hcon
    have ny : (nearest (ω a) y).Subsingleton := by
      rw [nearest_self (hl.mem y hyl)]
      exact subsingleton_singleton
    have hyy : y = x + f * ⟨i * len j + (t - i * len j), j * W + (h - j * W)⟩ := by
      rw [add_sub_cancel, add_sub_cancel]
      exact hyxy
    obtain ⟨d4, d5⟩ := hb i j hok' _ _ hβ1 hβ2 y hyy ny nv nw
    -- the two ends
    set zt : ℝ := ((starRingEnd ℂ) f * (z - x)).re with hzt
    set zh : ℝ := ((starRingEnd ℂ) f * (z - x)).im with hzh
    set zt' : ℝ := ((starRingEnd ℂ) f * (z' - x1)).re with hzt'
    set zh' : ℝ := ((starRingEnd ℂ) f * (z' - x1)).im with hzh'
    have ez : z = x + f * ⟨zt, zh⟩ := by rw [hzt, hzh, Complex.eta, back]
    have ez' : z' = x1 + f * ⟨zt', zh'⟩ := by
      rw [hzt', hzh', Complex.eta, ← mul_assoc, hff, one_mul, add_sub_cancel]
    have bz : ‖(starRingEnd ℂ) f * (z - x)‖ ≤ W := (len_c z).le.trans hz
    have bz' : ‖(starRingEnd ℂ) f * (z' - x1)‖ ≤ W := by
      rw [norm_mul, Complex.norm_conj, hf, one_mul, ← dist_eq_norm]
      exact hz'
    have azt : |zt| ≤ W := (Complex.abs_re_le_norm _).trans bz
    have azh : |zh| ≤ W := (Complex.abs_im_le_norm _).trans bz
    have azt' : |zt'| ≤ W := (Complex.abs_re_le_norm _).trans bz'
    have azh' : |zh'| ≤ W := (Complex.abs_im_le_norm _).trans bz'
    have o0 : |(0 : ℝ)| ≤ σ / 512 := by rw [abs_zero]; positivity
    have o1 : |(0 : ℝ)| ≤ W := by rw [abs_zero]; exact hW0.le
    have sm : ∀ {r : ℝ}, |r| ≤ W → |r| ≤ σ / 512 := fun hr => by linarith
    have flat : ∀ Δt r : ℝ, |(0 : ℝ)| * |r| ≤ ‖(⟨Δt, 0⟩ : ℂ)‖ * (W / 2) := fun Δt r => by
      rw [abs_zero, zero_mul]
      positivity
    have zero_c : (⟨0, 0⟩ : ℂ) = 0 := rfl
    have l1 := c1 0 0 zt zh o0 o1 (sm azt) azh (flat _ _) (flat _ _) v0 z
      (by rw [zero_c, mul_zero, add_zero]) (by
        have e : (⟨D * σ + zt, 0 + zh⟩ : ℂ) = ((D * σ : ℝ) : ℂ) + ⟨zt, zh⟩ := by
          apply Complex.ext
          · simp only [Complex.add_re, Complex.ofReal_re]
          · simp only [Complex.add_im, Complex.ofReal_im]
        rw [e, hv0, Complex.ofReal_neg]
        conv_lhs => rw [ez]
        ring) nv nz
    have l2 := c2 zt zh zt' zh' (sm azt) azh (sm azt') azh' (flat _ _) (flat _ _) z z' ez (by
        have e : (⟨σ + zt', 0 + zh'⟩ : ℂ) = (σ : ℂ) + ⟨zt', zh'⟩ := by
          apply Complex.ext
          · simp only [Complex.add_re, Complex.ofReal_re]
          · simp only [Complex.add_im, Complex.ofReal_im]
        rw [e]
        conv_lhs => rw [ez']
        rw [hx1]; ring) nz nz'
    have l3 := c3 zt' zh' 0 0 (sm azt') azh' o0 o1 (flat _ _) (flat _ _) z' w0 ez' (by
        have e : (⟨D * σ + 0, 0 + 0⟩ : ℂ) = ((D * σ : ℝ) : ℂ) := by
          apply Complex.ext
          · simp only [Complex.ofReal_re, add_zero]
          · simp only [Complex.ofReal_im, add_zero]
        have e' : (((1 + D) * σ : ℝ) : ℂ) = (σ : ℂ) + ((D * σ : ℝ) : ℂ) := by
          push_cast; ring
        rw [e, hw0, hx1, e']; ring) nz' nw
    -- the route through `y`
    obtain ⟨m1, m2, hm1, hm2, hlen12⟩ := split_route hl hyl
    have hy1 : nearest (ω a) y = {y} := nearest_self (hl.mem y hyl)
    have t1 : Rate.T E (ω a) z y ≤ pathLength m1 := by
      rw [← hy1] at hm1
      exact routeDist_le hm1
    have t2 : Rate.T E (ω a) y z' ≤ pathLength m2 := by
      rw [← hy1] at hm2
      exact routeDist_le hm2
    have t3 := tri v0 z y nz
    have t4 := tri y z' w0 nz'
    have hcost : cst E μ (ω a) v0 y + cst E μ (ω a) y w0
        ≤ cst E μ (ω a) v0 z + cst E μ (ω a) z z' + cst E μ (ω a) z' w0 + 1 := by
      have h3 : Rate.T E (ω a) v0 y + Rate.T E (ω a) y w0
          ≤ Rate.T E (ω a) v0 z + Rate.T E (ω a) z z' + Rate.T E (ω a) z' w0 + 1 := by
        linarith
      have h4 := div_le_div_of_nonneg_right h3 hμ0.le
      simp only [add_div] at h4
      have h5 : (1 : ℝ) / μ ≤ 1 := by
        rw [div_le_one hμ0]; exact hμ
      unfold cst
      linarith
    -- the geometry
    have d0y : dist v0 y = ‖(⟨D * σ + t, h⟩ : ℂ)‖ := by
      have e : (⟨D * σ + t, h⟩ : ℂ) = ((D * σ : ℝ) : ℂ) + ⟨t, h⟩ := by
        apply Complex.ext
        · simp only [Complex.add_re, Complex.ofReal_re]
        · simp only [Complex.add_im, Complex.ofReal_im, zero_add]
      have e2 : y - v0 = f * ⟨D * σ + t, h⟩ := by
        rw [e, hv0, Complex.ofReal_neg]
        conv_lhs => rw [hyxy]
        ring
      rw [dist_comm, dist_eq_norm, e2, norm_mul, hf, one_mul]
    have dyw : dist y w0 = ‖(⟨(1 + D) * σ - t, h⟩ : ℂ)‖ := by
      have e : (⟨(1 + D) * σ - t, -h⟩ : ℂ) = (((1 + D) * σ : ℝ) : ℂ) - ⟨t, h⟩ := by
        apply Complex.ext
        · simp only [Complex.sub_re, Complex.ofReal_re]
        · simp only [Complex.sub_im, Complex.ofReal_im, zero_sub]
      have e2 : w0 - y = f * ⟨(1 + D) * σ - t, -h⟩ := by
        rw [e, hw0]
        conv_lhs => rw [hyxy]
        ring
      have e3 : (⟨(1 + D) * σ - t, -h⟩ : ℂ) = (starRingEnd ℂ) ⟨(1 + D) * σ - t, h⟩ := rfl
      rw [dist_comm, dist_eq_norm, e2, norm_mul, hf, one_mul, e3, Complex.norm_conj]
    have ht' := abs_le.1 ht_le
    have eDσ : D * σ = R * σ + 2 * σ := by rw [hD]; ring
    have eCg : Cg * σ = 3 * (D * σ) + 3 * (R * σ) + 3 * σ := by rw [hCg]; ring
    have low : ∀ p : ℝ, 0 ≤ p → p ≤ (D + R + 1) * σ → p + h ^ 2 / (Cg * σ) ≤ ‖(⟨p, h⟩ : ℂ)‖ := by
      intro p hp hp'
      refine norm_ge_add hp (by positivity) ?_
      have h3 := Complex.norm_le_abs_re_add_abs_im (⟨p, h⟩ : ℂ)
      change _ ≤ |p| + |h| at h3
      rw [abs_of_nonneg hp] at h3
      have e : (D + R + 1) * σ = D * σ + R * σ + σ := by ring
      linarith
    have L1 := low (D * σ + t) (by linarith) (by
      have e : (D + R + 1) * σ = D * σ + R * σ + σ := by ring
      linarith)
    have L2 := low ((1 + D) * σ - t) (by
      have e : (1 + D) * σ = σ + D * σ := by ring
      linarith) (by
      have e : (D + R + 1) * σ = D * σ + R * σ + σ := by ring
      have e' : (1 + D) * σ = σ + D * σ := by ring
      linarith)
    have hWQ : W ^ 2 = σ * Q := hW2
    have small : ∀ r : ℝ, |r| ≤ W → r ^ 2 ≤ σ * Q := fun r hr => by
      rw [← hWQ, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hr 2
    have U1 : dist v0 z ≤ D * σ + zt + Q := by
      have e : dist v0 z = ‖(⟨D * σ + zt, zh⟩ : ℂ)‖ := by
        have e : (⟨D * σ + zt, zh⟩ : ℂ) = ((D * σ : ℝ) : ℂ) + ⟨zt, zh⟩ := by
          apply Complex.ext
          · simp only [Complex.add_re, Complex.ofReal_re]
          · simp only [Complex.add_im, Complex.ofReal_im, zero_add]
        have e2 : z - v0 = f * ⟨D * σ + zt, zh⟩ := by
          rw [e, hv0, Complex.ofReal_neg]
          conv_lhs => rw [ez]
          ring
        rw [dist_comm, dist_eq_norm, e2, norm_mul, hf, one_mul]
      have hzt2 := abs_le.1 azt
      have h3 := norm_le_re_add (w := (⟨D * σ + zt, zh⟩ : ℂ)) hσ0 (show σ ≤ D * σ + zt by
        linarith [hzt2.1])
      change _ ≤ D * σ + zt + zh ^ 2 / (2 * σ) at h3
      rw [e]
      refine h3.trans (add_le_add le_rfl ?_)
      rw [div_le_iff₀ (by positivity)]
      have := small zh azh
      have : 0 ≤ σ * Q := by positivity
      linarith
    have U3 : dist z' w0 ≤ D * σ - zt' + Q := by
      have e : dist z' w0 = ‖(⟨D * σ - zt', zh'⟩ : ℂ)‖ := by
        have e : (⟨D * σ - zt', -zh'⟩ : ℂ) = ((D * σ : ℝ) : ℂ) - ⟨zt', zh'⟩ := by
          apply Complex.ext
          · simp only [Complex.sub_re, Complex.ofReal_re]
          · simp only [Complex.sub_im, Complex.ofReal_im, zero_sub]
        have e' : (((1 + D) * σ : ℝ) : ℂ) = (σ : ℂ) + ((D * σ : ℝ) : ℂ) := by
          push_cast; ring
        have e2 : w0 - z' = f * ⟨D * σ - zt', -zh'⟩ := by
          rw [e, hw0, e']
          conv_lhs => rw [ez', hx1]
          ring
        have e3 : (⟨D * σ - zt', -zh'⟩ : ℂ) = (starRingEnd ℂ) ⟨D * σ - zt', zh'⟩ := rfl
        rw [dist_comm, dist_eq_norm, e2, norm_mul, hf, one_mul, e3, Complex.norm_conj]
      have hzt2 := abs_le.1 azt'
      have h3 := norm_le_re_add (w := (⟨D * σ - zt', zh'⟩ : ℂ)) hσ0 (show σ ≤ D * σ - zt' by
        linarith [hzt2.2])
      change _ ≤ D * σ - zt' + zh' ^ 2 / (2 * σ) at h3
      rw [e]
      refine h3.trans (add_le_add le_rfl ?_)
      rw [div_le_iff₀ (by positivity)]
      have := small zh' azh'
      have : 0 ≤ σ * Q := by positivity
      linarith
    have U2 : dist z z' ≤ σ + zt' - zt + 4 * Q := by
      have e : dist z z' = ‖(⟨σ + zt' - zt, zh' - zh⟩ : ℂ)‖ := by
        have e : (⟨σ + zt' - zt, zh' - zh⟩ : ℂ) = (σ : ℂ) + ⟨zt', zh'⟩ - ⟨zt, zh⟩ := by
          apply Complex.ext
          · simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re]
          · simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, zero_add]
        have e2 : z' - z = f * ⟨σ + zt' - zt, zh' - zh⟩ := by
          rw [e]
          conv_lhs => rw [ez', ez, hx1]
          ring
        rw [dist_comm, dist_eq_norm, e2, norm_mul, hf, one_mul]
      have hzt2 := abs_le.1 azt
      have hzt2' := abs_le.1 azt'
      have h3 := norm_le_re_add (w := (⟨σ + zt' - zt, zh' - zh⟩ : ℂ)) (show 0 < σ / 2 by positivity)
        (show σ / 2 ≤ σ + zt' - zt by linarith [hzt2.2, hzt2'.1])
      change _ ≤ σ + zt' - zt + (zh' - zh) ^ 2 / (2 * (σ / 2)) at h3
      rw [e]
      refine h3.trans (add_le_add le_rfl ?_)
      rw [div_le_iff₀ (by positivity)]
      have h4 : |zh' - zh| ≤ 2 * W := (abs_sub _ _).trans (by linarith)
      have h5 := pow_le_pow_left₀ (abs_nonneg _) h4 2
      rw [sq_abs, mul_pow, hWQ] at h5
      linarith
    -- the contradiction
    have hj1 : 1 ≤ |(j : ℝ)| := by linarith
    have hhj : (j : ℝ) ^ 2 * Q / 4 ≤ h ^ 2 / σ := by
      have h3 : |(j : ℝ)| * W / 2 ≤ |h| := by
        have h4 := abs_sub_abs_le_abs_sub ((j : ℝ) * W) h
        rw [abs_sub_comm, abs_mul, abs_of_pos hW0] at h4
        have h5 := mul_le_mul_of_nonneg_right hj1 hW0.le
        linarith
      have h6 := pow_le_pow_left₀ (by positivity) h3 2
      rw [sq_abs, div_pow, mul_pow, sq_abs, hWQ] at h6
      rw [le_div_iff₀ hσ0]
      exact le_trans (le_of_eq (by ring)) h6
    have hj28 : 28 * Cg ≤ (j : ℝ) ^ 2 := by
      have h3 : 28 * Cg ≤ |(j : ℝ)| := by linarith
      rw [← sq_abs, pow_two]
      exact h3.trans (le_mul_of_one_le_left (abs_nonneg _) hj1)
    have gain : (j : ℝ) ^ 2 * Q / (2 * Cg) ≤ 2 * (h ^ 2 / (Cg * σ)) := by
      have h3 := div_le_div_of_nonneg_right hhj hCg0.le
      rw [div_div, div_div, mul_comm σ Cg] at h3
      have e : (j : ℝ) ^ 2 * Q / (2 * Cg) = 2 * ((j : ℝ) ^ 2 * Q / (4 * Cg)) := by ring
      linarith
    have big : 7 * Q ≤ (j : ℝ) ^ 2 * Q / (4 * Cg) := by
      rw [le_div_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_right hj28 hQ0.le
      linarith
    have e5 : (j : ℝ) ^ 2 * Q / (2 * Cg) = 5 * th j + (j : ℝ) ^ 2 * Q / (4 * Cg) := by
      simp only [hth]; ring
    have g1 := (abs_le.1 (l1.trans (le_abs_self _))).2
    have g2 := (abs_le.1 (l2.trans (le_abs_self _))).2
    have g3 := (abs_le.1 (l3.trans (le_abs_self _))).2
    have g4 := (abs_le.1 (d4.trans (le_abs_self _))).1
    have g5 := (abs_le.1 (d5.trans (le_abs_self _))).1
    rw [d0y] at g4
    rw [dyw] at g5
    have esum : D * σ + t + ((1 + D) * σ - t) = D * σ + σ + D * σ := by ring
    linarith
  -- the probabilities
  have P1 : P Bad1 ≤ ENNReal.ofReal (2 * exp (-c * H ^ 2)) := by
    have h1 := hNb.tail σ
    rw [← ofReal_measureReal (measure_ne_top P Bad1)]
    refine ENNReal.ofReal_le_ofReal (h1.trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_)
      two_pos.le))
    have h2 : c ≤ 1 / Ch := by rw [hc]; exact min_le_right _ _
    have h3 := mul_le_mul h2 hHσ (sq_nonneg H) (by positivity)
    have e : 1 / Ch * σ = σ / Ch := by ring
    linarith
  have P2 : P Bad2 ≤ ENNReal.ofReal (2 * exp (-c * H ^ 2)) := by
    have h1 := hZ2.tail σ
    rw [← ofReal_measureReal (measure_ne_top P Bad2)]
    refine ENNReal.ofReal_le_ofReal (h1.trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_)
      two_pos.le))
    have h2 : c ≤ 1 / (C1 * M) := by rw [hc]; exact (min_le_left _ _).trans (min_le_right _ _)
    have h3 : H ^ 2 * Q ≤ σ := by
      have h4 := pow_le_pow_left₀ hH hHW 2
      rw [div_pow, hW2, le_div_iff₀ (by positivity)] at h4
      refine le_of_mul_le_mul_right ?_ hσ0
      exact le_trans (le_of_eq (by ring)) (h4.trans_eq (by ring))
    have hCM : 0 < C1 * M := mul_pos hC1 (one_pos.trans_le hM1)
    have h5 : c * H ^ 2 ≤ σ / (C1 * M * Q) := by
      rw [le_div_iff₀ (mul_pos hCM hQ0)]
      have h6 : c * (C1 * M) ≤ 1 := (le_div_iff₀ hCM).1 h2
      have h7 := mul_le_mul h6 h3 (mul_nonneg (sq_nonneg H) hQ0.le) zero_le_one
      exact le_trans (le_of_eq (by ring)) (h7.trans_eq (one_mul _))
    linarith
  have Ptail : ∀ (Z : Ω → ℝ), ExpBound P Z (C1 * M * Q) → ∀ j : ℤ,
      P {a | th j ≤ |Z a|} ≤ ENNReal.ofReal (2 * exp (-κ * (j : ℝ) ^ 2)) := by
    intro Z hZ j
    rw [← ofReal_measureReal (measure_ne_top _ _)]
    refine ENNReal.ofReal_le_ofReal ((hZ.tail _).trans
      (mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) two_pos.le))
    have h1 : κ ≤ 1 / (20 * Cg * (C1 * M)) := by rw [hκ]; exact min_le_left _ _
    have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (j : ℝ))
    have e : th j / (C1 * M * Q) = 1 / (20 * Cg * (C1 * M)) * (j : ℝ) ^ 2 := by
      have hM0 : M ≠ 0 := (one_pos.trans_le hM1).ne'
      simp only [hth]
      field_simp
    linarith
  set term : ℤ → ℝ := fun j => 10 * (1024 * R + 5) * (4 / κ) * exp (-c * H ^ 2) * f0 j with hterm
  have P3 : ∀ j : ℤ, P (⋃ i ∈ Finset.Icc (-I j) (I j), Ev i j) ≤ ENNReal.ofReal (term j) := by
    intro j
    by_cases hj : H / 2 ≤ |(j : ℝ)|
    swap
    · have e : (⋃ i ∈ Finset.Icc (-I j) (I j), Ev i j) = ∅ := by
        simp only [iUnion_eq_empty]
        intro i _
        refine eq_empty_of_forall_notMem fun a ha => hj ha.2.1
      rw [e, measure_empty]
      exact zero_le
    have each : ∀ i ∈ Finset.Icc (-I j) (I j),
        P (Ev i j) ≤ ENNReal.ofReal (10 * exp (-κ * (j : ℝ) ^ 2)) := by
      intro i _
      by_cases h : ok i j
      swap
      · have e : Ev i j = ∅ := eq_empty_of_forall_notMem fun a ha => h ha.1
        rw [e, measure_empty]
        exact zero_le
      have sub : Ev i j ⊆ {a | th j ≤ |Z1 a|} ∪ {a | th j ≤ |Z2 a|} ∪ {a | th j ≤ |Z3 a|}
          ∪ {a | th j ≤ |Z4 i j a|} ∪ {a | th j ≤ |Z5 i j a|} := by
        intro a ha
        rcases ha.2.2 with k | k | k | k | k
        · exact Or.inl (Or.inl (Or.inl (Or.inl k)))
        · exact Or.inl (Or.inl (Or.inl (Or.inr k)))
        · exact Or.inl (Or.inl (Or.inr k))
        · exact Or.inl (Or.inr k)
        · exact Or.inr k
      refine (measure_mono sub).trans ?_
      refine (measure_union_le _ _).trans ?_
      refine (add_le_add (measure_union_le _ _) le_rfl).trans ?_
      refine (add_le_add (add_le_add (measure_union_le _ _) le_rfl) le_rfl).trans ?_
      refine (add_le_add (add_le_add (add_le_add (measure_union_le _ _) le_rfl) le_rfl)
        le_rfl).trans ?_
      refine (add_le_add (add_le_add (add_le_add (add_le_add (Ptail Z1 hZ1 j) (Ptail Z2 hZ2 j))
        (Ptail Z3 hZ3 j)) (Ptail _ (hZ4 i j h) j)) (Ptail _ (hZ5 i j h) j)).trans ?_
      have e0 : 0 ≤ 2 * exp (-κ * (j : ℝ) ^ 2) := by positivity
      rw [← ENNReal.ofReal_add e0 e0, ← ENNReal.ofReal_add (add_nonneg e0 e0) e0,
        ← ENNReal.ofReal_add (add_nonneg (add_nonneg e0 e0) e0) e0,
        ← ENNReal.ofReal_add (add_nonneg (add_nonneg (add_nonneg e0 e0) e0) e0) e0]
      exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ each).trans ?_)
    rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hR0 : (0 : ℝ) ≤ R := by linarith
    have hI0 : 0 ≤ I j := by
      simp only [hI]
      have : (0 : ℤ) ≤ ⌈512 * R * (1 + |(j : ℝ)|)⌉ := Int.ceil_nonneg (by positivity)
      omega
    have hcard : ((Finset.Icc (-I j) (I j)).card : ℝ) ≤ (1024 * R + 5) * (1 + |(j : ℝ)|) := by
      have e : (Finset.Icc (-I j) (I j)).card = (2 * I j + 1).toNat := by
        rw [Int.card_Icc]; congr 1; ring
      have e2 : (((2 * I j + 1).toNat : ℕ) : ℝ) = 2 * (I j : ℝ) + 1 := by
        have := Int.toNat_of_nonneg (show 0 ≤ 2 * I j + 1 by omega)
        exact_mod_cast this
      rw [e, e2]
      have h1 : ((I j : ℤ) : ℝ) ≤ 512 * R * (1 + |(j : ℝ)|) + 2 := by
        simp only [hI]
        push_cast
        have := Int.ceil_lt_add_one (512 * R * (1 + |(j : ℝ)|))
        linarith
      have h2 : 0 ≤ |(j : ℝ)| := abs_nonneg _
      linarith
    have hpoly : 1 + |(j : ℝ)| ≤ 4 / κ * exp (κ / 4 * |(j : ℝ)|) := by
      have h1 := add_one_le_exp (κ / 4 * |(j : ℝ)|)
      rw [div_mul_eq_mul_div, le_div_iff₀ hκ0]
      have h2 : κ * |(j : ℝ)| = 4 * (κ / 4 * |(j : ℝ)|) := by ring
      linarith
    have hgauss : exp (-κ * (j : ℝ) ^ 2) ≤ exp (-c * H ^ 2) * exp (-(κ / 2) * |(j : ℝ)|) := by
      rw [← exp_add]
      refine exp_le_exp.2 ?_
      have h1 : H ^ 2 / 4 ≤ (j : ℝ) ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) hj 2
        rw [sq_abs, div_pow] at this
        linarith
      have h2 : |(j : ℝ)| ≤ (j : ℝ) ^ 2 := by
        have h3 : 1 ≤ |(j : ℝ)| := by linarith
        rw [← sq_abs, pow_two]
        exact le_mul_of_one_le_left (abs_nonneg _) h3
      have h4 : c ≤ κ / 8 := by rw [hc]; exact (min_le_left _ _).trans (min_le_left _ _)
      have h5 := mul_le_mul_of_nonneg_right h4 (sq_nonneg H)
      have h6 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ κ / 2 by positivity)
      have h7 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ κ / 2 by positivity)
      linarith
    have h1 := mul_le_mul hcard (mul_le_mul_of_nonneg_left hgauss (show (0 : ℝ) ≤ 10 by norm_num))
      (by positivity) (by positivity)
    refine h1.trans ?_
    have h2 := mul_le_mul_of_nonneg_left hpoly (show 0 ≤ (1024 * R + 5) *
      (10 * (exp (-c * H ^ 2) * exp (-(κ / 2) * |(j : ℝ)|))) by positivity)
    have e : exp (κ / 4 * |(j : ℝ)|) * exp (-(κ / 2) * |(j : ℝ)|) = f0 j := by
      simp only [hf0]
      rw [← exp_add]; congr 1; ring
    simp only [hterm]
    rw [← e]
    refine le_trans (le_of_eq (by ring)) (h2.trans_eq (by ring))
  have hterm0 : ∀ j, 0 ≤ term j := fun j => by
    have : 0 ≤ 1024 * R + 5 := by linarith
    simp only [hterm, hf0]
    positivity
  have hterms : Summable term := hf0s.mul_left _
  have P4 : P (⋃ j : ℤ, ⋃ i ∈ Finset.Icc (-I j) (I j), Ev i j)
      ≤ ENNReal.ofReal (G * exp (-c * H ^ 2)) := by
    refine (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum P3).trans (le_of_eq ?_))
    rw [← ENNReal.ofReal_tsum_of_nonneg hterm0 hterms]
    congr 1
    simp only [hterm]
    rw [tsum_mul_left, ← hSf, hG]
    ring
  refine (measure_mono_ae incl).trans ((measure_union_le _ _).trans
    ((add_le_add (measure_union_le _ _) le_rfl).trans ?_))
  refine (add_le_add (add_le_add P1 P2) P4).trans ?_
  have e0 := exp_pos (-c * H ^ 2)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have : 2 * exp (-c * H ^ 2) + 2 * exp (-c * H ^ 2) + G * exp (-c * H ^ 2)
      = (4 + G) * exp (-c * H ^ 2) := by ring
  rw [this]
  refine mul_le_mul_of_nonneg_right ?_ e0.le
  rw [hC]
  linarith [exp_pos (c * H0 ^ 2)]

end Ch2
end ProximityRoutesKPZ
