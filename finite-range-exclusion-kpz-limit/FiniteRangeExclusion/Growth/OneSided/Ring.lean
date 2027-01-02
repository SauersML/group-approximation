/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Exact.RingMain

/-!
# The sum over all sites of the product of the two influences, under a tilted weight

`Exact/RingMain` compares the influence of a site backwards and forwards in time on closed paths
with the uniform weight.  Here the closed path `a` has the weight `exp (-∑ z, κ z * a z)` with
`κ ≥ 0`: for instance `κ` at two sites on either side of `y` makes the slopes near `y` those of a
corner, up on the left and down on the right.  The weight is modular for minimum and maximum and it
decreases.  So two uses of the inequality of Harris, with the balance of minima and maxima, give
`sum_product_le`: the sum over all sites `x` of the mean of (influence of `y` backwards) times
(influence of `y` on `x` forwards) is at most twice the mean of the first factor.  It holds for
every asymmetry and every time, without error.  This is steps 2, 4 and 5 of `NOASEP.md`.
-/

@[expose] public section

set_option autoImplicit false

open Finset Function
open scoped FinsetFamily

namespace FiniteRangeExclusion.Growth.OneSided

open FiniteRangeExclusion.Growth.Exact

/-! ### Harris with a modular weight -/

/-- On a finite set closed under minimum and maximum, with a weight that is modular, an increasing
and a decreasing function are negatively correlated. -/
theorem harris_weight {α : Type*} [DistribLattice α] [DecidableEq α] {P : Finset α}
    (hi : ∀ a ∈ P, ∀ b ∈ P, a ⊓ b ∈ P) (hs : ∀ a ∈ P, ∀ b ∈ P, a ⊔ b ∈ P) {w f g : α → ℝ}
    (hw : ∀ a, 0 ≤ w a) (hmod : ∀ a ∈ P, ∀ b ∈ P, w a * w b = w (a ⊓ b) * w (a ⊔ b))
    (hf : ∀ a ∈ P, ∀ b ∈ P, a ≤ b → f b ≤ f a) (hg : ∀ a ∈ P, ∀ b ∈ P, a ≤ b → g a ≤ g b) :
    (∑ a ∈ P, w a) * ∑ a ∈ P, w a * (f a * g a) ≤
      (∑ a ∈ P, w a * f a) * ∑ a ∈ P, w a * g a := by
  obtain ⟨M, hM⟩ : ∃ M, ∀ a ∈ P, f a ≤ M := ⟨∑ a ∈ P, |f a|, fun a ha ↦ (le_abs_self _).trans
    (single_le_sum (f := fun a ↦ |f a|) (fun _ _ ↦ abs_nonneg _) ha)⟩
  obtain ⟨m, hm⟩ : ∃ m, ∀ a ∈ P, m ≤ g a := ⟨-∑ a ∈ P, |g a|, fun a ha ↦
    (neg_le_neg (single_le_sum (f := fun a ↦ |g a|) (fun _ _ ↦ abs_nonneg _) ha)).trans
      (neg_abs_le _)⟩
  obtain ⟨F, hF⟩ : ∃ F : α → ℝ, F = fun a ↦ if a ∈ P then w a * (M - f a) else 0 := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : α → ℝ, G = fun a ↦ if a ∈ P then w a * (g a - m) else 0 := ⟨_, rfl⟩
  obtain ⟨χ, hχ⟩ : ∃ χ : α → ℝ, χ = fun a ↦ if a ∈ P then w a else 0 := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : α → ℝ,
      H = fun a ↦ if a ∈ P then w a * ((M - f a) * (g a - m)) else 0 := ⟨_, rfl⟩
  have F1 : ∀ a ∈ P, F a = w a * (M - f a) := fun a ha ↦ by
    rw [hF]
    exact if_pos ha
  have G1 : ∀ a ∈ P, G a = w a * (g a - m) := fun a ha ↦ by
    rw [hG]
    exact if_pos ha
  have χ1 : ∀ a ∈ P, χ a = w a := fun a ha ↦ by
    rw [hχ]
    exact if_pos ha
  have H1 : ∀ a ∈ P, H a = w a * ((M - f a) * (g a - m)) := fun a ha ↦ by
    rw [hH]
    exact if_pos ha
  have F0 : ∀ a, a ∉ P → F a = 0 := fun a ha ↦ by
    rw [hF]
    exact if_neg ha
  have G0 : ∀ a, a ∉ P → G a = 0 := fun a ha ↦ by
    rw [hG]
    exact if_neg ha
  have Fn : ∀ a, 0 ≤ F a := fun a ↦ by
    by_cases ha : a ∈ P
    · rw [F1 a ha]
      exact mul_nonneg (hw a) (sub_nonneg.2 (hM a ha))
    · exact (F0 a ha).ge
  have Gn : ∀ a, 0 ≤ G a := fun a ↦ by
    by_cases ha : a ∈ P
    · rw [G1 a ha]
      exact mul_nonneg (hw a) (sub_nonneg.2 (hm a ha))
    · exact (G0 a ha).ge
  have χn : ∀ a, 0 ≤ χ a := fun a ↦ by
    rw [hχ]
    dsimp only
    split_ifs
    · exact hw a
    · exact le_rfl
  have Hn : ∀ a, 0 ≤ H a := fun a ↦ by
    rw [hH]
    dsimp only
    split_ifs with ha
    · exact mul_nonneg (hw a) (mul_nonneg (sub_nonneg.2 (hM a ha)) (sub_nonneg.2 (hm a ha)))
    · exact le_rfl
  have h : ∀ a b, F a * G b ≤ χ (a ⊓ b) * H (a ⊔ b) := by
    intro a b
    by_cases ha : a ∈ P
    · by_cases hb : b ∈ P
      · have hab := hs a ha b hb
        rw [F1 a ha, G1 b hb, χ1 _ (hi a ha b hb), H1 _ hab]
        have e : w a * (M - f a) * (w b * (g b - m)) =
            (w a * w b) * ((M - f a) * (g b - m)) := by ring
        have e' : w (a ⊓ b) * (w (a ⊔ b) * ((M - f (a ⊔ b)) * (g (a ⊔ b) - m))) =
            (w (a ⊓ b) * w (a ⊔ b)) * ((M - f (a ⊔ b)) * (g (a ⊔ b) - m)) := by ring
        rw [e, e', hmod a ha b hb]
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hw _) (hw _))
        exact mul_le_mul (sub_le_sub_left (hf a ha _ hab le_sup_left) M)
          (sub_le_sub_right (hg b hb _ hab le_sup_right) m) (sub_nonneg.2 (hm b hb))
          (sub_nonneg.2 (hM _ hab))
      · rw [G0 b hb, mul_zero]
        exact mul_nonneg (χn _) (Hn _)
    · rw [F0 a ha, zero_mul]
      exact mul_nonneg (χn _) (Hn _)
  have k := four_functions_theorem F G χ H Fn Gn χn Hn h P P
  have k1 : ∑ a ∈ P ⊼ P, χ a ≤ ∑ a ∈ P, w a :=
    (sum_le_sum_of_subset_of_nonneg (infs_subset_iff.2 hi) fun a _ _ ↦ χn a).trans
      (le_of_eq (sum_congr rfl χ1))
  have k2 : ∑ a ∈ P ⊻ P, H a ≤ ∑ a ∈ P, H a :=
    sum_le_sum_of_subset_of_nonneg (sups_subset_iff.2 hs) fun a _ _ ↦ Hn a
  have k3 := k.trans (mul_le_mul k1 k2 (sum_nonneg fun a _ ↦ Hn a)
    (sum_nonneg fun a _ ↦ hw a))
  have e1 : ∑ a ∈ P, F a = M * ∑ a ∈ P, w a - ∑ a ∈ P, w a * f a := by
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun a ha ↦ by
      rw [F1 a ha]
      ring
  have e2 : ∑ a ∈ P, G a = ∑ a ∈ P, w a * g a - m * ∑ a ∈ P, w a := by
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun a ha ↦ by
      rw [G1 a ha]
      ring
  have e3 : ∑ a ∈ P, H a =
      M * ∑ a ∈ P, w a * g a - M * m * ∑ a ∈ P, w a - ∑ a ∈ P, w a * (f a * g a) +
        m * ∑ a ∈ P, w a * f a := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun a ha ↦ by
      rw [H1 a ha]
      ring
  rw [e1, e2, e3] at k3
  linear_combination k3

/-! ### The tilted weight -/

variable {N : ℕ} [NeZero N]

/-- The weight of a closed path. -/
noncomputable def tilt (κ : ZMod N → ℝ) (a : ZMod N → ℤ) : ℝ :=
  Real.exp (-∑ z, κ z * (a z : ℝ))

theorem tilt_mod (κ : ZMod N → ℝ) (a b : ZMod N → ℤ) :
    tilt κ a * tilt κ b = tilt κ (a ⊓ b) * tilt κ (a ⊔ b) := by
  have key : ∀ z, κ z * (((a ⊓ b) z : ℤ) : ℝ) + κ z * (((a ⊔ b) z : ℤ) : ℝ) =
      κ z * (a z : ℝ) + κ z * (b z : ℝ) := fun z ↦ by
    have k : (((a ⊓ b) z : ℤ) : ℝ) + (((a ⊔ b) z : ℤ) : ℝ) = (a z : ℝ) + b z := by
      exact_mod_cast min_add_max (a z) (b z)
    rw [← mul_add, ← mul_add, k]
  have sum := Finset.sum_congr (s₁ := Finset.univ) rfl fun z _ ↦ key z
  rw [sum_add_distrib, sum_add_distrib] at sum
  unfold tilt
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  linear_combination sum

theorem tilt_anti {κ : ZMod N → ℝ} (hκ : ∀ z, 0 ≤ κ z) {a b : ZMod N → ℤ} (hab : a ≤ b) :
    tilt κ b ≤ tilt κ a := by
  refine Real.exp_le_exp.2 (neg_le_neg (sum_le_sum fun z _ ↦ ?_))
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hab z) (hκ z)

/-! ### The product -/

variable {c c' t : ℝ} {u : (ZMod N → ℤ) → ℝ} {κ : ZMod N → ℝ}

/-- The product of the two influences under the tilted weight is at most the product of the
backward influence under the weight and the forward influence under the uniform weight. -/
theorem product_le (hu : Valley c' u) (hN : 7 ≤ N) (hc : 0 ≤ c) (ht : 0 ≤ t)
    (hκ : ∀ z, 0 ≤ κ z) (y x : ZMod N)
    (pos : ∀ a ∈ arcs y, 0 ≤ resp y u fun z ↦ -a z) :
    (#(arcs y) : ℝ) *
        ∑ a ∈ arcs y, tilt κ a * (resp y u (fun z ↦ -a z) * resp y (level c t x) a) ≤
      (∑ a ∈ arcs y, tilt κ a * resp y u fun z ↦ -a z) *
        ∑ a ∈ arcs y, resp y (level c t x) a := by
  classical
  have hv : Valley c (level c t x) :=
    meanHeightValley (fun x : ZMod N ↦ x) x (long_ring hN) hc ht
  have hi : ∀ a ∈ arcs y, ∀ b ∈ arcs y, a ⊓ b ∈ arcs y := fun a ha b hb ↦
    mem_arcs.2 ((mem_arcs.1 ha).inf (mem_arcs.1 hb))
  have hs : ∀ a ∈ arcs y, ∀ b ∈ arcs y, a ⊔ b ∈ arcs y := fun a ha b hb ↦
    mem_arcs.2 ((mem_arcs.1 ha).sup (mem_arcs.1 hb))
  have mono : ∀ a ∈ arcs y, ∀ b ∈ arcs y, a ≤ b →
      resp y (level c t x) a ≤ resp y (level c t x) b := fun a ha b hb hab ↦
    hv.resp_mono (mem_arcs.1 hb) (mem_arcs.1 ha) hab
  have wpos : ∀ a : ZMod N → ℤ, 0 ≤ tilt κ a := fun a ↦ (Real.exp_pos _).le
  have first := harris_weight hi hs (w := tilt κ) (f := fun a ↦ resp y u fun z ↦ -a z)
    (g := resp y (level c t x)) wpos (fun a _ b _ ↦ tilt_mod κ a b)
    (fun a ha b hb hab ↦ hu.resp_opp_anti (mem_arcs.1 hb) (mem_arcs.1 ha) hab) mono
  have second := harris_weight hi hs (w := fun _ ↦ (1 : ℝ)) (f := tilt κ)
    (g := resp y (level c t x)) (fun _ ↦ zero_le_one) (fun _ _ _ _ ↦ rfl)
    (fun a _ b _ hab ↦ tilt_anti hκ hab) mono
  simp only [one_mul, sum_const, nsmul_eq_mul, mul_one] at second
  rcases (arcs y).eq_empty_or_nonempty with e | ne
  · simp [e]
  have W : 0 < ∑ a ∈ arcs y, tilt κ a := sum_pos (fun a _ ↦ Real.exp_pos _) ne
  have A : 0 ≤ ∑ a ∈ arcs y, tilt κ a * resp y u fun z ↦ -a z :=
    sum_nonneg fun a ha ↦ mul_nonneg (wpos a) (pos a ha)
  refine le_of_mul_le_mul_left ?_ W
  have k1 := mul_le_mul_of_nonneg_left first (Nat.cast_nonneg (α := ℝ) #(arcs y))
  have k2 := mul_le_mul_of_nonneg_left second A
  linear_combination k1 + k2

/-- **Summed over all sites, the product is at most twice the backward influence.** -/
theorem sum_product_le (hu : Valley c' u) (hN : 7 ≤ N) (hc : 0 ≤ c) (ht : 0 ≤ t)
    (hκ : ∀ z, 0 ≤ κ z) (y : ZMod N)
    (pos : ∀ a ∈ arcs y, 0 ≤ resp y u fun z ↦ -a z) :
    ∑ x, ∑ a ∈ arcs y, tilt κ a * (resp y u (fun z ↦ -a z) * resp y (level c t x) a) ≤
      2 * ∑ a ∈ arcs y, tilt κ a * resp y u fun z ↦ -a z := by
  rcases (arcs y).eq_empty_or_nonempty with e | ne
  · simp [e]
  have n : (0 : ℝ) < #(arcs y) := by exact_mod_cast card_pos.2 ne
  have total : ∑ x, ∑ a ∈ arcs y, resp y (level c t x) a = 2 * (#(arcs y) : ℝ) := by
    rw [← sum_resp (σ := 1) (Or.inl rfl) c t y]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [resp_swap c t x y]
    refine sum_congr rfl fun a _ ↦ ?_
    have e : pose 1 0 a = a := by
      funext z
      change 1 * a z + 0 = a z
      ring
    rw [e]
  refine le_of_mul_le_mul_left ?_ n
  rw [mul_sum]
  refine (sum_le_sum fun x _ ↦ product_le hu hN hc ht hκ y x pos).trans (le_of_eq ?_)
  rw [← mul_sum, total]
  ring

end FiniteRangeExclusion.Growth.OneSided
