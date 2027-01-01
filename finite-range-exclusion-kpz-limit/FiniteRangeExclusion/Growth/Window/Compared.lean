/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Window.Small
public import Mathlib.Analysis.RCLike.Basic

/-!
# The strong move dominates every perturbation

For increasing functions `F`, `G` on a class of paths, the mean of `F * (G - strong G)` is at least a
constant times the product of the oscillations of `F` and of `G` (`lowerBound_holds`).  For a balanced
matrix `V` and arbitrary functions, the mean of `F * V G` is at most a constant times the same product
(`upperBound_holds`).  Together: `V` is dominated by the strong move (`compared_holds`).

For the lower bound, write the strong move as a mixture of words of `n` rings.  The loss after `n + 1`
rings is `2 m` times the loss after `n` rings plus the energy between `F` and the function after `n`
rings (`loss_succ`).  All these terms are nonnegative, and by the connection of flips the energy
contains the product of the largest differences of `F` and of `G`.
-/

@[expose] public section

set_option autoImplicit false

open Finset Matrix

namespace FiniteRangeExclusion.Growth.Window

variable {m : ℕ}

/-! ### Upper bound -/

section Upper

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The columns of a matrix that connects only paths with the same ends sum to zero also over one
class. -/
theorem sum_class_col {v : Steps m → Steps m → 𝕜} (hv : ∀ s t, v s t ≠ 0 → SameEnds s t)
    (hcol : ∀ t, ∑ s, v s t = 0) (o t : Steps m) : ∑ s with SameEnds o s, v s t = 0 := by
  by_cases ht : SameEnds o t
  · rw [← hcol t]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun s _ hs ↦ ?_
    by_contra h
    exact hs (mem_filter.2 ⟨mem_univ s, ht.trans (hv s t h).symm⟩)
  · refine Finset.sum_eq_zero fun s hs ↦ ?_
    by_contra h
    exact ht ((mem_filter.1 hs).2.trans (hv s t h))

theorem norm_classMean_le {v : Steps m → Steps m → 𝕜} (hv : ∀ s t, v s t ≠ 0 → SameEnds s t)
    (hrow : ∀ s, ∑ t, v s t = 0) (hcol : ∀ t, ∑ s, v s t = 0) (o : Steps m) {F G : Steps m → 𝕜}
    {a b : ℝ} (hF : ∀ s t, SameEnds o s → SameEnds o t → ‖F s - F t‖ ≤ a)
    (hG : ∀ s t, SameEnds o s → SameEnds o t → ‖G s - G t‖ ≤ b) :
    ‖classMean o fun s ↦ F s * ∑ t, v s t * G t‖ ≤ (∑ s, ∑ t, ‖v s t‖) * (a * b) := by
  have ho : SameEnds o o := SameEnds.refl o
  have ha : 0 ≤ a := (norm_nonneg _).trans (hF o o ho ho)
  have hb : 0 ≤ b := (norm_nonneg _).trans (hG o o ho ho)
  have e1 : ∀ s, ∑ t, v s t * G t = ∑ t, v s t * (G t - G o) := by
    intro s
    have h1 : ∑ t, v s t * (G t - G o) = ∑ t, v s t * G t - (∑ t, v s t) * G o := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun t _ ↦ by ring
    rw [h1, hrow, zero_mul, sub_zero]
  have e2 : ∑ s with SameEnds o s, F o * ∑ t, v s t * (G t - G o) = 0 := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun t _ ↦ ?_)
    rw [← Finset.sum_mul, sum_class_col hv hcol, zero_mul]
  have e3 : ∑ s with SameEnds o s, F s * ∑ t, v s t * G t =
      ∑ s with SameEnds o s, (F s - F o) * ∑ t, v s t * (G t - G o) := by
    have h1 : ∑ s with SameEnds o s, (F s - F o) * ∑ t, v s t * (G t - G o) =
        ∑ s with SameEnds o s, F s * ∑ t, v s t * (G t - G o) -
          ∑ s with SameEnds o s, F o * ∑ t, v s t * (G t - G o) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s _ ↦ sub_mul _ _ _
    rw [h1, e2, sub_zero]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [e1]
  have h2 : ∀ s, SameEnds o s →
      ‖(F s - F o) * ∑ t, v s t * (G t - G o)‖ ≤ (∑ t, ‖v s t‖) * (a * b) := by
    intro s hs
    have h3 : ‖∑ t, v s t * (G t - G o)‖ ≤ (∑ t, ‖v s t‖) * b := by
      rw [Finset.sum_mul]
      refine norm_sum_le_of_le _ fun t _ ↦ ?_
      rw [norm_mul]
      by_cases h : v s t = 0
      · rw [h, norm_zero, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left (hG t o (hs.trans (hv s t h)) ho) (norm_nonneg _)
    rw [norm_mul]
    calc ‖F s - F o‖ * ‖∑ t, v s t * (G t - G o)‖ ≤ a * ((∑ t, ‖v s t‖) * b) :=
          mul_le_mul (hF s o hs ho) h3 (norm_nonneg _) ha
      _ = (∑ t, ‖v s t‖) * (a * b) := by ring
  have h4 : ‖∑ s with SameEnds o s, F s * ∑ t, v s t * G t‖ ≤
      (∑ s, ∑ t, ‖v s t‖) * (a * b) := by
    rw [e3]
    calc ‖∑ s with SameEnds o s, (F s - F o) * ∑ t, v s t * (G t - G o)‖
        ≤ ∑ s with SameEnds o s, (∑ t, ‖v s t‖) * (a * b) :=
          norm_sum_le_of_le _ fun s hs ↦ h2 s (mem_filter.1 hs).2
      _ ≤ ∑ s, (∑ t, ‖v s t‖) * (a * b) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun s _ _ ↦
            mul_nonneg (Finset.sum_nonneg fun t _ ↦ norm_nonneg _) (mul_nonneg ha hb)
      _ = (∑ s, ∑ t, ‖v s t‖) * (a * b) := (Finset.sum_mul _ _ _).symm
  have h5 : 1 ≤ #{s : Steps m | SameEnds o s} :=
    Finset.card_pos.2 ⟨o, mem_filter.2 ⟨mem_univ o, ho⟩⟩
  rw [classMean, norm_div, RCLike.norm_natCast]
  exact (div_le_self (norm_nonneg _) (Nat.one_le_cast.2 h5)).trans h4

end Upper

/-- **Lemma 2**, see `Statement.upperBound`. -/
theorem upperBound_holds : Statement.upperBound := by
  intro m V hV
  refine ⟨∑ s, ∑ t, ‖(V s t : ℂ)‖,
    Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun t _ ↦ norm_nonneg _, ?_⟩
  intro o F G a b hF hG
  refine norm_classMean_le (v := fun s t ↦ (V s t : ℂ)) (fun s t h ↦ hV.sameEnds s t fun e ↦ h ?_)
    (fun s ↦ ?_) (fun t ↦ ?_) o hF hG
  · change ((V s t : ℝ) : ℂ) = 0
    rw [e, Complex.ofReal_zero]
  · change ∑ t, ((V s t : ℝ) : ℂ) = 0
    rw [← Complex.ofReal_sum, hV.row_sum, Complex.ofReal_zero]
  · change ∑ s, ((V s t : ℝ) : ℂ) = 0
    rw [← Complex.ofReal_sum, hV.col_sum, Complex.ofReal_zero]

/-! ### Energy -/

/-- A flip takes a class to itself. -/
theorem sum_class_flip (o : Steps m) (j : Fin m) (f : Steps m → ℝ) :
    ∑ s with SameEnds o s, f (flip j s) = ∑ s with SameEnds o s, f s := by
  have h : ∀ s ∈ univ.filter fun s : Steps m ↦ SameEnds o s,
      flip j s ∈ univ.filter fun s : Steps m ↦ SameEnds o s := fun s hs ↦
    mem_filter.2 ⟨mem_univ _, (mem_filter.1 hs).2.trans (sameEnds_flip j s)⟩
  exact Finset.sum_nbij' (flip j) (flip j) h h (fun s _ ↦ flip_flip j s) (fun s _ ↦ flip_flip j s)
    fun s _ ↦ rfl

/-- Summation by parts for one site. -/
theorem sum_mul_sub_flip (o : Steps m) (j : Fin m) (F G : Steps m → ℝ) :
    ∑ s with SameEnds o s, F s * (G s - G (flip j s)) =
      1 / 2 * ∑ s with SameEnds o s, (F (flip j s) - F s) * (G (flip j s) - G s) := by
  have h1 : ∑ s with SameEnds o s, F (flip j s) * (G (flip j s) - G (flip j (flip j s))) =
      ∑ s with SameEnds o s, F s * (G s - G (flip j s)) :=
    sum_class_flip o j fun s ↦ F s * (G s - G (flip j s))
  have h2 : ∑ s with SameEnds o s, (F (flip j s) - F s) * (G (flip j s) - G s) =
      ∑ s with SameEnds o s, F (flip j s) * (G (flip j s) - G (flip j (flip j s))) +
        ∑ s with SameEnds o s, F s * (G s - G (flip j s)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [flip_flip]
    ring
  rw [h2, h1]
  ring

/-- The sum over all rings, compared with standing still. -/
theorem sub_rings (G : Steps m → ℝ) (s : Steps m) :
    2 * m * G s - rings G s = ∑ j : Fin m, (G s - G (flip j s)) := by
  have h1 : rings G s = ∑ j : Fin m, (G (flip j s) + G s) := by
    rw [rings, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fintype.sum_bool, hit_true, hit_false, rise_add_fall j G s]
  have h2 : ∑ j : Fin m, (G s - G (flip j s)) = ∑ _j : Fin m, 2 * G s -
      ∑ j : Fin m, (G (flip j s) + G s) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h2, h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- The energy between two functions in a class. -/
noncomputable def energy (o : Steps m) (F G : Steps m → ℝ) : ℝ :=
  ∑ j : Fin m, 1 / 2 * ∑ s with SameEnds o s, (F (flip j s) - F s) * (G (flip j s) - G s)

theorem sum_mul_sub_rings (o : Steps m) (F G : Steps m → ℝ) :
    ∑ s with SameEnds o s, F s * (2 * m * G s - rings G s) = energy o F G := by
  have h : ∀ s, F s * (2 * m * G s - rings G s) = ∑ j : Fin m, F s * (G s - G (flip j s)) := by
    intro s
    rw [sub_rings, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun s _ ↦ h s, Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ sum_mul_sub_flip o j F G

/-- Two increasing functions change in the same direction at every flip. -/
theorem flip_mul_nonneg {o : Steps m} {F G : Steps m → ℝ} (hF : IncreasingOn o F)
    (hG : IncreasingOn o G) {s : Steps m} (hs : SameEnds o s) (j : Fin m) :
    0 ≤ (F (flip j s) - F s) * (G (flip j s) - G s) := by
  have hs' : SameEnds o (flip j s) := hs.trans (sameEnds_flip j s)
  rcases inc_cases (s j.castSucc) with ⟨a, _⟩ | ⟨a, _⟩
  · rcases inc_cases (s j.succ) with ⟨b, _⟩ | ⟨b, _⟩
    · rw [flip_eq_self (a.trans b.symm), sub_self, zero_mul]
    · have h1 := below_flip (j := j) (s := flip j s) 0 ((flip_left j s).trans b)
      rw [flip_flip] at h1
      have h2 := mul_nonneg (sub_nonneg.2 (hF _ _ hs' hs h1)) (sub_nonneg.2 (hG _ _ hs' hs h1))
      have e : (F (flip j s) - F s) * (G (flip j s) - G s) =
          (F s - F (flip j s)) * (G s - G (flip j s)) := by ring
      rw [e]
      exact h2
  · have h1 := below_flip (j := j) (s := s) 0 a
    exact mul_nonneg (sub_nonneg.2 (hF _ _ hs hs' h1)) (sub_nonneg.2 (hG _ _ hs hs' h1))

theorem energy_nonneg {o : Steps m} {F G : Steps m → ℝ} (hF : IncreasingOn o F)
    (hG : IncreasingOn o G) : 0 ≤ energy o F G :=
  Finset.sum_nonneg fun j _ ↦ mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun _ hs ↦ flip_mul_nonneg hF hG (mem_filter.1 hs).2 j)

/-- One flip is one of the terms of the energy. -/
theorem le_energy {o : Steps m} {F G : Steps m → ℝ} (hF : IncreasingOn o F)
    (hG : IncreasingOn o G) {s : Steps m} (hs : SameEnds o s) (j : Fin m) :
    1 / 2 * ((F (flip j s) - F s) * (G (flip j s) - G s)) ≤ energy o F G := by
  have h1 : (F (flip j s) - F s) * (G (flip j s) - G s) ≤
      ∑ s with SameEnds o s, (F (flip j s) - F s) * (G (flip j s) - G s) :=
    Finset.single_le_sum (f := fun s ↦ (F (flip j s) - F s) * (G (flip j s) - G s))
      (fun _ ht ↦ flip_mul_nonneg hF hG (mem_filter.1 ht).2 j) (mem_filter.2 ⟨mem_univ s, hs⟩)
  have h2 : 1 / 2 * ∑ s with SameEnds o s, (F (flip j s) - F s) * (G (flip j s) - G s) ≤
      energy o F G :=
    Finset.single_le_sum
      (f := fun j : Fin m ↦
        1 / 2 * ∑ s with SameEnds o s, (F (flip j s) - F s) * (G (flip j s) - G s))
      (fun i _ ↦ mul_nonneg (by norm_num)
        (Finset.sum_nonneg fun _ ht ↦ flip_mul_nonneg hF hG (mem_filter.1 ht).2 i)) (mem_univ j)
  exact (mul_le_mul_of_nonneg_left h1 (by norm_num)).trans h2

/-! ### The loss after `n` rings -/

theorem dominated_self {o s t : Steps m} {G : Steps m → ℝ} (hG : IncreasingOn o G)
    (hs : SameEnds o s) (ht : SameEnds o t) : Dominated 0 s 0 t G G :=
  fun s' t' h1 h2 h3 ↦ hG s' t' (hs.trans h1) (ht.trans h2) h3

theorem increasingOn_rings {o : Steps m} {G : Steps m → ℝ} (hG : IncreasingOn o G) (n : ℕ) :
    IncreasingOn o (rings^[n] G) :=
  fun _ _ hs ht h ↦ rings_iterate_le n h (dominated_self hG hs ht)

/-- What the mean of `F * G` loses if `G` is replaced by the sum over all words of `n` rings. -/
noncomputable def loss (o : Steps m) (F G : Steps m → ℝ) (n : ℕ) : ℝ :=
  ∑ s with SameEnds o s, F s * ((2 * m : ℝ) ^ n * G s - rings^[n] G s)

theorem loss_succ (o : Steps m) (F G : Steps m → ℝ) (n : ℕ) :
    loss o F G (n + 1) = 2 * m * loss o F G n + energy o F (rings^[n] G) := by
  rw [← sum_mul_sub_rings, loss, loss, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Function.iterate_succ_apply', pow_succ]
  ring

theorem loss_nonneg {o : Steps m} {F G : Steps m → ℝ} (hF : IncreasingOn o F)
    (hG : IncreasingOn o G) (n : ℕ) : 0 ≤ loss o F G n := by
  induction n with
  | zero =>
    refine le_of_eq (Eq.symm (Finset.sum_eq_zero fun s _ ↦ ?_))
    rw [pow_zero, one_mul, Function.iterate_zero, id_eq, sub_self, mul_zero]
  | succ n ih =>
    rw [loss_succ]
    exact add_nonneg (mul_nonneg (by positivity) ih) (energy_nonneg hF (increasingOn_rings hG n))

/-- The loss of the strong move is a mixture. -/
theorem hasSum_loss (o : Steps m) (F G : Steps m → ℝ) :
    HasSum (fun n : ℕ ↦ Real.exp (-(2 * m)) * (n.factorial : ℝ)⁻¹ * loss o F G n)
      (∑ s with SameEnds o s, F s * (G s - (strong m *ᵥ G) s)) := by
  have h1 : ∀ s, HasSum (fun n : ℕ ↦ Real.exp (-(2 * m)) * (n.factorial : ℝ)⁻¹ *
      (F s * ((2 * m : ℝ) ^ n * G s - rings^[n] G s))) (F s * (G s - (strong m *ᵥ G) s)) := by
    intro s
    have h2 := ((hasSum_exp_real (2 * m)).mul_left (Real.exp (-(2 * m)))).mul_right (G s)
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at h2
    have h3 := (h2.sub (hasSum_strong G s)).mul_left (F s)
    have e : (fun n : ℕ ↦ Real.exp (-(2 * m)) * (n.factorial : ℝ)⁻¹ *
        (F s * ((2 * m : ℝ) ^ n * G s - rings^[n] G s))) = fun n : ℕ ↦
        F s * (Real.exp (-(2 * m)) * ((n.factorial : ℝ)⁻¹ * (2 * m : ℝ) ^ n) * G s -
          Real.exp (-(2 * m)) * ((n.factorial : ℝ)⁻¹ * rings^[n] G s)) := by
      funext n
      ring
    rw [e]
    exact h3
  have h4 := hasSum_sum fun s (_ : s ∈ univ.filter fun s : Steps m ↦ SameEnds o s) ↦ h1 s
  have e : (fun n : ℕ ↦ Real.exp (-(2 * m)) * (n.factorial : ℝ)⁻¹ * loss o F G n) = fun n : ℕ ↦
      ∑ s with SameEnds o s, Real.exp (-(2 * m)) * (n.factorial : ℝ)⁻¹ *
        (F s * ((2 * m : ℝ) ^ n * G s - rings^[n] G s)) := by
    funext n
    rw [loss, Finset.mul_sum]
  rw [e]
  exact h4

/-! ### Lower bound -/

/-- The oscillation of an increasing function is seen, up to a constant, at one flip. -/
theorem exists_flip {L : ℕ} (hL : WordBound m L) {o : Steps m} {F : Steps m → ℝ}
    (hF : IncreasingOn o F) {s t : Steps m} (hs : SameEnds o s) (ht : SameEnds o t)
    (hne : F s ≠ F t) : ∃ (w : Steps m) (j : Fin m), SameEnds o w ∧
      (w j.castSucc = false ∧ w j.succ = true) ∧ |F s - F t| ≤ L * (F (flip j w) - F w) := by
  by_cases hE : (univ.filter fun p : Steps m × Fin m ↦
      SameEnds o p.1 ∧ p.1 p.2.castSucc = false ∧ p.1 p.2.succ = true).Nonempty
  · obtain ⟨⟨w, j⟩, h1, h2⟩ := Finset.exists_max_image _
      (fun p : Steps m × Fin m ↦ F (flip p.2 p.1) - F p.1) hE
    obtain ⟨h3, h4⟩ := (mem_filter.1 h1).2
    refine ⟨w, j, h3, h4, ?_⟩
    have h5 : 0 ≤ F (flip j w) - F w :=
      sub_nonneg.2 (hF _ _ h3 (h3.trans (sameEnds_flip j w)) (below_flip 0 h4.1))
    exact osc_le hL h5 hF (fun u i hu hi ↦ h2 (u, i) (mem_filter.2 ⟨mem_univ _, hu, hi⟩)) ht hs
  · exfalso
    have h1 := osc_le hL le_rfl hF (fun u i hu hi ↦
      absurd ⟨(u, i), mem_filter.2 ⟨mem_univ _, hu, hi⟩⟩ hE) ht hs
    rw [mul_zero] at h1
    exact hne (sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm h1 (abs_nonneg _))))

/-- The loss of the strong move is at least a constant times the product of two flips. -/
theorem flips_le_loss {L : ℕ} (hL : WordBound m L) {o : Steps m} {F G : Steps m → ℝ}
    (hF : IncreasingOn o F) (hG : IncreasingOn o G) {w w' : Steps m} {i j : Fin m}
    (hw : SameEnds o w) (hi : w i.castSucc = false ∧ w i.succ = true) (hw' : SameEnds o w')
    (hj : w' j.castSucc = false ∧ w' j.succ = true) :
    gapConst m (L + 1) * (1 / 2 * ((F (flip i w) - F w) * (G (flip j w') - G w'))) ≤
      ∑ s with SameEnds o s, F s * (G s - (strong m *ᵥ G) s) := by
  obtain ⟨u, h1, h2, h3⟩ := hL.inner (hw.symm.trans hw') hi hj
  have hb := below_flip 0 hi.1
  have hF0 : 0 ≤ F (flip i w) - F w :=
    sub_nonneg.2 (hF _ _ hw (hw.trans (sameEnds_flip i w)) hb)
  have hG0 : 0 ≤ G (flip j w') - G w' :=
    sub_nonneg.2 (hG _ _ hw' (hw'.trans (sameEnds_flip j w')) (below_flip 0 hj.1))
  have h4 := rings_iterate_gap u hb (dominated_self hG hw (hw.trans (sameEnds_flip i w)))
  rw [h2, h3] at h4
  have h5 := le_energy hF (increasingOn_rings hG u.length) hw i
  have h6 : 1 / 2 * ((F (flip i w) - F w) * (G (flip j w') - G w')) ≤
      loss o F G (u.length + 1) := by
    have h7 := mul_le_mul_of_nonneg_left h4 hF0
    have h8 : 0 ≤ 2 * m * loss o F G u.length :=
      mul_nonneg (by positivity) (loss_nonneg hF hG _)
    rw [loss_succ]
    linarith
  have h9 : ∀ n : ℕ, 0 ≤ Real.exp (-(2 * m)) * (n.factorial : ℝ)⁻¹ :=
    fun n ↦ mul_nonneg (Real.exp_pos _).le (inv_nonneg.2 (Nat.cast_nonneg _))
  refine le_trans ?_ (le_hasSum (hasSum_loss o F G) (u.length + 1) fun n _ ↦
    mul_nonneg (h9 n) (loss_nonneg hF hG n))
  have h10 : ((L + 1).factorial : ℝ)⁻¹ ≤ ((u.length + 1).factorial : ℝ)⁻¹ :=
    inv_anti₀ (Nat.cast_pos.2 (Nat.factorial_pos _))
      (Nat.cast_le.2 (Nat.factorial_le (Nat.succ_le_succ h1)))
  refine mul_le_mul ?_ h6 (mul_nonneg (by norm_num) (mul_nonneg hF0 hG0)) (h9 _)
  exact mul_le_mul_of_nonneg_left h10 (Real.exp_pos _).le

/-- The mean over a class in terms of the sum. -/
theorem neg_classMean_eq (o : Steps m) (F G : Steps m → ℝ) :
    (-classMean o fun s ↦ F s * ((strong m - 1) *ᵥ G) s) =
      (∑ s with SameEnds o s, F s * (G s - (strong m *ᵥ G) s)) /
        (#{s : Steps m | SameEnds o s} : ℝ) := by
  rw [classMean, ← neg_div, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
  ring

/-- **Lemma 1**, see `Statement.lowerBound`. -/
theorem lowerBound_holds : Statement.lowerBound := by
  intro m
  obtain ⟨L, hL⟩ := exists_wordBound m
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = Fintype.card (Steps m) := ⟨_, rfl⟩
  have hM0 : 0 < M := by
    rw [hM]
    exact Nat.cast_pos.2 Fintype.card_pos
  have hc := gapConst_pos m (L + 1)
  have hL0 : (0 : ℝ) ≤ (L : ℝ) * L := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = (L : ℝ) * L + 1 := ⟨_, rfl⟩
  have hQ0 : 0 < Q := by linarith
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = gapConst m (L + 1) / 2 / Q / M := ⟨_, rfl⟩
  have hc0 : 0 < c := by
    rw [hcdef]
    exact div_pos (div_pos (div_pos hc zero_lt_two) hQ0) hM0
  refine ⟨c, hc0, ?_⟩
  intro o F G hF hG s t s' t' hs ht hs' ht'
  rw [neg_classMean_eq]
  have hcard0 : (0 : ℝ) < (#{s : Steps m | SameEnds o s} : ℝ) :=
    Nat.cast_pos.2 (Finset.card_pos.2 ⟨o, mem_filter.2 ⟨mem_univ o, SameEnds.refl o⟩⟩)
  have hcard : (#{s : Steps m | SameEnds o s} : ℝ) ≤ M := by
    rw [hM]
    exact Nat.cast_le.2 (Finset.card_le_univ _)
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = ∑ s with SameEnds o s, F s * (G s - (strong m *ᵥ G) s) :=
    ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by
    rw [hX]
    exact (hasSum_loss o F G).nonneg fun n ↦
      mul_nonneg (mul_nonneg (Real.exp_pos _).le (inv_nonneg.2 (Nat.cast_nonneg _)))
        (loss_nonneg hF hG n)
  rw [← hX]
  by_cases h1 : F s = F t
  · rw [h1, sub_self, abs_zero, zero_mul, mul_zero]
    exact div_nonneg hX0 hcard0.le
  by_cases h2 : G s' = G t'
  · rw [h2, sub_self, abs_zero, mul_zero, mul_zero]
    exact div_nonneg hX0 hcard0.le
  obtain ⟨w, i, hw, hi, h3⟩ := exists_flip hL hF hs ht h1
  obtain ⟨w', j, hw', hj, h4⟩ := exists_flip hL hG hs' ht' h2
  have h5 := flips_le_loss hL hF hG hw hi hw' hj
  rw [← hX] at h5
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = F (flip i w) - F w := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = G (flip j w') - G w' := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by
    rw [hx]
    exact sub_nonneg.2 (hF _ _ hw (hw.trans (sameEnds_flip i w)) (below_flip 0 hi.1))
  have hy0 : 0 ≤ y := by
    rw [hy]
    exact sub_nonneg.2 (hG _ _ hw' (hw'.trans (sameEnds_flip j w')) (below_flip 0 hj.1))
  rw [← hx] at h3 h5
  rw [← hy] at h4 h5
  have hxy : 0 ≤ x * y := mul_nonneg hx0 hy0
  have h6 : |F s - F t| * |G s' - G t'| ≤ Q * (x * y) := by
    calc |F s - F t| * |G s' - G t'| ≤ (L * x) * (L * y) :=
          mul_le_mul h3 h4 (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hx0)
      _ ≤ Q * (x * y) := by
          rw [hQ]
          linarith
  have h7 : c * (Q * (x * y)) = gapConst m (L + 1) * (1 / 2 * (x * y)) / M := by
    calc c * (Q * (x * y)) = gapConst m (L + 1) * (1 / 2 * (x * y)) / M * (Q * Q⁻¹) := by
          rw [hcdef]
          ring
      _ = gapConst m (L + 1) * (1 / 2 * (x * y)) / M := by
          rw [mul_inv_cancel₀ hQ0.ne', mul_one]
  calc c * (|F s - F t| * |G s' - G t'|) ≤ c * (Q * (x * y)) :=
        mul_le_mul_of_nonneg_left h6 hc0.le
    _ = gapConst m (L + 1) * (1 / 2 * (x * y)) / M := h7
    _ ≤ X / M := div_le_div_of_nonneg_right h5 hM0.le
    _ ≤ X / (#{s : Steps m | SameEnds o s} : ℝ) := div_le_div_of_nonneg_left hX0 hcard0 hcard

/-- The largest difference of a function in a class. -/
theorem exists_osc (o : Steps m) (F : Steps m → ℝ) : ∃ s t : Steps m, SameEnds o s ∧ SameEnds o t ∧
    ∀ s' t', SameEnds o s' → SameEnds o t' → ‖F s' - F t'‖ ≤ |F s - F t| := by
  obtain ⟨⟨s, t⟩, h1, h2⟩ := Finset.exists_max_image
    (univ.filter fun p : Steps m × Steps m ↦ SameEnds o p.1 ∧ SameEnds o p.2)
    (fun p ↦ |F p.1 - F p.2|)
    ⟨(o, o), mem_filter.2 ⟨mem_univ _, SameEnds.refl o, SameEnds.refl o⟩⟩
  exact ⟨s, t, (mem_filter.1 h1).2.1, (mem_filter.1 h1).2.2, fun s' t' hs ht ↦
    h2 (s', t') (mem_filter.2 ⟨mem_univ _, hs, ht⟩)⟩

/-- **(2.1) in one window**, see `Statement.compared`. -/
theorem compared_holds : Statement.compared := by
  intro m V hV
  obtain ⟨c, hc, h1⟩ := lowerBound_holds m
  have hM := mass_nonneg V
  have hC : 0 < (mass V + 1) / c := div_pos (by linarith) hc
  refine ⟨(mass V + 1) / c, hC, ?_⟩
  intro o F G hF hG
  obtain ⟨s, t, hs, ht, h2⟩ := exists_osc o F
  obtain ⟨s', t', hs', ht', h3⟩ := exists_osc o G
  have h4 : |classMean o fun s ↦ F s * (V *ᵥ G) s| ≤ mass V * (|F s - F t| * |G s' - G t'|) :=
    norm_classMean_le (𝕜 := ℝ) (v := fun s t ↦ V s t) hV.sameEnds hV.row_sum hV.col_sum o h2 h3
  have h5 := h1 o F G hF hG s t s' t' hs ht hs' ht'
  have h6 : 0 ≤ |F s - F t| * |G s' - G t'| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have h7 : mass V * (|F s - F t| * |G s' - G t'|) ≤
      (mass V + 1) / c * (c * (|F s - F t| * |G s' - G t'|)) := by
    rw [← mul_assoc ((mass V + 1) / c) c, div_mul_cancel₀ _ hc.ne']
    linarith
  exact h4.trans (h7.trans (mul_le_mul_of_nonneg_left h5 hC.le))

end FiniteRangeExclusion.Growth.Window
