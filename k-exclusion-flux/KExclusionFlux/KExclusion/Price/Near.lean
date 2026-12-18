/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Price.Defs

/-!
# Only the rings near a way matter

A way pays for its steps, so it can't get far from its start for a low price.  Let the price of the
steps from `x` to any place outside the region `A` be at least `l`.  If a price from `x`, listening
only to the clocks in `A`, is less than `l`, then it doesn't change if more clocks are heard
(`price_eq_of_lt`).

In particular this holds for the clocks at the places from `-R` to `R` and every price less than
`min a b * (R - |x|)` (`price_near_eq`).
-/

@[expose] public section

set_option autoImplicit false

open Finset
open scoped ENNReal

namespace KExclusionFlux.KExclusion.Price

open Growth.Line (Reading)

variable {a b l : ℝ} {A B : Set (ℤ × ℕ)} {x : ℤ}

/-! ### A way pays for the steps to each of its places -/

theorem toll_le_sum_at (ha : 0 ≤ a) (hb : 0 ≤ b) (k : ℕ) : ∀ (p : Fin (k + 1) → ℤ)
    (j : Fin (k + 1)),
    toll a b (p 0) (p j) ≤ ∑ i : Fin k, toll a b (p i.castSucc) (p i.succ) := by
  induction k with
  | zero =>
    intro p j
    have h1 : j = Fin.last 0 := Fin.ext (Nat.lt_one_iff.1 j.2)
    rw [h1]
    exact toll_le_sum a b 0 p
  | succ k ih =>
    intro p j
    induction j using Fin.lastCases with
    | last => exact toll_le_sum a b (k + 1) p
    | cast j =>
      rw [Fin.sum_univ_castSucc]
      exact (ih (fun i ↦ p i.castSucc) j).trans (le_add_of_nonneg_right (toll_nonneg ha hb _ _))

/-- A way through one unit of time pays at least for the steps to each of its places. -/
theorem toll_le_wayPrice_at (ha : 0 ≤ a) (hb : 0 ≤ b) (r : ℤ → Reading) (x y : ℤ) (w : Way)
    (j : Fin (w.1 + 1)) : toll a b x (w.2 j) ≤ wayPrice a b r x y w := by
  have h1 := toll_le_sum_at ha hb w.1 w.2 j
  have h2 := toll_triangle a b x (w.2 0) (w.2 j)
  have h3 := toll_nonneg ha hb (w.2 (Fin.last w.1)) y
  have h4 : (0 : ℝ) ≤ ∑ j : Fin (w.1 + 1),
      (rings (r (w.2 j)) (j / (w.1 + 1)) ((j + 1) / (w.1 + 1)) : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  unfold wayPrice
  linarith

/-! ### More clocks don't change a low price -/

/-- A way that hears a clock outside `A` pays at least `l`. -/
theorem min_le_cost (ha : 0 ≤ a) (hb : 0 ≤ b) (hl : ∀ e ∉ A, l ≤ toll a b x e.1) (ω : Blocks)
    (m n : ℕ) : ∀ y, min (cost a b A ω m n x y) (ENNReal.ofReal l) ≤
      cost a b Set.univ ω m n x y := by
  induction n with
  | zero => exact fun y ↦ min_le_left _ _
  | succ n ih =>
    intro y
    rw [cost_succ a b Set.univ]
    refine le_iInf fun z ↦ ?_
    unfold unitCost
    rw [ENNReal.add_iInf]
    refine le_iInf fun w ↦ ?_
    by_cases hw : ∀ j, (w.1.2 j, m + n) ∈ A
    · have h1 : cost a b A ω m (n + 1) x y ≤ cost a b A ω m n x z +
          ENNReal.ofReal (wayPrice a b (fun i ↦ ω (i, m + n)) z y w.1) := by
        rw [cost_succ]
        refine iInf_le_of_le z (add_le_add le_rfl ?_)
        exact iInf_le_of_le (⟨w.1, hw⟩ : {w : Way // ∀ j, w.2 j ∈ {i | (i, m + n) ∈ A}}) le_rfl
      rcases le_total (cost a b A ω m n x z) (ENNReal.ofReal l) with h2 | h2
      · have h3 := ih z
        rw [min_eq_left h2] at h3
        exact (min_le_left _ _).trans (h1.trans (add_le_add h3 le_rfl))
      · have h3 := ih z
        rw [min_eq_right h2] at h3
        exact (min_le_right _ _).trans (h3.trans le_self_add)
    · obtain ⟨j, hj⟩ := not_forall.1 hw
      refine (min_le_right _ _).trans ?_
      have h1 : l ≤ toll a b x (w.1.2 j) := hl _ hj
      have h2 := h1.trans (toll_triangle a b x z (w.1.2 j))
      refine (ENNReal.ofReal_le_ofReal h2).trans ?_
      rw [ENNReal.ofReal_add (toll_nonneg ha hb x z) (toll_nonneg ha hb z _)]
      exact add_le_add (toll_le_cost ha hb Set.univ ω m n x z)
        (ENNReal.ofReal_le_ofReal (toll_le_wayPrice_at ha hb _ z y w.1 j))

/-- **More clocks don't change a price that is too low for a way out of the region.** -/
theorem price_eq_of_lt (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : ∀ k, ∃ i, (i, k) ∈ A) (hAB : A ⊆ B)
    (hl : ∀ e ∉ A, l ≤ toll a b x e.1) {ω : Blocks} {m n : ℕ} {y : ℤ}
    (h : price a b A ω m n x y < l) : price a b B ω m n x y = price a b A ω m n x y := by
  have h1 : cost a b A ω m n x y < ENNReal.ofReal l :=
    (ENNReal.lt_ofReal_iff_toReal_lt (cost_ne_top hA ω m n x y)).2 h
  have h2 := min_le_cost ha hb hl ω m n y
  rw [min_eq_left h1.le] at h2
  exact congrArg ENNReal.toReal (le_antisymm (cost_le_cost hAB ω m n x y)
    (h2.trans (cost_le_cost (Set.subset_univ B) ω m n x y)))

/-! ### Clocks near zero -/

/-- The clocks at the places from `-R` to `R`. -/
def near (R : ℕ) : Set (ℤ × ℕ) :=
  {e | |e.1| ≤ (R : ℤ)}

theorem exists_mem_near (R k : ℕ) : ∃ i, (i, k) ∈ near R := by
  refine ⟨0, ?_⟩
  change |(0 : ℤ)| ≤ (R : ℤ)
  rw [abs_zero]
  exact Int.natCast_nonneg R

theorem min_mul_le_toll (a b : ℝ) (x y : ℤ) : min a b * |(y : ℝ) - x| ≤ toll a b x y := by
  rcases le_total (x : ℝ) y with h | h
  · rw [abs_of_nonneg (sub_nonneg.2 h)]
    exact (mul_le_mul_of_nonneg_right (min_le_left a b) (sub_nonneg.2 h)).trans (le_max_left _ _)
  · rw [abs_of_nonpos (sub_nonpos.2 h), neg_sub]
    exact (mul_le_mul_of_nonneg_right (min_le_right a b) (sub_nonneg.2 h)).trans (le_max_right _ _)

theorem le_toll_of_notMem_near (ha : 0 ≤ a) (hb : 0 ≤ b) (R : ℕ) (x : ℤ) :
    ∀ e ∉ near R, min a b * ((R : ℝ) - |(x : ℝ)|) ≤ toll a b x e.1 := by
  intro e he
  refine (mul_le_mul_of_nonneg_left ?_ (le_min ha hb)).trans (min_mul_le_toll a b x e.1)
  have h0 : ¬ |e.1| ≤ (R : ℤ) := he
  have h1 : (R : ℤ) < |e.1| := not_le.1 h0
  have h2 : (R : ℝ) < |(e.1 : ℝ)| := by exact_mod_cast h1
  have h3 := abs_sub_abs_le_abs_sub (e.1 : ℝ) x
  linarith

/-- **Only near rings matter:** if the price with the clocks from `-R` to `R` is less than
`min a b * (R - |x|)`, then it is the price with all clocks. -/
theorem price_near_eq (ha : 0 ≤ a) (hb : 0 ≤ b) {R : ℕ} (hB : near R ⊆ B) {ω : Blocks} {m n : ℕ}
    {y : ℤ} (h : price a b (near R) ω m n x y < min a b * ((R : ℝ) - |(x : ℝ)|)) :
    price a b B ω m n x y = price a b (near R) ω m n x y :=
  price_eq_of_lt ha hb (exists_mem_near R) hB (le_toll_of_notMem_near ha hb R x) h

end KExclusionFlux.KExclusion.Price
