import Mathlib

/-!
# A half-space whose boundary is cut into sectors is a corner

Let `s` be a finite nonempty set. The vectors `e` in `ℝ^s` with sum 0 are cut into sectors: the sector `i` is the set
where the coordinate `i` is the largest. This file gives a homeomorphism from `ℝ × {e | ∑ e = 0}` to `ℝ^s`, by a formula:

`(t, e) ↦ (max e - e i + t)_i`.

It maps the half-space `0 ≤ t` onto the corner `{a | ∀ i, 0 ≤ a i}` (`corner_nonneg`), and in the boundary `t = 0` it
maps the sector `i` onto the face `a i = 0` (`corner_eq_zero`). So a manifold whose boundary is cut into mirrors that look
like these sectors has corners there, and it can be reflected.

Paper version: `incoming/aspherical/F-paper.md`, section 6, (K2).
-/

namespace GroupApproximation.Aspherical.Corner

noncomputable section

variable {s : Type*} [Fintype s] [Nonempty s]

/-- The largest coordinate. -/
def top (e : s → ℝ) : ℝ := (Finset.univ : Finset s).sup' Finset.univ_nonempty fun i => e i

/-- The smallest coordinate. -/
def bot (a : s → ℝ) : ℝ := (Finset.univ : Finset s).inf' Finset.univ_nonempty fun i => a i

/-- The mean of the coordinates. -/
def avg (a : s → ℝ) : ℝ := (∑ i, a i) / Fintype.card s

theorem le_top (e : s → ℝ) (i : s) : e i ≤ top e :=
  Finset.le_sup' (fun i => e i) (Finset.mem_univ i)

theorem bot_le (a : s → ℝ) (i : s) : bot a ≤ a i :=
  Finset.inf'_le (fun i => a i) (Finset.mem_univ i)

theorem exists_top (e : s → ℝ) : ∃ i, top e = e i := by
  obtain ⟨i, _, h⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun i => e i
  exact ⟨i, h⟩

theorem exists_bot (a : s → ℝ) : ∃ i, bot a = a i := by
  obtain ⟨i, _, h⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty fun i => a i
  exact ⟨i, h⟩

theorem continuous_top : Continuous fun e : s → ℝ => top e :=
  Continuous.finset_sup'_apply _ fun i _ => continuous_apply i

theorem continuous_bot : Continuous fun a : s → ℝ => bot a :=
  Continuous.finset_inf'_apply _ fun i _ => continuous_apply i

omit [Nonempty s] in
theorem continuous_avg : Continuous fun a : s → ℝ => avg a :=
  (continuous_finset_sum _ fun i _ => continuous_apply i).div_const _

theorem card_pos : (0 : ℝ) < Fintype.card s := Nat.cast_pos.2 Fintype.card_pos

theorem top_sub (a : s → ℝ) (c : ℝ) : top (fun i => c - a i) = c - bot a := by
  apply le_antisymm
  · exact Finset.sup'_le _ _ fun i _ => sub_le_sub_left (bot_le a i) c
  · obtain ⟨i, h⟩ := exists_bot a
    rw [h]
    exact le_top (fun i => c - a i) i

theorem sum_avg_sub (a : s → ℝ) : ∑ i, (avg a - a i) = 0 := by
  have h : (Fintype.card s : ℝ) * avg a = ∑ i, a i := by
    unfold avg
    exact mul_div_cancel₀ _ (card_pos (s := s)).ne'
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, h, sub_self]

theorem avg_corner {e : s → ℝ} (he : ∑ i, e i = 0) (c t : ℝ) : avg (fun i => c - e i + t) = c + t := by
  unfold avg
  rw [div_eq_iff (card_pos (s := s)).ne', Finset.sum_add_distrib, Finset.sum_sub_distrib, he, Finset.sum_const,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul]
  ring

theorem bot_corner (e : s → ℝ) (t : ℝ) : bot (fun i => top e - e i + t) = t := by
  apply le_antisymm
  · obtain ⟨i, h⟩ := exists_top e
    refine (bot_le (fun i => top e - e i + t) i).trans (le_of_eq ?_)
    simp only [h, sub_self, zero_add]
  · refine Finset.le_inf' _ _ fun i _ => ?_
    have := le_top e i
    linarith

variable (s) in
/-- **The corner.** The homeomorphism `(t, e) ↦ (max e - e i + t)_i`. -/
def corner : ℝ × {e : s → ℝ // ∑ i, e i = 0} ≃ₜ (s → ℝ) where
  toFun p := fun i => top p.2.1 - p.2.1 i + p.1
  invFun a := (bot a, ⟨fun i => avg a - a i, sum_avg_sub a⟩)
  left_inv := by
    rintro ⟨t, e, he⟩
    refine Prod.ext (bot_corner e t) (Subtype.ext (funext fun i => ?_))
    show avg (fun i => top e - e i + t) - (top e - e i + t) = e i
    rw [avg_corner he]
    ring
  right_inv := by
    intro a
    funext i
    show top (fun i => avg a - a i) - (avg a - a i) + bot a = a i
    rw [top_sub]
    ring
  continuous_toFun := by
    have h : Continuous fun p : ℝ × {e : s → ℝ // ∑ i, e i = 0} => p.2.1 :=
      continuous_subtype_val.comp continuous_snd
    exact continuous_pi fun i =>
      ((continuous_top.comp h).sub ((continuous_apply i).comp h)).add continuous_fst
  continuous_invFun :=
    continuous_bot.prodMk ((continuous_pi fun i => continuous_avg.sub (continuous_apply i)).subtype_mk _)

theorem corner_apply (p : ℝ × {e : s → ℝ // ∑ i, e i = 0}) (i : s) :
    corner s p i = top p.2.1 - p.2.1 i + p.1 := rfl

/-- The half-space goes to the corner. -/
theorem corner_nonneg (p : ℝ × {e : s → ℝ // ∑ i, e i = 0}) : (∀ i, 0 ≤ corner s p i) ↔ 0 ≤ p.1 := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := exists_top p.2.1
    have h1 := h i
    rw [corner_apply, hi] at h1
    linarith
  · intro h i
    have h1 := le_top p.2.1 i
    rw [corner_apply]
    linarith

/-- In the boundary the sector where the coordinate `i` is the largest goes to the face `i` of the corner. -/
theorem corner_eq_zero {p : ℝ × {e : s → ℝ // ∑ i, e i = 0}} (h : 0 ≤ p.1) (i : s) :
    corner s p i = 0 ↔ p.1 = 0 ∧ ∀ j, p.2.1 j ≤ p.2.1 i := by
  have h1 := le_top p.2.1 i
  rw [corner_apply]
  constructor
  · intro h2
    refine ⟨by linarith, fun j => ?_⟩
    have h3 := le_top p.2.1 j
    linarith
  · rintro ⟨h2, h3⟩
    obtain ⟨k, hk⟩ := exists_top p.2.1
    have h4 := h3 k
    linarith

end

end GroupApproximation.Aspherical.Corner
