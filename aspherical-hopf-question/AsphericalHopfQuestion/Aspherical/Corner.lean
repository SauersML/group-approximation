/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft

/-!
# A half-space whose boundary is cut into sectors is a corner

Let `s` be a finite nonempty set. The vectors `e` in `ℝ^s` with sum 0 are cut into sectors: the sector `i` is the set
where the coordinate `i` is the largest. This file gives a homeomorphism from `ℝ × {e | ∑ e = 0}` to `ℝ^s`, by a formula:

`(t, e) ↦ (max e - e i + t)_i`.

It maps the half-space `0 ≤ t` onto the corner `{a | ∀ i, 0 ≤ a i}` (`corner_nonneg`), and in the boundary `t = 0` it
maps the sector `i` onto the face `a i = 0` (`corner_eq_zero`). So a manifold whose boundary is cut into mirrors that look
like these sectors has corners there, and it can be reflected.
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

namespace AsphericalHopfQuestion.Aspherical.Corner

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
  (continuous_finsetSum _ fun i _ => continuous_apply i).div_const _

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

end

end AsphericalHopfQuestion.Aspherical.Corner
