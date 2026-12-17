/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingPlusStart.Ising.GroupsOfWalls
public import ColdIsingPlusStart.Ising.Heights

/-!
# The height of an interface, by groups

Over a cell `u` an interface with flat boundary condition stays within the sum of the excesses of
those walls that change the column over `u`; this is `ColdIsing.Heights.abs_jump_compose_le`.  Each
of these walls belongs to a group around `u`.  So the distance from the level is at most the sum of
the excesses of the groups around `u` (`height_bounds`).
-/

@[expose] public section

set_option autoImplicit false

namespace ColdIsing.Groups

open scoped Classical
open ColdIsing.Walls ColdIsing.Walls.Compose

variable {k : ℕ} {F : Finset (Cell k → Col)}

/-- The walls that change the column over `u` belong to the groups around `u`. -/
theorem sum_walls_le_sum_groups (hF : Separate F) (u : Cell k) :
    ∑ b ∈ F.filter (fun b ↦ b u ≠ flat 0), excess b ≤
      ∑ G ∈ (groupsIn F).filter (fun G ↦ GroupAround G u), ∑ b ∈ G, excess b := by
  rw [Finset.sum_filter, Finset.sum_filter, sum_over_groups (n := plaqs) (r := root k) (B := F)
    (fun b ↦ if b u ≠ flat 0 then excess b else 0) fun G ↦ mem_groupsIn]
  refine Finset.sum_le_sum fun G hG ↦ ?_
  have hGF := (mem_groupsIn.1 hG).subset
  have h₁ : ∀ b ∈ G, 0 ≤ excess b := fun b hb ↦
    Heights.excess_nonneg (hF.1 b (hGF hb)).config
  by_cases hGu : GroupAround G u
  · rw [ite_eq_left hGu]
    refine Finset.sum_le_sum fun b hb ↦ ?_
    by_cases hbu : b u ≠ flat 0
    · exact le_of_eq (ite_eq_left hbu)
    · rw [ite_eq_right hbu]
      exact h₁ b hb
  · rw [ite_eq_right hGu]
    exact le_of_eq (Finset.sum_eq_zero fun b hb ↦
      ite_eq_right fun hbu ↦ hGu ⟨b, hb, Or.inr hbu⟩)

/-- **The height of an interface, by groups.**  If over `u` the interface differs from the ground
state at the height `z`, then `z` lies between `-S` and `S - 1`, where `S` is the sum of the
excesses of the groups around `u`.  So over `u` the interface is at distance at most `S` from its
level. -/
theorem height_bounds (hk : 2 ≤ k) (hF : Separate F) (hi : ∀ b ∈ F, IsInterface b) {u : Cell k}
    {z : ℤ} (hz : conf F u z ≠ flat 0 z) :
    -(∑ G ∈ (groupsIn F).filter (fun G ↦ GroupAround G u), ∑ b ∈ G, excess b) ≤ z ∧
      z + 1 ≤ ∑ G ∈ (groupsIn F).filter (fun G ↦ GroupAround G u), ∑ b ∈ G, excess b := by
  have P : Facts k := facts_of_two_le hk
  have hc : IsColumn (conf F u) := (isConfig_compose P hF.isFamily).column u
  -- where the column changes, it is within the sum
  have h₁ : ∀ w : ℤ, conf F u (w - 1) ≠ conf F u w →
      |w| ≤ ∑ G ∈ (groupsIn F).filter (fun G ↦ GroupAround G u), ∑ b ∈ G, excess b :=
    fun w hw ↦ (Heights.abs_jump_compose_le P (one_le_two.trans hk) hF.isFamily hi hw).trans
      (sum_walls_le_sum_groups hF u)
  rcases lt_or_ge z 0 with h₀ | h₀
  · have h₂ : conf F u z = 0 := (hc.zero_or_one z).resolve_right fun h ↦
      hz (by rw [h, flat_of_lt h₀])
    obtain ⟨w, hw, hj⟩ := Heights.exists_jump_below hc h₂
    have h₃ := h₁ w hj
    have h₄ := neg_le_abs w
    have h₅ := abs_nonneg w
    constructor <;> linarith
  · have h₂ : conf F u z = 1 := (hc.zero_or_one z).resolve_left fun h ↦
      hz (by rw [h, flat_of_le h₀])
    obtain ⟨w, hw, hj⟩ := Heights.exists_jump_above hc h₂
    have h₃ := h₁ w hj
    have h₄ := le_abs_self w
    have h₅ : z + 1 ≤ w := hw
    constructor <;> linarith

end ColdIsing.Groups
