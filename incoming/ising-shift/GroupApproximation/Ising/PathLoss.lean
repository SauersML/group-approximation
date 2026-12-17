import Mathlib
import GroupApproximation.Ising.GroupCount
import GroupApproximation.Ising.PathMass
import GroupApproximation.Ising.TypicalInterfaces

/-!
# The loss for a typical interface

In `Ising/PathMass` the loss of probability on the way is bounded with `loss`, a sum over the
plaquettes of the interface `U` in which those far from a set `Q` of cells count little.  Here this
sum is bounded for a typical interface.

* `card_visible_le_card`: a crude bound for the number of all plaquettes that count.
* `loss_le_seen`: the loss is at most what is seen of `U` from `Q`, up to a small term.  Over each
  cell there is one plaquette, and those of the walls.
* `seen_le_of_near`: a set of cells sees at most a constant times what its neighbours see.
* `loss_le_of_isTypical`: if each cell of `Q` is equal or next to a cell near a group of `U` or to a
  cell of a set of `𝒥`, and `U` is typical, then the loss is at most a constant times the number of
  the latter cells and `s`.
-/

set_option autoImplicit false

namespace ColdIsing.PathLoss

open Frame TypicalInterfaces
open Compare (loss visible)
open Contours (Site Bond spins touching near)

/-- The number of the plaquettes that count is at most a constant times the number of the sites. -/
theorem card_visible_le_card {d : ℕ} (Λ : Finset (Site d)) (τ : Site d → ZMod 2) :
    (visible Λ τ).card ≤ 2 * d * Λ.card * (8 * d) :=
  (Finset.card_le_card (Finset.filter_subset _ _)).trans
    ((Finset.card_biUnion_le_card_mul _ _ (8 * d) fun b _ ↦ Contours.card_near_le b).trans
      (Nat.mul_le_mul_right _ (Bubbles.card_touching_le Λ)))

variable {k : ℕ} {Λ U : Finset (Site (k + 1))} {β : ℝ}

/-- The spins of an interface, from its walls. -/
theorem spins_eq_walls (hk : 2 ≤ k) (hU : U ∈ flatInterfaces Λ) :
    spins (ground k) U = Columns.spinsOf (Groups.conf (wallsOf U)) := by
  rw [(walls_of_interface hk hU).2.1]
  exact (Columns.spinsOf_columns (spins (ground k) U)).symm

/-- **The loss is at most what is seen of the interface from `Q`**, up to a small term. -/
theorem loss_le_seen (hk : 2 ≤ k) (hβ : 4 ≤ β) (hU : U ∈ flatInterfaces Λ)
    (D : Finset (Site (k + 1))) (Q : Finset (Site k)) (n : ℕ) : ∃ W : Finset (Site k),
      loss β Q n (visible D (spins (ground k) U)) ≤ seen U Q W +
        (visible D (spins (ground k) U)).card * Real.exp (-β / 4 * n) := by
  obtain ⟨P, hP⟩ : ∃ P, P = visible D (spins (ground k) U) := ⟨_, rfl⟩
  have hN : ∀ v ∈ P.image (fun p ↦ (Fin.tail p.1 : Site k)),
      ((P.filter fun p ↦ Fin.tail p.1 = v).card : ℝ) ≤
        1 + (Groups.load Groups.plaqs (wallsOf U) v : ℝ) := by
    intro v _
    have h := GroupGas.card_visible_le (Λ := D) hk (walls_of_interface hk hU).1 v
    rw [← spins_eq_walls hk hU, ← hP] at h
    exact_mod_cast h
  rw [← hP]
  exact ⟨_, PathMass.loss_le_sum hβ n
    (fun p hp ↦ Finset.mem_image_of_mem (fun p : Bond (k + 1) ↦ (Fin.tail p.1 : Site k)) hp) hN⟩

/-- What is seen from two sets of cells together. -/
theorem seen_le_add {Q J J' : Finset (Site k)} (hQ : Q ⊆ J ∪ J') (W : Finset (Site k)) :
    seen U Q W ≤ seen U J W + seen U J' W := by
  obtain ⟨f, hf⟩ : ∃ f : Site k → ℝ, ∀ u, f u =
      ∑ v ∈ W, (1 + (Groups.load Groups.plaqs (wallsOf U) v : ℝ)) * Real.exp (-dist u v) :=
    ⟨_, fun _ ↦ rfl⟩
  have hf₀ : ∀ u, 0 ≤ f u := fun u ↦ by
    rw [hf]
    exact Finset.sum_nonneg fun v _ ↦
      mul_nonneg (add_nonneg zero_le_one (Nat.cast_nonneg _)) (Real.exp_pos _).le
  have hseen : ∀ S : Finset (Site k), seen U S W = ∑ u ∈ S, f u := fun S ↦
    Finset.sum_congr rfl fun u _ ↦ (hf u).symm
  have h₁ : ∑ u ∈ Q, f u ≤ ∑ u ∈ J ∪ J', f u :=
    Finset.sum_le_sum_of_subset_of_nonneg hQ fun u _ _ ↦ hf₀ u
  have h₂ : ∑ u ∈ J ∪ J', f u + ∑ u ∈ J ∩ J', f u = ∑ u ∈ J, f u + ∑ u ∈ J', f u :=
    Finset.sum_union_inter
  have h₃ : 0 ≤ ∑ u ∈ J ∩ J', f u := Finset.sum_nonneg fun u _ ↦ hf₀ u
  rw [hseen, hseen, hseen]
  linarith

/-- At most `3 ^ k` cells are at distance at most one from a given cell. -/
theorem card_close_le (Q : Finset (Site k)) (w : Site k) :
    (Q.filter fun u ↦ dist u w ≤ 1).card ≤ 3 ^ k := by
  have h : (Q.filter fun u ↦ dist u w ≤ 1) ⊆
      Fintype.piFinset fun j ↦ Finset.Icc (w j - 1) (w j + 1) := by
    intro u hu
    refine Fintype.mem_piFinset.2 fun j ↦ Finset.mem_Icc.2 ?_
    have h₁ := (dist_le_pi_dist u w j).trans (Finset.mem_filter.1 hu).2
    rw [Int.dist_eq] at h₁
    have h₂ : |u j - w j| ≤ 1 := by exact_mod_cast h₁
    have h₃ := abs_le.1 h₂
    constructor <;> omega
  refine (Finset.card_le_card h).trans ?_
  have h₄ : ∀ j : Fin k, (Finset.Icc (w j - 1) (w j + 1)).card = 3 := fun j ↦ by
    rw [Int.card_Icc]
    omega
  rw [Fintype.card_piFinset, Finset.prod_congr rfl fun j _ ↦ h₄ j, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

/-- If each cell of `Q` is at distance at most one from a cell of `J`, then from `Q` one sees at
most a constant times what one sees from `J`. -/
theorem seen_le_of_near {Q J : Finset (Site k)} (h : ∀ u ∈ Q, ∃ w ∈ J, dist u w ≤ 1)
    (W : Finset (Site k)) : seen U Q W ≤ 3 ^ k * Real.exp 1 * seen U J W := by
  obtain ⟨f, hf⟩ : ∃ f : Site k → ℝ, ∀ u, f u =
      ∑ v ∈ W, (1 + (Groups.load Groups.plaqs (wallsOf U) v : ℝ)) * Real.exp (-dist u v) :=
    ⟨_, fun _ ↦ rfl⟩
  have hf₀ : ∀ u, 0 ≤ f u := fun u ↦ by
    rw [hf]
    exact Finset.sum_nonneg fun v _ ↦
      mul_nonneg (add_nonneg zero_le_one (Nat.cast_nonneg _)) (Real.exp_pos _).le
  have hseen : ∀ S : Finset (Site k), seen U S W = ∑ u ∈ S, f u := fun S ↦
    Finset.sum_congr rfl fun u _ ↦ (hf u).symm
  -- one step changes each weight by a factor of at most `e`
  have hstep : ∀ u w, dist u w ≤ 1 → f u ≤ Real.exp 1 * f w := by
    intro u w huw
    rw [hf, hf, Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    have h₁ : Real.exp (-dist u v) ≤ Real.exp 1 * Real.exp (-dist w v) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h₂ := dist_triangle w u v
      rw [dist_comm w u] at h₂
      linarith
    have h₃ : (0 : ℝ) ≤ 1 + (Groups.load Groups.plaqs (wallsOf U) v : ℝ) :=
      add_nonneg zero_le_one (Nat.cast_nonneg _)
    exact (mul_le_mul_of_nonneg_left h₁ h₃).trans_eq (mul_left_comm _ _ _)
  have he : ∀ w, 0 ≤ Real.exp 1 * f w := fun w ↦ mul_nonneg (Real.exp_pos 1).le (hf₀ w)
  rw [hseen, hseen]
  calc ∑ u ∈ Q, f u
      ≤ ∑ u ∈ Q, ∑ w ∈ J.filter (fun w ↦ dist u w ≤ 1), Real.exp 1 * f w := by
        refine Finset.sum_le_sum fun u hu ↦ ?_
        obtain ⟨w, hw, huw⟩ := h u hu
        exact (hstep u w huw).trans (Finset.single_le_sum (f := fun w ↦ Real.exp 1 * f w)
          (fun w _ ↦ he w) (Finset.mem_filter.2 ⟨hw, huw⟩))
    _ = ∑ w ∈ J, ∑ u ∈ Q.filter (fun u ↦ dist u w ≤ 1), Real.exp 1 * f w := by
        refine Finset.sum_comm' fun u w ↦ ?_
        rw [Finset.mem_filter, Finset.mem_filter]
        exact ⟨fun h ↦ ⟨⟨h.1, h.2.2⟩, h.2.1⟩, fun h ↦ ⟨h.1.1, h.2, h.1.2⟩⟩
    _ ≤ ∑ w ∈ J, 3 ^ k * Real.exp 1 * f w := by
        refine Finset.sum_le_sum fun w _ ↦ ?_
        rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (he w)
        exact_mod_cast card_close_le Q w
    _ = 3 ^ k * Real.exp 1 * ∑ w ∈ J, f w := (Finset.mul_sum _ _ _).symm

/-- **The loss for a typical interface.**  Each cell of `Q` is at distance at most one from a cell
near the group `G` or from a cell of the set `J`, which belongs to the family `𝒥`. -/
theorem loss_le_of_isTypical (hk : 2 ≤ k) (hβ : 4 ≤ β) (hU : U ∈ flatInterfaces Λ) {m r s : ℝ}
    {𝒥 : Finset (Finset (Site k))} (hT : IsTypical m r s 𝒥 U)
    {G : Finset (Walls.Cell k → Walls.Col)} (hG : G ∈ groupsOf U) {J Q : Finset (Site k)}
    (hJ : J ∈ 𝒥) (hQ : ∀ u ∈ Q, ∃ w ∈ cellsNear G ∪ J, dist u w ≤ 1)
    (D : Finset (Site (k + 1))) (n : ℕ) :
    loss β Q n (visible D (spins (ground k) U)) ≤
      3 ^ k * Real.exp 1 * (seenBound k * ((cellsNear G).card + J.card + 2 * s)) +
        (visible D (spins (ground k) U)).card * Real.exp (-β / 4 * n) := by
  obtain ⟨W, hW⟩ := loss_le_seen hk hβ hU D Q n
  have h₁ := seen_le_add (U := U) (Finset.Subset.refl (cellsNear G ∪ J)) W
  have h₂ := hT.seen_near_le G hG W
  have h₃ := hT.seen_le J hJ W
  have h₄ : seen U (cellsNear G ∪ J) W ≤
      seenBound k * ((cellsNear G).card + J.card + 2 * s) := by linarith
  have h₅ : (0 : ℝ) ≤ 3 ^ k * Real.exp 1 := by positivity
  have h₆ := (seen_le_of_near (U := U) hQ W).trans (mul_le_mul_of_nonneg_left h₄ h₅)
  linarith

end ColdIsing.PathLoss
