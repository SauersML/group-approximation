/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.ThetaSum
public import ColdIsingBox.Stepped.SymEnv

/-!
# `Θ` is local

The interaction with a foot `F` only sees the field next to `F`.  So two classes whose fields
agree next to `R`, and which permit the same groups in `R`, have the same `Θ_R`.
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose GroupGas Finset
open ColdIsing.Compare (Shifted)
open Contours (Site Bond bd spins cost contours)
open ColdIsing.Columns (ground spinsOf)
open ColdIsing.Frame (cylinder InSlab Sizes IsAllowed groupExcess)

variable {k : ℕ} {g g' : Cell k → ℤ} {b₀ b₀' : Cell k → Col} {S S' U : Finset (Cell k → Col)}
  {x : Cell k}

/-- The column of a family with more walls is a function of the column without them. -/
theorem compose_union_congr (P : Facts k) (h : IsFamily g b₀ (S ∪ U))
    (h' : IsFamily g' b₀' (S' ∪ U)) (d : Disjoint (insert b₀ S) U) (d' : Disjoint (insert b₀' S') U)
    (e : compose b₀ S x = compose b₀' S' x) :
    compose b₀ (S ∪ U) x = compose b₀' (S' ∪ U) x := by
  have f := isFamily_subset h (F' := S) subset_union_left
  have f' := isFamily_subset h' (F' := S') subset_union_left
  -- at most one member of a family is not regular
  have one : ∀ (g₁ : Cell k → ℤ) (c₀ : Cell k → Col) (W : Finset (Cell k → Col)),
      IsFamily g₁ c₀ W → ∀ c ∈ insert c₀ W, ¬ Regular (c x) →
        ∀ c' ∈ insert c₀ W, c' ≠ c → Regular (c' x) := by
    intro g₁ c₀ W fam c hc irr c' hc' ne
    exact not_not.1 (notMem_bad_other P fam hc hc' ne (p := .cell x) irr)
  have main : ∀ (g₁ : Cell k → ℤ) (c₀ : Cell k → Col) (W : Finset (Cell k → Col)),
      IsFamily g₁ c₀ (W ∪ U) → IsFamily g₁ c₀ W → Disjoint (insert c₀ W) U →
      compose c₀ (W ∪ U) x =
        if h : ∃ c ∈ U, ¬ Regular (c x) then
          shift (height (compose c₀ W x) + ∑ c' ∈ U.erase h.choose, height (c' x)) (h.choose x)
        else shift (∑ c' ∈ U, height (c' x)) (compose c₀ W x) := by
    intro g₁ c₀ W fu fw dis
    have un : insert c₀ (W ∪ U) = insert c₀ W ∪ U := (insert_union _ _ _).symm
    split_ifs with irr
    · obtain ⟨hc, hir⟩ := irr.choose_spec
      have hc' : irr.choose ∈ insert c₀ (W ∪ U) := by
        rw [un]
        exact mem_union_right _ hc
      have others := one g₁ c₀ _ fu _ hc' hir
      have reg : ∀ c ∈ insert c₀ W, Regular (c x) := by
        intro c m
        refine others c (un ▸ mem_union_left _ m) fun e' ↦ ?_
        exact disjoint_left.1 dis m (e' ▸ hc)
      rw [compose_of_mem P hc' others, compose_of_regular reg, height_flat]
      congr 1
      have er : (insert c₀ (W ∪ U)).erase irr.choose = insert c₀ W ∪ U.erase irr.choose := by
        rw [un, erase_union_distrib,
          erase_eq_of_notMem (fun m ↦ disjoint_left.1 dis m hc)]
      rw [er, sum_union (dis.mono_right (erase_subset _ _))]
    · push Not at irr
      obtain ⟨c, hc, reg⟩ : ∃ c ∈ insert c₀ W, ∀ c' ∈ insert c₀ W, c' ≠ c → Regular (c' x) := by
        by_cases ex : ∃ c ∈ insert c₀ W, ¬ Regular (c x)
        · obtain ⟨c, hc, ir⟩ := ex
          exact ⟨c, hc, one g₁ c₀ W fw c hc ir⟩
        · push Not at ex
          exact ⟨c₀, mem_insert_self _ _, fun c' m _ ↦ ex c' m⟩
      have hc' : c ∈ insert c₀ (W ∪ U) := un ▸ mem_union_left _ hc
      have reg' : ∀ c' ∈ insert c₀ (W ∪ U), c' ≠ c → Regular (c' x) := by
        intro c' m ne
        rw [un, mem_union] at m
        rcases m with m | m
        exacts [reg c' m ne, irr c' m]
      rw [compose_of_mem P hc' reg', compose_of_mem P hc reg, BaseSym.shift_shift]
      congr 1
      have er : (insert c₀ (W ∪ U)).erase c = (insert c₀ W).erase c ∪ U := by
        rw [un, erase_union_distrib, erase_eq_of_notMem (disjoint_left.1 dis hc)]
      rw [er, sum_union (dis.mono_left (erase_subset _ _))]
  rw [main g b₀ S h f d, main g' b₀' S' h' f' d', e]

variable {H L M Rm Rm' : ℕ} {Q : Finset (Site k)} {T : Finset (Finset (Cell k → Col))} {β : ℝ}

/-- **The interaction with a foot only sees the field next to the foot.** -/
theorem fC_congr (hk : 2 ≤ k) (h : Env g Q H L M Rm b₀ S) (h' : Env g' Q H L M Rm' b₀' S')
    (hT : Admissible Q M b₀ S T) (hT' : Admissible Q M b₀' S' T) (F : Finset (Site k))
    (agree : ∀ u ∈ F, ∀ y : Cell k, (∀ j, |y j - u j| ≤ 1) →
      compose b₀ S y = compose b₀' S' y) :
    fC H Q β b₀ S F T = fC H Q β b₀' S' F T := by
  have P := facts_of_two_le hk
  obtain ⟨-, -, -, -, -, -, fam, -⟩ := exists_interface hk h hT
  obtain ⟨-, -, -, -, -, -, fam', -⟩ := exists_interface hk h' hT'
  have hs : Shifted {u | u ∉ F} (fun _ ↦ 0) (spinC b₀ S T) (spinC b₀' S' T) := by
    refine ⟨fun _ _ _ _ ↦ rfl, fun u hu y hy ↦ ?_⟩
    have hu' : u ∈ F := not_not.1 hu
    change spinC b₀' S' T (y + Pi.single 0 0) = spinC b₀ S T y
    rw [Pi.single_zero, add_zero]
    have e := compose_union_congr P fam fam' (separate_union hk h hT).2
      (separate_union hk h' hT').2 (agree u hu' (Fin.tail y) fun j ↦ hy j)
    unfold spinC spinsOf
    rw [e]
  have h8 := h.data.high
  exact fval_shift (by omega) hs (spinC_low hk h hT) (spinC_low hk h' hT') (room_cut h8)
    fun u hu c ↦ c hu

/-- **`Θ_R` only sees the field next to `R` and the groups permitted in `R`.** -/
theorem theta_local (hk : 2 ≤ k) (h : Env g Q H L M Rm b₀ S) (h' : Env g' Q H L M Rm b₀' S')
    (R : Finset (Site k))
    (agree : ∀ u ∈ R, ∀ y : Cell k, (∀ j, |y j - u j| ≤ 1) →
      compose b₀ S y = compose b₀' S' y)
    (far : ∀ G, IsAllowed Q M G →
      Groups.fat Groups.plaqs (Groups.root k) Groups.support G ⊆ R →
      (Groups.FarApart Groups.plaqs (Groups.root k) (insert b₀ S) G ↔
        Groups.FarApart Groups.plaqs (Groups.root k) (insert b₀' S') G)) :
    Theta g Q H M β b₀ S R = Theta g' Q H M β b₀' S' R := by
  refine theta_congr hk h h' β R (fun _ ↦ ?_) far fun F _ hFR T hT hT' _ ↦ ?_
  · exact fC_congr hk h h' (admissible_empty _ _) (admissible_empty _ _) R agree
  · have ag := fun u (hu : u ∈ F) ↦ agree u (hFR hu)
    rw [fC_congr hk h h' hT hT' F ag,
      fC_congr hk h h' (admissible_empty _ _) (admissible_empty _ _) F ag]

end ColdIsing.Stepped
