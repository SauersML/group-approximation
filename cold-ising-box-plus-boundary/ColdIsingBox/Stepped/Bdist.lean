/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.ThetaBounds
public import ColdIsingBox.Stepped.Relevance

/-!
# Distances to the complement of the box (P7 L10, the choices of `D`, `dP`, `dU`)
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose Finset

/-- The distance of the cell `y` from the complement of `Q`. -/
noncomputable def bdist (Q : Finset (Cell 2)) (y : Cell 2) : ℕ :=
  sInf ((fun z ↦ Groups.gap y z) '' {z | z ∉ Q})

variable {Q R : Finset (Cell 2)} {x y z : Cell 2} {r N₀ : ℕ} {a : Cell 2 → Col}

theorem bdist_le (h : z ∉ Q) : bdist Q y ≤ Groups.gap y z :=
  Nat.sInf_le ⟨z, h, rfl⟩

/-- The distance is attained. -/
theorem exists_bdist (Q : Finset (Cell 2)) (y : Cell 2) :
    ∃ z ∉ Q, Groups.gap y z = bdist Q y := by
  have ne : ((fun z ↦ Groups.gap y z) '' {z | z ∉ Q}).Nonempty := by
    obtain ⟨z, hz⟩ := Q.finite_toSet.infinite_compl.nonempty
    exact ⟨_, z, hz, rfl⟩
  obtain ⟨z, hz, e⟩ := Nat.sInf_mem ne
  exact ⟨z, hz, e⟩

theorem bdist_le_add {n : ℕ} (h : Groups.gap x y ≤ n) : bdist Q x ≤ n + bdist Q y := by
  obtain ⟨z, hz, e⟩ := exists_bdist Q y
  refine (bdist_le (y := x) hz).trans (Groups.gap_le_iff.2 fun i ↦ ?_)
  have one := Groups.gap_le_iff.1 h i
  have two := Groups.gap_le_iff.1 e.le i
  push_cast
  omega

/-- A connected set of cells is not wider than its number of cells. -/
theorem gap_le_card (h : FootLinked R) (hx : x ∈ R) (hy : y ∈ R) : Groups.gap x y ≤ R.card := by
  refine Groups.gap_le_iff.2 fun j ↦ ?_
  have key : ∀ u ∈ R, ∀ v ∈ R, v j - u j ≤ R.card := by
    intro u hu v hv
    rcases le_total (u j) (v j) with le | le
    swap
    · have := Nat.cast_nonneg (α := ℤ) R.card
      omega
    have sub : Finset.Icc (u j) (v j) ⊆ R.image fun w ↦ w j := by
      intro c hc
      obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.1 hc
      obtain ⟨w, hw, e⟩ := exists_coord_eq h hu hv j h₁ h₂
      exact mem_image.2 ⟨w, hw, e⟩
    have card := (card_le_card sub).trans card_image_le
    rw [Int.card_Icc] at card
    omega
  have one := key x hx y hy
  have two := key y hy x hx
  omega

/-- The distance of the set `R` from the complement of `Q`. -/
noncomputable def sdist (Q R : Finset (Cell 2)) : ℕ := sInf ((fun y ↦ bdist Q y) '' ↑R)

theorem sdist_le (h : y ∈ R) : sdist Q R ≤ bdist Q y :=
  Nat.sInf_le ⟨y, h, rfl⟩

/-- `D R := sdist Q R` is an admissible choice. -/
theorem sdist_far (hy : y ∈ R) (hz : z ∉ Q) : sdist Q R ≤ Groups.gap y z :=
  (sdist_le hy).trans (bdist_le hz)

/-- A cell near a connected set is not much farther from the boundary than the set. -/
theorem bdist_near (h : FootLinked R) (ne : R.Nonempty) {w : Cell 2} (hw : w ∈ R) {n : ℕ}
    (near : Groups.gap x w ≤ n) : bdist Q x ≤ R.card + n + sdist Q R := by
  have img : ((fun y ↦ bdist Q y) '' (↑R : Set (Cell 2))).Nonempty := by
    obtain ⟨y, hy⟩ := ne
    exact ⟨_, y, hy, rfl⟩
  obtain ⟨y, hy, e⟩ := Nat.sInf_mem img
  have wy : Groups.gap w y ≤ R.card := gap_le_card h hw hy
  have one := bdist_le_add (Q := Q) near
  have two := bdist_le_add (Q := Q) wy
  change bdist Q y = sdist Q R at e
  omega

/-- The distance of a plaquette: that of the nearest cell it stands on. -/
noncomputable def pdist (Q : Finset (Cell 2)) (q : Plaq 2) : ℕ :=
  sInf ((fun u ↦ bdist Q u) '' near {q.under})

/-- `dP := pdist Q` is an admissible choice. -/
theorem pdist_le (h : FootLinked R) {q : Plaq 2} (hq : q ∈ relPlaq r R a) :
    pdist Q q ≤ R.card + (r + 1) + sdist Q R := by
  obtain ⟨-, -, u, hu, w, hw, g⟩ := hq
  have one : pdist Q q ≤ bdist Q u := Nat.sInf_le ⟨u, hu, rfl⟩
  have two := bdist_near (Q := Q) h ⟨w, hw⟩ hw g
  omega

/-- `dU := bdist Q` is an admissible choice. -/
theorem bdist_big (h : FootLinked R) {p : Cell 2 × Cell 2}
    (hp : p ∈ relBig N₀ R (Groups.plaqs a)) :
    bdist Q p.1 ≤ R.card + (2 * Nat.sqrt (Groups.plaqs a p.1) + 2) + sdist Q R := by
  obtain ⟨hw, -, g⟩ := hp
  refine bdist_near h ⟨_, hw⟩ hw ?_
  obtain ⟨N, hN⟩ : ∃ N, N = Groups.plaqs a p.1 := ⟨_, rfl⟩
  rw [← hN] at g ⊢
  have root : Real.sqrt N ≤ (Nat.sqrt N : ℝ) + 1 := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have := Nat.lt_succ_sqrt' N
    exact_mod_cast this.le
  have : (Groups.gap p.1 p.2 : ℝ) ≤ ((2 * Nat.sqrt N + 2 : ℕ) : ℝ) := by
    push_cast
    linarith
  exact_mod_cast this

end ColdIsing.Stepped
