/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Ising.GroupCount
public import ColdIsingBox.Stepped.ThetaLocal
public import ColdIsingBox.Stepped.FarJunction

/-!
# `Θ` of a set before a junction

For a set of at most `N₀` cells well before a junction, `Θ` of the glued field is `Θ` of the field
before the junction.
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose GroupGas Finset
open Contours (Site)
open ColdIsing.Frame (IsAllowed)

variable {s j : ℤ} {σ τ : ℤ → ℤ} {a b : Cell 2 → Col} {r N₀ : ℕ} {R : Finset (Cell 2)}
  {G : Finset (Cell 2 → Col)}

/-- A group whose fat part lies in a small set has its loads there, and they are small. -/
theorem load_of_fat (hG : ∀ c ∈ G, IsConfig 0 c)
    (sub : Groups.fat Groups.plaqs (Groups.root 2) Groups.support G ⊆ R) (card : R.card ≤ N₀)
    (u : Cell 2) (h : Groups.load Groups.plaqs G u ≠ 0) :
    u ∈ R ∧ Groups.load Groups.plaqs G u ≤ N₀ := by
  have mem : u ∈ GroupGas.cells G := (GroupGas.mem_cells hG).2 h
  obtain ⟨c, hc, hu⟩ := mem_biUnion.1 mem
  refine ⟨sub (Groups.subset_fat hc hu), ?_⟩
  obtain ⟨p, hp⟩ : ∃ p, p = ⌊Groups.root 2 (Groups.load Groups.plaqs G u)⌋₊ + 1 := ⟨_, rfl⟩
  have cube : Groups.cube u p ⊆ R := by
    refine subset_trans (fun y hy ↦ ?_) sub
    rw [Groups.mem_cube, hp] at hy
    exact Groups.mem_fat.2 ⟨c, hc, u, hu, hy⟩
  have size := card_le_card cube
  rw [Groups.card_cube] at size
  have lt : Real.sqrt (Groups.load Groups.plaqs G u) < p := by
    rw [hp, root_two]
    exact_mod_cast Nat.lt_floor_add_one _
  have sq : (Groups.load Groups.plaqs G u : ℝ) ≤ (p : ℝ) ^ 2 := by
    have := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (Groups.load Groups.plaqs G u))
    nlinarith [Real.sqrt_nonneg (Groups.load Groups.plaqs G u : ℝ)]
  have sq' : Groups.load Groups.plaqs G u ≤ p ^ 2 := by exact_mod_cast sq
  have : p ^ 2 ≤ (2 * p + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  omega

variable {g g' : Cell 2 → ℤ} {Q : Finset (Site 2)} {H L M Rm : ℕ} {β : ℝ}

/-- **`Θ_R` before a junction.** -/
theorem theta_left (J : Joint r N₀ s j σ τ a b)
    (h : Env g Q H L M Rm (rest (glue s j a b)) (family (glue s j a b)))
    (h' : Env g' Q H L M Rm (rest a) (family a)) (big : 4 * Real.sqrt N₀ + 10 < r)
    (room : 4 ≤ r) (left : ∀ w ∈ R, tm s w < j - r) (card : R.card ≤ N₀) :
    Theta g Q H M β (rest (glue s j a b)) (family (glue s j a b)) R =
      Theta g' Q H M β (rest a) (family a) R := by
  have P : Facts 2 := facts_of_two_le le_rfl
  have whole : compose (rest (glue s j a b)) (family (glue s j a b)) = glue s j a b :=
    compose_family P J.config J.few
  have part : compose (rest a) (family a) = a := compose_family P J.config_left J.few_left
  refine theta_local le_rfl h h' R (fun u hu y hy ↦ ?_) fun G hG fat ↦ ?_
  · rw [whole, part]
    refine J.toJunction.glue_left ?_
    have := left u hu
    have h0 := abs_le.1 (hy 0)
    have h1 := abs_le.1 (hy 1)
    unfold tm at this ⊢
    omega
  · have conf : ∀ c ∈ G, IsConfig 0 c := fun c hc ↦ (hG.separate.1 c hc).config
    have loads := load_of_fat conf fat card
    have load : Groups.load Groups.plaqs (insert (rest (glue s j a b)) (family (glue s j a b))) =
        Groups.plaqs (glue s j a b) := funext fun u ↦ load_config J.config J.few u
    have load' : Groups.load Groups.plaqs (insert (rest a) (family a)) = Groups.plaqs a :=
      funext fun u ↦ load_config J.config_left J.few_left u
    rw [farApart_iff_loads, farApart_iff_loads, load, load']
    exact J.toJunction.farApart_left big room (fun u' n ↦ left u' (loads u' n).1) fun u' ↦ by
      by_cases n : Groups.load Groups.plaqs G u' = 0
      · omega
      · exact (loads u' n).2

/-- **`Θ_R` after a junction.** -/
theorem theta_right (J : Joint r N₀ s j σ τ a b)
    (h : Env g Q H L M Rm (rest (glue s j a b)) (family (glue s j a b)))
    (h' : Env g' Q H L M Rm (rest b) (family b)) (big : 4 * Real.sqrt N₀ + 10 < r)
    (room : 4 ≤ r) (right : ∀ w ∈ R, j + r < tm s w) (card : R.card ≤ N₀) :
    Theta g Q H M β (rest (glue s j a b)) (family (glue s j a b)) R =
      Theta g' Q H M β (rest b) (family b) R := by
  have P : Facts 2 := facts_of_two_le le_rfl
  have whole : compose (rest (glue s j a b)) (family (glue s j a b)) = glue s j a b :=
    compose_family P J.config J.few
  have part : compose (rest b) (family b) = b := compose_family P J.config_right J.few_right
  refine theta_local le_rfl h h' R (fun u hu y hy ↦ ?_) fun G hG fat ↦ ?_
  · rw [whole, part]
    refine J.toJunction.glue_right ?_
    have := right u hu
    have h0 := abs_le.1 (hy 0)
    have h1 := abs_le.1 (hy 1)
    unfold tm at this ⊢
    omega
  · have conf : ∀ c ∈ G, IsConfig 0 c := fun c hc ↦ (hG.separate.1 c hc).config
    have loads := load_of_fat conf fat card
    have load : Groups.load Groups.plaqs (insert (rest (glue s j a b)) (family (glue s j a b))) =
        Groups.plaqs (glue s j a b) := funext fun u ↦ load_config J.config J.few u
    have load' : Groups.load Groups.plaqs (insert (rest b) (family b)) = Groups.plaqs b :=
      funext fun u ↦ load_config J.config_right J.few_right u
    rw [farApart_iff_loads, farApart_iff_loads, load, load']
    exact J.toJunction.farApart_right big room (fun u' n ↦ right u' (loads u' n).1) fun u' ↦ by
      by_cases n : Groups.load Groups.plaqs G u' = 0
      · omega
      · exact (loads u' n).2

end ColdIsing.Stepped
