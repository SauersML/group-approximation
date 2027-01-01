/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.Decorated
public import ColdIsingBox.Stepped.Mirror

/-!
# The decorations of a block and their weights

`Θ♭` of a block is made symmetric under the mirror image, and the weight of a decoration
`R` is `exp (Θ♭_R + x_R) - 1` with `x_R = exp (-(c/2) |R|) n_R`.
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose Finset

variable {s : ℤ} {r rm N₀ H L M : ℕ} {β c : ℝ} {Q₀ : Finset (Contours.Site 2)}
  {R : Finset (Cell 2)}

theorem mir_mir (a : Cell 2 → Col) : mir.map (mir.map a) = a := by
  funext x
  rw [mir_apply, mir_apply, mirrorCell_mirrorCell, mirrorCol_mirrorCol]

theorem mirrorSet_mirrorSet (R : Finset (Cell 2)) :
    (R.image mirrorCell).image mirrorCell = R := by
  rw [image_image]
  have e : (mirrorCell : Cell 2 → Cell 2) ∘ mirrorCell = id :=
    funext fun x ↦ mirrorCell_mirrorCell x
  rw [e, image_id]

theorem card_mirrorSet (R : Finset (Cell 2)) : (R.image mirrorCell).card = R.card :=
  card_image_of_injective _ mirrorCell.injective

theorem Block.mirror_mirror (B : Block r N₀ s) : B.mirror.mirror = B := by
  obtain ⟨n, u, v, σ, b, _, _, _, _, _, _⟩ := B
  simp only [Block.mirror, Block.mk.injEq, neg_neg, true_and]
  exact mir_mir b

/-- The relevance weight of a block does not change under the mirror image. -/
theorem nR_mirror (B : Block r N₀ s) (R : Finset (Cell 2)) :
    nR rm N₀ B.mirror.b (R.image mirrorCell) = nR rm N₀ B.b R :=
  nR_map mir rm N₀ B.b R

/-- A path with the ends of the block and tails of slope `e`. -/
def canonPath (u v e : ℤ) (n : ℕ) : ℤ → ℤ := fun t ↦
  if t ≤ 0 then u + e * t else if (n : ℤ) ≤ t then v + e * (t - n) else u + t % 2

/-- The slope of the first step. -/
noncomputable def Block.e (B : Block r N₀ s) : ℤ := if AtTime s B.b 1 (B.u + 1) then 1 else -1

/-- The path used for the environment of a block.  It depends on the field and the ends only. -/
noncomputable def Block.canon (B : Block r N₀ s) : ℤ → ℤ := canonPath B.u B.v B.e B.n

/-- **`Θ♭` of a block.** -/
noncomputable def Block.thFlat (B : Block r N₀ s) (Q₀ : Finset (Contours.Site 2)) (H L M : ℕ)
    (β : ℝ) (R : Finset (Cell 2)) : ℝ :=
  (thRaw Q₀ H L M β s B.canon B.b R +
    thRaw Q₀ H L M β s B.mirror.canon B.mirror.b (R.image mirrorCell)) / 2

theorem Block.thFlat_mirror (B : Block r N₀ s) (R : Finset (Cell 2)) :
    B.mirror.thFlat Q₀ H L M β (R.image mirrorCell) = B.thFlat Q₀ H L M β R := by
  unfold Block.thFlat
  rw [B.mirror_mirror, mirrorSet_mirrorSet, add_comm]

/-- The bound `x_R` on `Θ♭_R`. -/
noncomputable def Block.xR (B : Block r N₀ s) (rm : ℕ) (c : ℝ) (R : Finset (Cell 2)) : ℝ :=
  Real.exp (-(c / 2) * R.card) * nR rm N₀ B.b R

theorem Block.xR_nonneg (B : Block r N₀ s) (R : Finset (Cell 2)) : 0 ≤ B.xR rm c R := by
  unfold Block.xR
  positivity

theorem Block.xR_mirror (B : Block r N₀ s) (R : Finset (Cell 2)) :
    B.mirror.xR rm c (R.image mirrorCell) = B.xR rm c R := by
  unfold Block.xR
  rw [nR_mirror, card_mirrorSet]

/-- **L4** for `Θ♭` of a block. -/
theorem abs_thFlat_le (hc : 24 ≤ c) : ∃ β₀ : ℝ, ∀ β ≥ β₀,
    ∀ (Q₀ : Finset (Contours.Site 2)) (H L M r rm N₀ : ℕ) (s : ℤ) (B : Block r N₀ s),
      Good s B.canon B.b → Good s B.mirror.canon B.mirror.b → Nat.sqrt N₀ + 1 ≤ rm → ∀ R : Finset (Cell 2),
        |B.thFlat Q₀ H L M β R| ≤ B.xR rm c R := by
  obtain ⟨β₀, h⟩ := abs_thRaw_le hc
  refine ⟨β₀, fun β hβ Q₀ H L M r rm N₀ s B g g' hr R ↦ ?_⟩
  have a := h β hβ Q₀ H L M s B.canon B.b g rm N₀ hr R
  have b := h β hβ Q₀ H L M s B.mirror.canon B.mirror.b g' rm N₀ hr (R.image mirrorCell)
  rw [nR_mirror, card_mirrorSet] at b
  unfold Block.thFlat Block.xR
  rw [abs_div, abs_two, div_le_iff₀ two_pos]
  refine (abs_add_le _ _).trans ((add_le_add a b).trans (le_of_eq ?_))
  ring

/-- **The weight of a decoration.** -/
noncomputable def Block.qR (B : Block r N₀ s) (Q₀ : Finset (Contours.Site 2)) (H L M rm : ℕ)
    (β c : ℝ) (R : Finset (Cell 2)) : ℝ :=
  Real.exp (B.thFlat Q₀ H L M β R + B.xR rm c R) - 1

theorem Block.qR_mirror (B : Block r N₀ s) (R : Finset (Cell 2)) :
    B.mirror.qR Q₀ H L M rm β c (R.image mirrorCell) = B.qR Q₀ H L M rm β c R := by
  unfold Block.qR
  rw [B.thFlat_mirror, B.xR_mirror]

theorem Block.qR_nonneg {B : Block r N₀ s} (h : |B.thFlat Q₀ H L M β R| ≤ B.xR rm c R) :
    0 ≤ B.qR Q₀ H L M rm β c R := by
  have := (abs_le.1 h).1
  exact sub_nonneg.2 (Real.one_le_exp (by linarith))

theorem Block.qR_le {B : Block r N₀ s} (h : |B.thFlat Q₀ H L M β R| ≤ B.xR rm c R) :
    B.qR Q₀ H L M rm β c R ≤ 2 * B.xR rm c R * Real.exp (2 * B.xR rm c R) := by
  have x0 := B.xR_nonneg (rm := rm) (c := c) R
  have up := (abs_le.1 h).2
  have key : Real.exp (2 * B.xR rm c R) - 1 ≤
      2 * B.xR rm c R * Real.exp (2 * B.xR rm c R) := by
    have a := Real.add_one_le_exp (-(2 * B.xR rm c R))
    have e : Real.exp (-(2 * B.xR rm c R)) * Real.exp (2 * B.xR rm c R) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have m := mul_le_mul_of_nonneg_right a (Real.exp_pos (2 * B.xR rm c R)).le
    rw [e] at m
    linarith
  refine le_trans ?_ key
  unfold Block.qR
  exact sub_le_sub_right (Real.exp_le_exp.2 (by linarith)) 1

/-- A decoration which a block may carry: a small linked relevant set away from the ends, with
positive weight. -/
structure Block.IsDec (B : Block r N₀ s) (Q₀ : Finset (Contours.Site 2)) (H L M rm ρ₀ : ℕ)
    (β c : ℝ) (R : Finset (Cell 2)) : Prop where
  linked : FootLinked R
  small : R.card ≤ ρ₀
  relevant : 1 ≤ nR rm N₀ B.b R
  inside : ∀ w ∈ R, (r : ℤ) < tm s w ∧ tm s w < B.n - r
  pos : 0 < B.qR Q₀ H L M rm β c R

end ColdIsing.Stepped
