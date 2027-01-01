/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.DecoLocal
public import ColdIsingBox.Stepped.NearWeight
public import ColdIsingBox.Stepped.BlockDeco
public import ColdIsingBox.Stepped.Mirror

/-!
# The weight `q_R` of a field, and that it only sees the block of `R` (P7 L12)
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose Finset
open Contours (Site)

variable {s j : ℤ} {σ τ : ℤ → ℤ} {a b : Cell 2 → Col} {r N₀ rm : ℕ} {R : Finset (Cell 2)}
  {Q₀ : Finset (Site 2)} {H L M : ℕ} {β c : ℝ}

theorem glue_mir : glue s j (mir.map a) (mir.map b) = mir.map (glue s j a b) := by
  funext x
  rw [mir_apply]
  unfold glue
  rw [mir_apply, mir_apply, tm_mirrorCell]
  split_ifs <;> rfl

theorem Junction.mirror (J : Junction r N₀ s j σ τ a b) (ga : Good s σ a) (gb : Good s τ b) :
    Junction r N₀ s j (fun t ↦ -σ t) (fun t ↦ -τ t) (mir.map a) (mir.map b) := by
  refine ⟨J.room, J.load, (good_mir ga).near, (good_mir gb).near, fun x hx ↦ ?_,
    clear_mir J.clear_left, clear_mir J.clear_right⟩
  rw [mir_apply, mir_apply, J.agree _ (by rw [tm_mirrorCell]; exact hx)]

/-- The field and its mirror image have environments in the box `Q₀`, moved to `w`. -/
def Envs (Q₀ : Finset (Site 2)) (H L M : ℕ) (a : Cell 2 → Col) (R : Finset (Cell 2)) : Prop :=
  HasEnv Q₀ H L M (fun x ↦ a (x + corner R)) ∧
    HasEnv Q₀ H L M fun x ↦ mir.map a (x + corner (R.image mirrorCell))

/-- The symmetric `Θ♭` of a field. -/
noncomputable def thMean (Q₀ : Finset (Site 2)) (H L M : ℕ) (β : ℝ) (a : Cell 2 → Col)
    (R : Finset (Cell 2)) : ℝ :=
  (thRaw Q₀ H L M β a R + thRaw Q₀ H L M β (mir.map a) (R.image mirrorCell)) / 2

/-- The weight `q_R` of a field. -/
noncomputable def qF (Q₀ : Finset (Site 2)) (H L M rm N₀ : ℕ) (β c : ℝ) (a : Cell 2 → Col)
    (R : Finset (Cell 2)) : ℝ :=
  Real.exp (thMean Q₀ H L M β a R +
    Real.exp (-(c / 2) * R.card) * nR rm N₀ a R) - 1

theorem Block.qR_eq_qF (B : Block r N₀ s) (R : Finset (Cell 2)) :
    B.qR Q₀ H L M rm β c R = qF Q₀ H L M rm N₀ β c B.b R := rfl

/-- **`q_R` before a junction.** -/
theorem qF_left (J : Junction r N₀ s j σ τ a b) (ga : Good s σ a) (gb : Good s τ b)
    (h : Envs Q₀ H L M (glue s j a b) R) (h' : Envs Q₀ H L M a R)
    (big : 4 * Real.sqrt N₀ + 10 < r) (wide : 2 * rm + 8 ≤ r)
    (left : ∀ w ∈ R, tm s w < j - r) (card : R.card ≤ N₀) :
    qF Q₀ H L M rm N₀ β c (glue s j a b) R = qF Q₀ H L M rm N₀ β c a R := by
  have room : 4 ≤ r := by
    have := J.room
    omega
  have one := thRaw_left (β := β) J ga gb h.1 h'.1 big room left card
  have left' : ∀ w ∈ R.image mirrorCell, tm s w < j - r := by
    intro w hw
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hw
    rw [tm_mirrorCell]
    exact left y hy
  have two := thRaw_left (β := β) (J.mirror ga gb) (good_mir ga) (good_mir gb)
    (Q₀ := Q₀) (H := H) (L := L) (M := M) (R := R.image mirrorCell)
    (by rw [glue_mir]; exact h.2) h'.2 big room left' (card_image_le.trans card)
  rw [glue_mir] at two
  unfold qF thMean
  rw [one, two, J.nR_left wide left]

/-- **`q_R` after a junction.** -/
theorem qF_right (J : Junction r N₀ s j σ τ a b) (ga : Good s σ a) (gb : Good s τ b)
    (h : Envs Q₀ H L M (glue s j a b) R) (h' : Envs Q₀ H L M b R)
    (big : 4 * Real.sqrt N₀ + 10 < r) (wide : 2 * rm + 8 ≤ r)
    (right : ∀ w ∈ R, j + r < tm s w) (card : R.card ≤ N₀) :
    qF Q₀ H L M rm N₀ β c (glue s j a b) R = qF Q₀ H L M rm N₀ β c b R := by
  have room : 4 ≤ r := by
    have := J.room
    omega
  have one := thRaw_right (β := β) J ga gb h.1 h'.1 big room right card
  have right' : ∀ w ∈ R.image mirrorCell, j + r < tm s w := by
    intro w hw
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hw
    rw [tm_mirrorCell]
    exact right y hy
  have two := thRaw_right (β := β) (J.mirror ga gb) (good_mir ga) (good_mir gb)
    (Q₀ := Q₀) (H := H) (L := L) (M := M) (R := R.image mirrorCell)
    (by rw [glue_mir]; exact h.2) h'.2 big room right' (card_image_le.trans card)
  rw [glue_mir] at two
  unfold qF thMean
  rw [one, two, J.nR_right wide right]

/-- `Θ♭` and `n_R` do not change when the field and the set are translated together. -/
theorem qF_shift (h : R.Nonempty) (w : Cell 2) :
    qF Q₀ H L M rm N₀ β c ((tr w).map a) (R.image fun x ↦ x + w) =
      qF Q₀ H L M rm N₀ β c a R := by
  obtain ⟨w', hw'⟩ : ∃ w' : Cell 2, ∀ x, mirrorCell (x + w) = mirrorCell x + w' := by
    refine ⟨fun i ↦ -w i.rev, fun x ↦ funext fun i ↦ ?_⟩
    rw [Pi.add_apply, mirrorCell_apply, mirrorCell_apply, Pi.add_apply]
    ring
  have field : mir.map ((tr w).map a) = (tr w').map (mir.map a) := by
    funext x
    rw [mir_apply, tr_apply, tr_apply, mir_apply]
    refine congrArg (fun y ↦ mirrorCol 1 (a y)) ?_
    have e := hw' (mirrorCell x - w)
    rw [sub_add_cancel, mirrorCell_mirrorCell] at e
    have f : x - w' = mirrorCell (mirrorCell x - w) := by
      rw [sub_eq_iff_eq_add]
      exact e
    rw [f, mirrorCell_mirrorCell]
  have set : (R.image fun x ↦ x + w).image mirrorCell =
      (R.image mirrorCell).image fun x ↦ x + w' := by
    rw [image_image, image_image]
    exact image_congr fun x _ ↦ hw' x
  have card : (R.image fun x ↦ x + w).card = R.card :=
    card_image_of_injective _ (add_left_injective w)
  have n : nR rm N₀ ((tr w).map a) (R.image fun x ↦ x + w) = nR rm N₀ a R :=
    nR_map (tr w) rm N₀ a R
  unfold qF thMean
  rw [thRaw_shift h, field, set, thRaw_shift (h.image _), card, n]

end ColdIsing.Stepped
