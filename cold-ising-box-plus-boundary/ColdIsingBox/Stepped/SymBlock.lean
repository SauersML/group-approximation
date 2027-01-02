/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.BlockInner
public import ColdIsingBox.Stepped.Normal
public import ColdIsingBox.Stepped.Defect
public import ColdIsingBox.Stepped.BlockDeco

/-!
# From a normal block of a cut to a defect block

The block is moved so that it starts at the position `0`, and its tails are changed so that
they continue its first step.  Its weight does not change.
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose Finset
open Contours (Site)

variable {s : ℤ} {r rm N₀ ρ₀ H L M : ℕ} {β c : ℝ} {Q₀ : Finset (Site 2)}

/-- The block moved across the path by `2 d`. -/
noncomputable def Block.shift (B : Block r N₀ s) (d : ℤ) : Block r N₀ s where
  n := B.n
  u := B.u + (d + d)
  v := B.v + (d + d)
  σ := fun t ↦ B.σ t + (d + d)
  b := (tr ![d, d]).map B.b
  good := by
    have g := B.good.tr ![d, d]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_self,
      sub_zero] at g
    exact g
  straight t ht := by
    rw [texc_tr']
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_self,
      sub_zero]
    exact B.straight t ht
  clear_start := by
    have g := clear_tr (w := ![d, d]) B.clear_start
    simpa using g
  clear_end := by
    have g := clear_tr (w := ![d, d]) B.clear_end
    simpa using g
  at_start := by
    have g := atTime_tr (w := ![d, d]) B.at_start
    simpa using g
  at_end := by
    have g := atTime_tr (w := ![d, d]) B.at_end
    simpa using g

theorem tm_diag_add (x : Cell 2) (d : ℤ) : tm s (x + ![d, d]) = tm s x := by
  simp only [tm, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  ring

theorem tm_diag_sub (x : Cell 2) (d : ℤ) : tm s (x - ![d, d]) = tm s x := by
  simp only [tm, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  ring

theorem mirrorCell_diag_add (x : Cell 2) (d : ℤ) :
    mirrorCell (x + ![d, d]) = mirrorCell x - ![d, d] := by
  funext i
  have e : ∀ j : Fin 2, (![d, d] : Cell 2) j = d := by
    intro j
    fin_cases j <;> rfl
  simp only [mirrorCell_apply, Pi.add_apply, Pi.sub_apply, e]
  ring

theorem mir_tr_diag (a : Cell 2 → Col) (d : ℤ) :
    mir.map ((tr ![d, d]).map a) = (tr (-![d, d])).map (mir.map a) := by
  funext x
  have e : mirrorCell x - ![d, d] = mirrorCell (x + ![d, d]) := (mirrorCell_diag_add x d).symm
  rw [mir_apply, tr_apply, tr_apply, mir_apply, sub_neg_eq_add, e]

theorem Block.shift_exc (B : Block r N₀ s) (d : ℤ) : (B.shift d).exc = B.exc := by
  unfold Block.exc
  refine sum_congr rfl fun t _ ↦ ?_
  change texc s ((tr ![d, d]).map B.b) t = _
  rw [texc_tr']
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_self,
    sub_zero]

theorem Block.shift_xB (B : Block r N₀ s) (room : 7 ≤ r) (load : 27 ≤ N₀) (d : ℤ) :
    (B.shift d).xB rm ρ₀ c = B.xB rm ρ₀ c := by
  rw [B.xB_eq room load (fun u h _ _ ↦ mem_large_block room load B h),
    (B.shift d).xB_eq room load (fun u h _ _ ↦ mem_large_block room load (B.shift d) h)]
  refine sum_congr rfl fun t _ ↦ ?_
  have g := xT_tr (rm := rm) (ρ₀ := ρ₀) (N₀ := N₀) (c := c) (s := s) (a := B.b) ![d, d] t
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_self,
    add_zero] at g
  exact g

/-- Environments move with the field and the set. -/
theorem envs_shift {a : Cell 2 → Col} {R : Finset (Cell 2)} (ne : R.Nonempty) (d : ℤ)
    (h : Envs Q₀ H L M a R) :
    Envs Q₀ H L M ((tr ![d, d]).map a) (R.image fun x ↦ x + ![d, d]) := by
  have m : (R.image fun x ↦ x + ![d, d]).image mirrorCell =
      (R.image mirrorCell).image fun x ↦ x + -![d, d] := by
    rw [image_image, image_image]
    refine image_congr fun x _ ↦ ?_
    change mirrorCell (x + ![d, d]) = mirrorCell x + -![d, d]
    rw [mirrorCell_diag_add, sub_eq_add_neg]
  have one : (fun x ↦ (tr ![d, d]).map a (x + pin Q₀ (R.image fun x ↦ x + ![d, d]))) =
      fun x ↦ a (x + pin Q₀ R) := by
    funext x
    rw [tr_apply, pin_shift ne, ← add_assoc, add_sub_cancel_right]
  have two : (fun x ↦ mir.map ((tr ![d, d]).map a)
        (x + pin Q₀ ((R.image fun x ↦ x + ![d, d]).image mirrorCell))) =
      fun x ↦ mir.map a (x + pin Q₀ (R.image mirrorCell)) := by
    funext x
    rw [mir_tr_diag, m, tr_apply, pin_shift (ne.image _), sub_neg_eq_add]
    congr 1
    abel
  unfold Envs
  rw [one, two]
  exact h

theorem thMean_shift {a : Cell 2 → Col} {R : Finset (Cell 2)} (ne : R.Nonempty) (d : ℤ) :
    thMean Q₀ H L M β ((tr ![d, d]).map a) (R.image fun x ↦ x + ![d, d]) =
      thMean Q₀ H L M β a R := by
  have m : (R.image fun x ↦ x + ![d, d]).image mirrorCell =
      (R.image mirrorCell).image fun x ↦ x + -![d, d] := by
    rw [image_image, image_image]
    refine image_congr fun x _ ↦ ?_
    change mirrorCell (x + ![d, d]) = mirrorCell x + -![d, d]
    rw [mirrorCell_diag_add, sub_eq_add_neg]
  unfold thMean
  rw [thRaw_shift ne, mir_tr_diag, m, thRaw_shift (ne.image _)]

theorem Block.shift_wt (B : Block r N₀ s) (room : 7 ≤ r) (load : 27 ≤ N₀) (d : ℤ)
    {D : Finset (Finset (Cell 2))} (ne : ∀ R ∈ D, R.Nonempty) :
    (B.shift d).wt (D.image (image fun x ↦ x + ![d, d])) Q₀ H L M rm ρ₀ β c =
      B.wt D Q₀ H L M rm ρ₀ β c := by
  have inj : Function.Injective fun x : Cell 2 ↦ x + ![d, d] := add_left_injective _
  have n : (B.shift d).n = B.n := rfl
  unfold Block.wt
  rw [B.shift_exc, B.shift_xB room load, n, prod_image (image_injective inj).injOn]
  congr 1
  refine prod_congr rfl fun R hR ↦ ?_
  have count : nR rm N₀ (B.shift d).b (R.image fun x ↦ x + ![d, d]) = nR rm N₀ B.b R :=
    nR_map (tr ![d, d]) rm N₀ B.b R
  change Real.exp (thMean Q₀ H L M β ((tr ![d, d]).map B.b) (R.image fun x ↦ x + ![d, d]) +
        Real.exp (-(c / 2) * (R.image fun x ↦ x + ![d, d]).card) *
          nR rm N₀ (B.shift d).b (R.image fun x ↦ x + ![d, d])) - 1 =
    Real.exp (thMean Q₀ H L M β B.b R + Real.exp (-(c / 2) * R.card) * nR rm N₀ B.b R) - 1
  rw [thMean_shift (ne R hR), count, card_image_of_injective _ inj]

theorem Block.shift_normal {B : Block r N₀ s} (h : B.Normal) (d : ℤ) : (B.shift d).Normal := by
  have sm' : ∀ x : Cell 2, sm (x - ![d, d]) = sm x - (d + d) := by
    intro x
    simp only [sm, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    ring
  have key : ∀ (t y : ℤ) (x : Cell 2),
      line s t y (x - ![d, d]) = line s t (y + (d + d)) x := by
    intro t y x
    unfold line diag
    refine congrArg flat ?_
    unfold diagH lineP
    refine if_congr ?_ rfl rfl
    rw [tm_diag_sub, sm']
    omega
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · change (tr ![d, d]).map B.b x = line s 0 (B.u + (d + d)) x
    rw [tr_apply, h.left _ (by rwa [tm_diag_sub]), key]
  · change (tr ![d, d]).map B.b x = line s B.n (B.v + (d + d)) x
    change (B.n : ℤ) ≤ tm s x at hx
    rw [tr_apply, h.right _ (by rwa [tm_diag_sub]), key]

end ColdIsing.Stepped
