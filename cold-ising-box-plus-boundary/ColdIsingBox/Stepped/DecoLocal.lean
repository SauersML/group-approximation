/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.Decorated
public import ColdIsingBox.Stepped.FlipJunction
public import ColdIsingBox.Stepped.Translate
public import ColdIsingBox.Stepped.Blocks

/-!
# `Θ♭` does not see the field beyond a clear time (P7 L12)
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose Finset
open Contours (Site)

variable {s j : ℤ} {σ τ : ℤ → ℤ} {a b : Cell 2 → Col} {r N₀ : ℕ} {R : Finset (Cell 2)}
  {Q₀ : Finset (Site 2)} {H L M : ℕ} {β : ℝ}

theorem glue_tr (w : Cell 2) :
    glue s (j + (w 0 - w 1)) ((tr w).map a) ((tr w).map b) = (tr w).map (glue s j a b) := by
  funext x
  rw [tr_apply]
  unfold glue
  rw [tr_apply, tr_apply]
  refine if_congr ?_ rfl rfl
  rw [tm_sub]
  omega

theorem Junction.tr (J : Junction r N₀ s j σ τ a b) (ga : Good s σ a) (gb : Good s τ b)
    (w : Cell 2) : ∃ σ' τ', Junction r N₀ s (j + (w 0 - w 1)) σ' τ' ((Stepped.tr w).map a)
      ((Stepped.tr w).map b) ∧ Good s σ' ((Stepped.tr w).map a) ∧
        Good s τ' ((Stepped.tr w).map b) := by
  have ga' := ga.tr w
  have gb' := gb.tr w
  refine ⟨_, _, ⟨J.room, J.load, ga'.near, gb'.near, fun x hx ↦ ?_, clear_tr J.clear_left,
    clear_tr J.clear_right⟩, ga', gb'⟩
  rw [tr_apply, tr_apply]
  refine J.agree _ ?_
  rw [tm_sub]
  omega

/-- The field `a`, moved, has an environment in the box `Q₀`. -/
def HasEnv (Q₀ : Finset (Site 2)) (H L M : ℕ) (a : Cell 2 → Col) : Prop :=
  ∃ g : Cell 2 → ℤ, ∃ Rm, Env g Q₀ H L M Rm (rest a) (family a) ∧ Room H (Rm + 1)

theorem Env.raise {g : Cell 2 → ℤ} {Q : Finset (Site 2)} {Rm Rm' : ℕ} {b₀ : Cell 2 → Col}
    {S : Finset (Cell 2 → Col)} (h : Env g Q H L M Rm b₀ S) (le : Rm ≤ Rm') (room : Room H Rm') :
    Env g Q H L M Rm' b₀ S :=
  ⟨h.data, h.sizes, room, h.special,
    fun x z hz ↦ h.low x z (by omega)⟩

/-- Two fields with environments have them with a common height bound. -/
theorem HasEnv.common {a b : Cell 2 → Col} (ha : HasEnv Q₀ H L M a) (hb : HasEnv Q₀ H L M b) :
    ∃ g g' : Cell 2 → ℤ, ∃ Rm, Env g Q₀ H L M Rm (rest a) (family a) ∧
      Env g' Q₀ H L M Rm (rest b) (family b) ∧ Room H (Rm + 1) := by
  obtain ⟨g, R1, e1, r1⟩ := ha
  obtain ⟨g', R2, e2, r2⟩ := hb
  have room : Room H (max R1 R2 + 1) := by
    rcases le_total R1 R2 with c | c
    · rwa [max_eq_right c]
    · rwa [max_eq_left c]
  have room' : Room H (max R1 R2) := by
    rcases le_total R1 R2 with c | c
    · rw [max_eq_right c]
      exact e2.room
    · rw [max_eq_left c]
      exact e1.room
  exact ⟨g, g', _, e1.raise (le_max_left _ _) room', e2.raise (le_max_right _ _) room', room⟩

theorem thAt_eq {a : Cell 2 → Col} (ha : HasEnv Q₀ H L M a) (R : Finset (Cell 2)) :
    ∃ g : Cell 2 → ℤ, ∃ Rm, Env g Q₀ H L M Rm (rest a) (family a) ∧ Room H (Rm + 1) ∧
      thAt Q₀ H L M β a R = Thetas g Q₀ H L M β (rest a) (family a) R := by
  have h : ∃ g : Cell 2 → ℤ, ∃ Rm, Env g Q₀ H L M Rm (rest a) (family a) ∧ Room H (Rm + 1) := ha
  obtain ⟨Rm, e, room⟩ := h.choose_spec
  refine ⟨h.choose, Rm, e, room, ?_⟩
  unfold thAt
  rw [dif_pos h]

theorem thAt_left (J : Junction r N₀ s j σ τ a b) (ga : Good s σ a) (gb : Good s τ b)
    (h : HasEnv Q₀ H L M (glue s j a b)) (h' : HasEnv Q₀ H L M a)
    (big : 4 * Real.sqrt N₀ + 10 < r) (room : 4 ≤ r) (left : ∀ w ∈ R, tm s w < j - r)
    (card : R.card ≤ N₀) :
    thAt Q₀ H L M β (glue s j a b) R = thAt Q₀ H L M β a R := by
  obtain ⟨g, Rm, e, rm, eq⟩ := thAt_eq (β := β) h R
  obtain ⟨g', Rm', e', rm', eq'⟩ := thAt_eq (β := β) h' R
  obtain ⟨g₁, g₂, Rc, f, f', rc⟩ := HasEnv.common h h'
  have same : ∀ {g g' : Cell 2 → ℤ} {Rm : ℕ} {c : Cell 2 → Col},
      Env g Q₀ H L M Rm (rest c) (family c) → Env g' Q₀ H L M Rm (rest c) (family c) →
      Room H (Rm + 1) → Thetas g Q₀ H L M β (rest c) (family c) R =
        Thetas g' Q₀ H L M β (rest c) (family c) R := by
    intro g g' Rm c e1 e2 r1
    have f1 := flip_env le_rfl e1 r1
    have f2 := flip_env le_rfl e2 r1
    unfold Thetas ThetaF
    rw [theta_local le_rfl e1 e2 R (fun _ _ _ _ ↦ rfl) (fun _ _ _ ↦ Iff.rfl),
      theta_local le_rfl f1 f2 _ (fun _ _ _ _ ↦ rfl) (fun _ _ _ ↦ Iff.rfl)]
  have raise : ∀ {g g' : Cell 2 → ℤ} {R1 R2 : ℕ} {c : Cell 2 → Col},
      Env g Q₀ H L M R1 (rest c) (family c) → Room H (R1 + 1) →
      Env g' Q₀ H L M R2 (rest c) (family c) → Room H (R2 + 1) →
      Thetas g Q₀ H L M β (rest c) (family c) R =
        Thetas g' Q₀ H L M β (rest c) (family c) R := by
    intro g g' R1 R2 c e1 r1 e2 r2
    have room' : Room H (max R1 R2 + 1) := by
      rcases le_total R1 R2 with q | q
      · rwa [max_eq_right q]
      · rwa [max_eq_left q]
    have room'' : Room H (max R1 R2) := by
      rcases le_total R1 R2 with q | q
      · rw [max_eq_right q]
        exact e2.room
      · rw [max_eq_left q]
        exact e1.room
    exact same (e1.raise (le_max_left _ _) room'') (e2.raise (le_max_right _ _) room'') room'
  rw [eq, eq', raise e rm f rc, raise e' rm' f' rc]
  exact thetas_left J ga gb f f' rc big room left card

theorem thAt_right (J : Junction r N₀ s j σ τ a b) (ga : Good s σ a) (gb : Good s τ b)
    (h : HasEnv Q₀ H L M (glue s j a b)) (h' : HasEnv Q₀ H L M b)
    (big : 4 * Real.sqrt N₀ + 10 < r) (room : 4 ≤ r) (right : ∀ w ∈ R, j + r < tm s w)
    (card : R.card ≤ N₀) :
    thAt Q₀ H L M β (glue s j a b) R = thAt Q₀ H L M β b R := by
  obtain ⟨g, Rm, e, rm, eq⟩ := thAt_eq (β := β) h R
  obtain ⟨g', Rm', e', rm', eq'⟩ := thAt_eq (β := β) h' R
  obtain ⟨g₁, g₂, Rc, f, f', rc⟩ := HasEnv.common h h'
  have same : ∀ {g g' : Cell 2 → ℤ} {R1 R2 : ℕ} {c : Cell 2 → Col},
      Env g Q₀ H L M R1 (rest c) (family c) → Room H (R1 + 1) →
      Env g' Q₀ H L M R2 (rest c) (family c) → Room H (R2 + 1) →
      Thetas g Q₀ H L M β (rest c) (family c) R =
        Thetas g' Q₀ H L M β (rest c) (family c) R := by
    intro g g' R1 R2 c e1 r1 e2 r2
    have room' : Room H (max R1 R2 + 1) := by
      rcases le_total R1 R2 with q | q
      · rwa [max_eq_right q]
      · rwa [max_eq_left q]
    have room'' : Room H (max R1 R2) := by
      rcases le_total R1 R2 with q | q
      · rw [max_eq_right q]
        exact e2.room
      · rw [max_eq_left q]
        exact e1.room
    have k1 := e1.raise (le_max_left _ _) room''
    have k2 := e2.raise (le_max_right _ _) room''
    have f1 := flip_env le_rfl k1 room'
    have f2 := flip_env le_rfl k2 room'
    unfold Thetas ThetaF
    rw [theta_local le_rfl k1 k2 R (fun _ _ _ _ ↦ rfl) (fun _ _ _ ↦ Iff.rfl),
      theta_local le_rfl f1 f2 _ (fun _ _ _ _ ↦ rfl) (fun _ _ _ ↦ Iff.rfl)]
  rw [eq, eq', same e rm f rc, same e' rm' f' rc]
  exact thetas_right J ga gb f f' rc big room right card

/-- **`Θ♭` before a junction.** -/
theorem thRaw_left (J : Junction r N₀ s j σ τ a b) (ga : Good s σ a) (gb : Good s τ b)
    (h : HasEnv Q₀ H L M fun x ↦ glue s j a b (x + pin Q₀ R))
    (h' : HasEnv Q₀ H L M fun x ↦ a (x + pin Q₀ R))
    (big : 4 * Real.sqrt N₀ + 10 < r) (room : 4 ≤ r) (left : ∀ w ∈ R, tm s w < j - r)
    (card : R.card ≤ N₀) :
    thRaw Q₀ H L M β (glue s j a b) R = thRaw Q₀ H L M β a R := by
  obtain ⟨σ', τ', J', ga', gb'⟩ := J.tr ga gb (-pin Q₀ R)
  have move : ∀ c : Cell 2 → Col, (Stepped.tr (-pin Q₀ R)).map c = fun x ↦ c (x + pin Q₀ R) := by
    intro c
    funext x
    rw [tr_apply, sub_neg_eq_add]
  have whole : glue s (j + ((-pin Q₀ R) 0 - (-pin Q₀ R) 1)) (fun x ↦ a (x + pin Q₀ R))
      (fun x ↦ b (x + pin Q₀ R)) = fun x ↦ glue s j a b (x + pin Q₀ R) := by
    rw [← move a, ← move b, glue_tr, move]
  rw [move, move] at J'
  rw [move] at ga' gb'
  unfold thRaw
  rw [← whole] at h ⊢
  refine thAt_left J' ga' gb' h h' big room (fun w hw ↦ ?_) (card_image_le.trans card)
  obtain ⟨y, hy, rfl⟩ := mem_image.1 hw
  have := left y hy
  rw [tm_sub]
  simp only [Pi.neg_apply]
  omega

/-- **`Θ♭` after a junction.** -/
theorem thRaw_right (J : Junction r N₀ s j σ τ a b) (ga : Good s σ a) (gb : Good s τ b)
    (h : HasEnv Q₀ H L M fun x ↦ glue s j a b (x + pin Q₀ R))
    (h' : HasEnv Q₀ H L M fun x ↦ b (x + pin Q₀ R))
    (big : 4 * Real.sqrt N₀ + 10 < r) (room : 4 ≤ r) (right : ∀ w ∈ R, j + r < tm s w)
    (card : R.card ≤ N₀) :
    thRaw Q₀ H L M β (glue s j a b) R = thRaw Q₀ H L M β b R := by
  obtain ⟨σ', τ', J', ga', gb'⟩ := J.tr ga gb (-pin Q₀ R)
  have move : ∀ c : Cell 2 → Col, (Stepped.tr (-pin Q₀ R)).map c = fun x ↦ c (x + pin Q₀ R) := by
    intro c
    funext x
    rw [tr_apply, sub_neg_eq_add]
  have whole : glue s (j + ((-pin Q₀ R) 0 - (-pin Q₀ R) 1)) (fun x ↦ a (x + pin Q₀ R))
      (fun x ↦ b (x + pin Q₀ R)) = fun x ↦ glue s j a b (x + pin Q₀ R) := by
    rw [← move a, ← move b, glue_tr, move]
  rw [move, move] at J'
  rw [move] at ga' gb'
  unfold thRaw
  rw [← whole] at h ⊢
  refine thAt_right J' ga' gb' h h' big room (fun w hw ↦ ?_) (card_image_le.trans card)
  obtain ⟨y, hy, rfl⟩ := mem_image.1 hw
  have := right y hy
  rw [tm_sub]
  simp only [Pi.neg_apply]
  omega

end ColdIsing.Stepped
