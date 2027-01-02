/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.ThetaBox
public import ColdIsingBox.Stepped.Mirror
public import ColdIsingBox.Stepped.Sym
public import ColdIsingBox.Stepped.FieldDeco

/-!
# The mirror half of `Θ♭` (P7 L10)
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose Finset
open Contours (Site)

variable {s : ℤ} {σ : ℤ → ℤ} {a : Cell 2 → Col} {Q₀ Q Q₁ : Finset (Site 2)} {H L M Rm : ℕ}
  {β : ℝ} {R : Finset (Cell 2)}

theorem flip_rho_mirror (c : ℤ) (x : Cell 2) :
    (flipB c).σ.ρ x = mirrorCell x + fun _ ↦ c := by
  funext i
  rfl

theorem flip_walls_tr (c : ℤ) (a : Cell 2 → Col) :
    (flipB c).σ.map a = (tr fun _ ↦ c).map ((CellSym.mirror 0).map a) := by
  funext x
  obtain ⟨y, rfl⟩ := (flipB (k := 2) c).σ.ρ.surjective x
  rw [CellSym.map_apply, tr_apply, flip_rho_mirror, add_sub_cancel_right]
  exact (CellSym.map_apply (CellSym.mirror 0) a y).symm

theorem flip_base_tr (c : ℤ) (a : Cell 2 → Col) :
    (flipB c).τ.map a = (tr fun _ ↦ c).map (mir.map a) := by
  funext x
  obtain ⟨y, rfl⟩ := (flipB (k := 2) c).τ.ρ.surjective x
  rw [CellSym.map_apply, tr_apply, flip_base_rho, flip_rho_mirror, add_sub_cancel_right]
  exact (CellSym.map_apply (CellSym.mirror 1) a y).symm

/-- **The mirror half of `Θ♭` is the same `Θsym`**, in the mirrored box. -/
theorem thRaw_mir_eq_box (good : Good s σ a) {g : Cell 2 → ℤ}
    (env : Env g Q₁ H L M Rm (rest a) (family a)) (room : Room H (Rm + 2))
    (ne : R.Nonempty)
    (hQ : Q₁.image mirrorCell = Q₀.image fun x ↦ x + pin Q₀ (R.image mirrorCell))
    (ha : HasEnv Q₀ H L M fun x ↦ mir.map a (x + pin Q₀ (R.image mirrorCell))) :
    thRaw Q₀ H L M β (mir.map a) (R.image mirrorCell) =
      Thetas g Q₁ H L M β (rest a) (family a) R := by
  obtain ⟨c, hc⟩ : ∃ c : ℤ, c = (L : ℤ) + 2 := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : Cell 2, w = fun _ ↦ c := ⟨_, rfl⟩
  have rho : ∀ x : Cell 2, (flipB c).σ.ρ x = mirrorCell x + w := fun x ↦ by
    rw [flip_rho_mirror, hw]
  have ne' : (R.image mirrorCell).Nonempty := ne.image _
  have move : (R.image mirrorCell).image (fun x ↦ x + w) = R.image (flipB c).σ.ρ := by
    rw [image_image]
    exact image_congr fun x _ ↦ (rho x).symm
  have good' := (good_mir good).tr w
  have room1 : Room H (Rm + 1) := ⟨by omega, by
    have := room.room
    omega⟩
  have env' := flip_env le_rfl env room1
  rw [← hc] at env'
  obtain ⟨m1, m2⟩ := family_mir good.even good.near good.few
  obtain ⟨t1, t2⟩ := family_tr (w := w) (good_mir good).near (good_mir good).few
  have base : rest ((tr w).map (mir.map a)) = (flipB c).τ.map (rest a) := by
    rw [t1, m1, flip_base_tr, hw]
  have walls : family ((tr w).map (mir.map a)) = (family a).image (flipB c).σ.map := by
    rw [t2, m2, image_image]
    refine image_congr fun b _ ↦ ?_
    rw [hw]
    exact (flip_walls_tr c b).symm
  rw [← base, ← walls] at env'
  have corner' : pin Q₀ (R.image (flipB c).σ.ρ) = pin Q₀ (R.image mirrorCell) + w := by
    rw [← move, pin_shift (Q₀ := Q₀) ne']
  have box : (Q₁.image (flipB c).σ.ρ).image (fun x ↦ x + -pin Q₀ (R.image (flipB c).σ.ρ))
      = Q₀ := by
    have e : Q₁.image (flipB c).σ.ρ = (Q₁.image mirrorCell).image fun x ↦ x + w := by
      rw [image_image]
      exact image_congr fun x _ ↦ rho x
    rw [e, hQ, image_image, image_image, corner']
    refine (image_congr fun x _ ↦ ?_).trans image_id
    simp only [Function.comp, id]
    abel
  have ha' : HasEnv Q₀ H L M fun x ↦
      (tr w).map (mir.map a) (x + pin Q₀ (R.image (flipB c).σ.ρ)) := by
    have e : (fun x ↦ (tr w).map (mir.map a) (x + pin Q₀ (R.image (flipB c).σ.ρ))) =
        fun x ↦ mir.map a (x + pin Q₀ (R.image mirrorCell)) := by
      funext x
      rw [tr_apply, corner', ← add_assoc, add_sub_cancel_right]
    rw [e]
    exact ha
  have main := thRaw_eq_box (β := β) good' env' (by
    have e : Rm + 1 + 1 = Rm + 2 := by omega
    rw [e]
    exact room) box ha'
  rw [← thRaw_shift (Q₀ := Q₀) (H := H) (L := L) (M := M) (β := β) (a := mir.map a) ne' w,
    move, main, base, walls, hc]
  exact thetas_flip R

/-- **`Θ♭` against `Θ` in the box of the field, both halves.** -/
theorem abs_thetas_sub_thMean_le {c : ℝ} (hc : 24 ≤ c) : ∃ β₀ : ℝ, ∀ β ≥ β₀,
    ∀ (Q₀ Q Q₁ Q₂ : Finset (Site 2)) (H L M Rm Rm' Rm'' r N₀ : ℕ) (s : ℤ) (σ : ℤ → ℤ)
      (a : Cell 2 → Col) (g : Cell 2 → ℤ) (R : Finset (Cell 2)) (d : ℕ),
      Good s σ a → Env g Q H L M Rm (rest a) (family a) → Room H (Rm + 1) →
      Env g Q₁ H L M Rm' (rest a) (family a) → Room H (Rm' + 1) → Q ⊆ Q₁ →
      Env g Q₂ H L M Rm'' (rest a) (family a) → Room H (Rm'' + 2) → Q ⊆ Q₂ →
      Q₁.image (fun x ↦ x + -pin Q₀ R) = Q₀ →
      Q₂.image mirrorCell = Q₀.image (fun x ↦ x + pin Q₀ (R.image mirrorCell)) →
      Envs Q₀ H L M a R → R.Nonempty → Nat.sqrt N₀ + 1 ≤ r → 1 ≤ d →
      (∀ y ∈ R, ∀ z ∉ Q, d ≤ Groups.gap y z) →
      |Thetas g Q H L M β (rest a) (family a) R - thMean Q₀ H L M β a R| ≤
        Real.exp (-(c / 8) * R.card) * relevance r N₀ (rest a) (family a) R *
          Real.exp (-(β * d / 32)) := by
  obtain ⟨β₀, h⟩ := abs_thetas_two_le hc
  refine ⟨β₀, fun β hβ Q₀ Q Q₁ Q₂ H L M Rm Rm' Rm'' r N₀ s σ a g R d good env room env₁
    room₁ sub₁ env₂ room₂ sub₂ hQ₁ hQ₂ ha ne hr hd far ↦ ?_⟩
  have room₂' : Room H (Rm'' + 1) := ⟨by omega, by
    have := room₂.room
    omega⟩
  have e₁ := thRaw_eq_box (β := β) good env₁ room₁ hQ₁ ha.1
  have e₂ := thRaw_mir_eq_box (β := β) good env₂ room₂ ne hQ₂ ha.2
  have b₁ := h β hβ g Q Q₁ H L M Rm Rm' _ _ env env₁ sub₁ room room₁ r N₀ hr R d hd far
  have b₂ := h β hβ g Q Q₂ H L M Rm Rm'' _ _ env env₂ sub₂ room room₂' r N₀ hr R d hd far
  rw [← e₁] at b₁
  rw [← e₂] at b₂
  unfold thMean
  rw [abs_le] at b₁ b₂ ⊢
  constructor <;> linarith [b₁.1, b₁.2, b₂.1, b₂.2]

end ColdIsing.Stepped
