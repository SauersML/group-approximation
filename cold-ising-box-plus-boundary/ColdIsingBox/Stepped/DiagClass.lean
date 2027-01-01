/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.Diag
public import ColdIsingBox.Stepped.Theta
public import ColdIsingBox.Stepped.Lift

/-!
# The class of a path

The field of a path which agrees with the ground state outside the box is a special group with no
finite wall.  So it satisfies `Env`: these are the classes of the words which consist of signs
only (lemma L14 of `DESIGN-P7.md`).
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose GroupGas Finset
open Contours (Site)
open ColdIsing.Frame (Sizes)

variable {s : ℤ} {σ σ₀ : ℤ → ℤ} {g : Cell 2 → ℤ} {Q : Finset (Site 2)} {H L M Rm : ℕ}

theorem special_diag (hg : ∀ x, g x = diagH s σ₀ x) (h₀ : IsPath σ₀) (h : IsPath σ)
    (hs : (σ 0 + s) % 2 = 0) {A : ℤ} {n : ℕ} (e : ∀ t, t < A ∨ A + n < t → σ t = σ₀ t)
    (out : ∀ x, x ∉ Q → diagH s σ x = g x) : Special g Q (diag s σ) ∅ where
  family := isFamily_diag hg h₀ h hs e
  base := isInterface_diag
  walls b hb := absurd hb (notMem_empty b)
  std := by
    refine ⟨diag s σ, mem_insert_self _ _, fun c ↦ ⟨fun hc ↦ ?_, fun hc ↦ ?_⟩⟩
    · have e' : c = diag s σ := (mem_insert.1 hc).resolve_right (notMem_empty c)
      rw [e']
    · induction hc with
      | refl => exact mem_insert_self _ _
      | tail _ l _ => exact l.2.1
  outside x hx := ⟨congrArg flat (out x hx), fun b hb ↦ absurd hb (notMem_empty b)⟩

theorem low_diag (h01 : ∀ x, g x = 0 ∨ g x = 1) (hR : 1 ≤ Rm) :
    Low g Rm (compose (diag s σ) ∅) := by
  rw [compose_empty le_rfl]
  intro x z hz
  have hd : diagH s σ x = 0 ∨ diagH s σ x = 1 := by
    unfold diagH
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  change flat (diagH s σ x) z = flat (g x) z
  unfold flat
  refine if_congr ?_ rfl rfl
  have := h01 x
  omega

/-- **The class of a path.** -/
theorem env_diag (hg : ∀ x, g x = diagH s σ₀ x) (h₀ : IsPath σ₀) (h : IsPath σ)
    (hs : (σ 0 + s) % 2 = 0) {A : ℤ} {n : ℕ} (e : ∀ t, t < A ∨ A + n < t → σ t = σ₀ t)
    (out : ∀ x, x ∉ Q → diagH s σ x = g x) (data : StepData g Q H) (sizes : Sizes 2 L H M Q)
    (room : Room H Rm) : Env g Q H L M Rm (diag s σ) ∅ :=
  ⟨data, sizes, room, special_diag hg h₀ h hs e out,
    low_diag data.zero_or_one room.pos⟩

end ColdIsing.Stepped
