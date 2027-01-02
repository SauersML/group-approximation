/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.Flip
public import ColdIsingBox.Stepped.BoxEnv
public import ColdIsingBox.Stepped.Blocks

/-!
# Environments of a translated class (P7 L10)
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose GroupGas Finset
open Contours (Site)
open ColdIsing.Frame (Sizes)

variable {k H L M Rm : ℕ} {g : Cell k → ℤ} {Q : Finset (Site k)} {b₀ : Cell k → Col}
  {S : Finset (Cell k → Col)} (w : Cell k)

theorem tame_shift (h : Tame g) : Tame (fun x ↦ g (x - w)) := by
  intro a ha
  have hb : IsConfig g ((CellSym.shiftBy (-w)).map a) := by
    refine (CellSym.shiftBy (-w)).isConfig_map (g := fun x ↦ g (x - w)) (g' := g)
      (fun x ↦ ?_) ha
    change flat (g (x - w)) = flat (g (x + -w))
    rw [sub_eq_add_neg]
  have few := h _ hb
  refine (few.preimage (Set.image_injective.2
    (CellSym.shiftBy (-w)).π.injective).injOn).subset fun v hv ↦ ?_
  refine ⟨?_, hv.2.image _⟩
  rw [(CellSym.shiftBy (-w)).bad_map]
  exact (CellSym.shiftBy (-w)).isWall_image hv.1

theorem stepData_shift (h : StepData g Q H) :
    StepData (fun x ↦ g (x - w)) (Q.image fun x ↦ x + w) H where
  tame := tame_shift w h.tame
  zero_or_one x := h.zero_or_one (x - w)
  out := by
    intro y hy
    have hx : y - w ∉ Q := fun c ↦ hy (mem_image.2 ⟨_, c, sub_add_cancel y w⟩)
    obtain ⟨i, line⟩ := h.out _ hx
    refine ⟨i, ?_⟩
    have move : ∀ v : Site k, y - w + v ∉ Q ∧ (g (y - w + v) : ZMod 2) = (g (y - w) : ZMod 2) →
        y + v ∉ Q.image (fun x ↦ x + w) ∧
          (g (y + v - w) : ZMod 2) = (g (y - w) : ZMod 2) := by
      intro v hv
      have e : y + v - w = y - w + v := by abel
      refine ⟨fun c ↦ ?_, by rw [e]; exact hv.2⟩
      obtain ⟨x, hx, eq⟩ := mem_image.1 c
      have : x = y - w + v := by rw [← e, ← eq, add_sub_cancel_right]
      exact hv.1 (this ▸ hx)
    rcases line with line | line
    · exact Or.inl fun n ↦ move _ (line n)
    · exact Or.inr fun n ↦ move _ (line n)
  high := h.high

theorem special_shift (h : Special g Q b₀ S) :
    Special (fun x ↦ g (x - w)) (Q.image fun x ↦ x + w) ((CellSym.shiftBy w).map b₀)
      (S.image (CellSym.shiftBy w).map) where
  family := (shiftBase w).isFamily_map (g' := fun x ↦ g (x - w)) (fun x ↦ by
    change flat (g x) = flat (g (x + w - w))
    rw [add_sub_cancel_right]) h.family
  base := (shiftBase w).τ.isInterface_map h.base
  walls := by
    rw [forall_mem_image]
    exact fun b hb ↦ (shiftBase w).σ.isInterface_map (h.walls b hb)
  std := by
    have e : insert ((CellSym.shiftBy w).map b₀) (S.image (CellSym.shiftBy w).map) =
        (insert b₀ S).image (CellSym.shiftBy w).map := (image_insert _ _ _).symm
    rw [e]
    exact isStd_image (CellSym.shiftBy w).dist (CellSym.shiftBy w).map.injective.injOn
      (fun a _ u ↦ (CellSym.shiftBy w).plaqs_map a u) h.std
  outside := by
    intro y hy
    have hx : y - w ∉ Q := fun c ↦ hy (mem_image.2 ⟨_, c, sub_add_cancel y w⟩)
    obtain ⟨h₁, h₂⟩ := h.outside _ hx
    refine ⟨?_, ?_⟩
    · rw [shiftBy_map_apply, h₁]
    · rw [forall_mem_image]
      intro b hb
      rw [shiftBy_map_apply, h₂ b hb]

/-- **A translate of a class** is a class of the translated box. -/
theorem env_shift (hk : 2 ≤ k) (h : Env g Q H L M Rm b₀ S)
    (sizes : Sizes k L H M (Q.image fun x ↦ x + w)) :
    Env (fun x ↦ g (x - w)) (Q.image fun x ↦ x + w) H L M Rm ((CellSym.shiftBy w).map b₀)
      (S.image (CellSym.shiftBy w).map) := by
  refine ⟨stepData_shift w h.data, sizes, h.room, special_shift w h.special, ?_⟩
  intro y z hz
  have e : compose ((CellSym.shiftBy w).map b₀) (S.image (CellSym.shiftBy w).map) y =
      compose b₀ S (y - w) := by
    have c := (shiftBase w).compose_map hk h.special.family (y - w)
    change compose ((CellSym.shiftBy w).map b₀) (S.image (CellSym.shiftBy w).map)
      (y - w + w) = compose b₀ S (y - w) at c
    rwa [sub_add_cancel] at c
  rw [e]
  exact h.low (y - w) z hz

/-- **The environment of a translated field**, from the parts of the untranslated one.  The box
sizes are only asked of the translated box. -/
theorem env_step_at {g : Cell 2 → ℤ} {Q : Finset (Site 2)} {a : Cell 2 → Col} {s : ℤ}
    {σ : ℤ → ℤ} (data : StepData g Q H) (good : Good s σ a)
    (hout : ∀ x, x ∉ Q → a x = flat (g x)) (low : Low g Rm a) (z : Cell 2)
    (sizes : Sizes 2 L H M (Q.image fun x ↦ x + z)) (room : Room H Rm) :
    Env (fun x ↦ g (x - z)) (Q.image fun x ↦ x + z) H L M Rm (rest ((tr z).map a))
      (family ((tr z).map a)) := by
  have good' := good.tr z
  have out' : ∀ x : Cell 2, x ∉ Q.image (fun x ↦ x + z) →
      (tr z).map a x = flat (g (x - z)) := by
    intro x hx
    rw [tr_apply]
    exact hout _ fun c ↦ hx (mem_image.2 ⟨_, c, sub_add_cancel x z⟩)
  have config : IsConfig (fun x ↦ g (x - z)) ((tr z).map a) := by
    refine ⟨good'.near.column, (Q.image fun x ↦ x + z).finite_toSet.subset fun x hx ↦ ?_⟩
    by_contra c
    exact hx (out' x c)
  refine env_step (stepData_shift z data) sizes room config good'.interface out'
    (fun y c hc ↦ ?_) good'.group
  rw [tr_apply]
  exact low (y - z) c hc

end ColdIsing.Stepped
