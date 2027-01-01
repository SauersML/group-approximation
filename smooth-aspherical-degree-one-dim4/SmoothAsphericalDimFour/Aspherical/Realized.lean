/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import SmoothAsphericalDimFour.Aspherical.TowerAspherical

/-!
# Groups realized by finite aspherical graphs

A group `Γ` is *realized* by a finite graph if the complex of cliques is aspherical, and there are
group elements on the edges such that the transport is full and faithful, and every element belongs
to a closed walk at one vertex.  So the complex of cliques is a finite classifying
space of `Γ`, and one can read `Γ` off the edges.

`circleLap` is the lap around a circle with four edges, for the infinite cyclic group.
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

namespace SmoothAsphericalDimFour.Aspherical

noncomputable section

/-! ## Isomorphic groups -/

section Iso

variable {V : Type} {G : SimpleGraph V} {Γ Γ' : Type} [Group Γ] [Group Γ'] (γ : Voltage G Γ)
  (e : Γ ≃* Γ')

theorem Voltage.full_map (h : γ.transport.Full) : (γ.map e.toMonoidHom).transport.Full := by
  intro x y g
  obtain ⟨p, hp⟩ := h x y (e.symm g)
  refine ⟨p, ?_⟩
  rw [γ.transport_map]
  change e (γ.transport.hol p) = g
  rw [hp, e.apply_symm_apply]

theorem Voltage.faithful_map (h : γ.transport.Faithful) :
    (γ.map e.toMonoidHom).transport.Faithful := by
  intro x p hp
  rw [γ.transport_map] at hp
  exact h x p ((map_eq_one_iff e e.injective).1 hp)

end Iso

/-! ## A point and a circle -/

/-- The lap around the circle with four edges. -/
def circleLap : Lap (necklaceVoltage (le_refl 4)) 0 (Multiplicative.ofAdd 1) := by
  have a : ∀ {u v : Fin 4}, (chain 4).Adj u v → Close (necklace 4) u v := fun k ↦
    Or.inr ((necklaceSeam (le_refl 4)).adj_iff.2 (Or.inl k))
  have k₁ : (chain 4).Adj 0 1 := chain_adj.2 (Or.inl rfl)
  have k₂ : (chain 4).Adj 1 2 := chain_adj.2 (Or.inl rfl)
  have k₃ : (chain 4).Adj 2 3 := chain_adj.2 (Or.inl rfl)
  have k₄ : lastStep 4 3 0 := ⟨rfl, rfl⟩
  refine (Lap.square (necklaceVoltage (le_refl 4)) (a k₁) (a k₂) (a k₃)
    (Or.inr ((necklaceSeam (le_refl 4)).adj_iff.2 (Or.inr (Or.inl k₄))))).cast ?_
  have e₁ : (necklaceVoltage (le_refl 4)).g 0 1 = 1 := (necklaceSeam (le_refl 4)).val_old k₁
  have e₂ : (necklaceVoltage (le_refl 4)).g 1 2 = 1 := (necklaceSeam (le_refl 4)).val_old k₂
  have e₃ : (necklaceVoltage (le_refl 4)).g 2 3 = 1 := (necklaceSeam (le_refl 4)).val_old k₃
  have e₄ : (necklaceVoltage (le_refl 4)).g 3 0 = Multiplicative.ofAdd 1 :=
    (necklaceSeam (le_refl 4)).val_new k₄
  rw [e₁, e₂, e₃, e₄, one_mul, one_mul, one_mul]

end

end SmoothAsphericalDimFour.Aspherical
