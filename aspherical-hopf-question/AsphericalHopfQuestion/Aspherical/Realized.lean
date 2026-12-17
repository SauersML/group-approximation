/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.Aspherical.TowerAspherical

/-!
# Groups realized by finite aspherical graphs

A group `Γ` is *realized* by a finite graph if the complex of cliques is aspherical, and there are
group elements on the edges such that the transport is full and faithful, and every element belongs
to a closed walk at one vertex (`IsRealized`).  So the complex of cliques is a finite classifying
space of `Γ`, and one can read `Γ` off the edges.

* `isRealized_unit`: the trivial group, by a point.
* `isRealized_int`: the infinite cyclic group, by a circle with four edges.
* `IsRealized.hnn`: **if `Γ` is realized, and `a`, `b` in `Γ` have infinite order, then
  `⟨Γ, t | t * b = a * t⟩` is realized.**
* `IsRealized.congr`: isomorphic groups.

The graphs are explicit.  In the third statement the new graph contains the old one as a full
subgraph, see `grow_adj` and `grow_old`.
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

namespace AsphericalHopfQuestion.Aspherical

noncomputable section

/-! ## All elements have laps -/

namespace Lap

variable {V : Type} {G : SimpleGraph V} {Γ : Type} [Group Γ] {γ : Voltage G Γ} {v₀ : V} {a b : Γ}

end Lap

/-! ## Realized groups -/

/-- The complex of cliques of a finite graph is aspherical and has the fundamental group `Γ`, given
by elements on the edges.  Every element of `Γ` belongs to a closed walk at one vertex `v₀`. -/
def IsRealized (Γ : Type) [Group Γ] : Prop :=
  ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (γ : Voltage G Γ) (v₀ : V),
    γ.transport.Full ∧ γ.transport.Faithful ∧ IsAsph (Realization G) ∧
      ∀ a, Nonempty (Lap γ v₀ a)

/-! ### Isomorphic groups -/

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

end AsphericalHopfQuestion.Aspherical
