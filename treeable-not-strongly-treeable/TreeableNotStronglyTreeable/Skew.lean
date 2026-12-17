/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import TreeableNotStronglyTreeable.Words

/-!
# Cocycles of actions, and how to extend them

A *cocycle* of an action of `G` on `V` with values in a group `Λ` is a map `σ : V → G → Λ` with
`σ v (g * h) = σ (h • v) g * σ v h`. It is the same as an action of `G` on `V × Λ` that lies over the
action on `V` and commutes with the multiplications of `Λ` from the right. So the universal properties
of groups extend cocycles:

* `exists_cocycle_free`: a cocycle of a free group may have any values on the generators;
* `exists_cocycle_pushout`: cocycles of two groups that agree on a common subgroup extend to the
  amalgamated product.

`isForest_of_cocycleOn`: a graph is a forest if there is a cocycle with values in the free group that
gives back the label of every edge.
-/

@[expose] public section

set_option autoImplicit false

namespace TreeableNotStronglyTreeable

open Monoid

section Cocycles

variable {G V Λ : Type*} [Group G] [MulAction G V] [Group Λ]

/-- `θ` is a cocycle on the set `V` on which `G` acts. -/
def IsCocycleOn (θ : V → G → Λ) : Prop := ∀ v g h, θ v (g * h) = θ (h • v) g * θ v h

variable {θ : V → G → Λ}

theorem IsCocycleOn.one (hθ : IsCocycleOn θ) (v : V) : θ v 1 = 1 := by
  have h := hθ v 1 1
  rw [one_smul, mul_one] at h
  exact mul_left_cancel (a := θ v 1) (by rw [mul_one]; exact h.symm)

theorem IsCocycleOn.inv (hθ : IsCocycleOn θ) (v : V) (h : G) : θ (h • v) h⁻¹ = (θ v h)⁻¹ := by
  have h3 := hθ v h⁻¹ h
  rw [inv_mul_cancel, hθ.one] at h3
  exact eq_inv_of_mul_eq_one_left h3.symm

/-- The steps whose value lies in a subgroup form a relation. -/
theorem IsCocycleOn.isSubrel (hθ : IsCocycleOn θ) (H : Subgroup Λ) :
    IsSubrel fun v g => θ v g ∈ H where
  one v := by
    rw [hθ.one]
    exact one_mem H
  mul := by
    intro v g h h2 h3
    rw [hθ]
    exact mul_mem h3 h2
  inv := by
    intro v h h2
    rw [hθ.inv]
    exact inv_mem h2

theorem isSubrel_top : IsSubrel fun (_ : V) (_ : G) => True :=
  ⟨fun _ => trivial, fun _ _ => trivial, fun _ => trivial⟩

/-- Two cocycles that agree on generators agree. -/
theorem IsCocycleOn.eq_of_closure {θ' : V → G → Λ} (hθ : IsCocycleOn θ) (hθ' : IsCocycleOn θ')
    {S : Set G} (hS : ∀ s ∈ S, ∀ v, θ v s = θ' v s) {g : G} (hg : g ∈ Subgroup.closure S) :
    ∀ v, θ v g = θ' v g := by
  induction hg using Subgroup.closure_induction with
  | mem s hs => exact hS s hs
  | one =>
    intro v
    rw [hθ.one, hθ'.one]
  | mul x y _ _ hx hy =>
    intro v
    rw [hθ, hθ', hx, hy]
  | inv x _ hx =>
    intro v
    have h1 := hθ.inv (x⁻¹ • v) x
    have h2 := hθ'.inv (x⁻¹ • v) x
    rw [smul_inv_smul] at h1 h2
    rw [h1, h2, hx]

/-- A graph is a forest if a cocycle with values in the free group gives back its labels. -/
theorem isForest_of_cocycleOn {σ : V → G → FreeGroup G} (hσ : IsCocycleOn σ) {D : V → G → Prop}
    (hD : ∀ v g, D v g → σ v g = FreeGroup.of g) : IsForest D :=
  IsForest.of_cocycle (P := fun _ _ => True) isSubrel_top ⟨fun {v g h} _ _ => hσ v g h⟩
    fun v g h => ⟨trivial, hD v g h⟩

end Cocycles

/-! ### Actions on `V × Λ` -/

section Skew

variable {G V Λ : Type*} [Group G] [MulAction G V] [Group Λ]

/-- The permutation `s` lies over the action of `g` and commutes with `Λ`. -/
def IsSkew (g : G) (s : Equiv.Perm (V × Λ)) : Prop :=
  ∀ v l, s (v, l) = (g • v, (s (v, 1)).2 * l)

theorem isSkew_one : IsSkew (1 : G) (1 : Equiv.Perm (V × Λ)) := by
  intro v l
  refine Prod.ext (one_smul G v).symm ?_
  exact (one_mul l).symm

theorem IsSkew.mul {g h : G} {s t : Equiv.Perm (V × Λ)} (hs : IsSkew g s) (ht : IsSkew h t) :
    IsSkew (g * h) (s * t) := by
  intro v l
  have h1 : ∀ l, (s * t) (v, l) = (g • h • v, (s (h • v, 1)).2 * ((t (v, 1)).2 * l)) := by
    intro l
    rw [Equiv.Perm.mul_apply, ht v l, hs]
  rw [h1 l, h1 1]
  refine Prod.ext (mul_smul g h v).symm ?_
  change (s (h • v, 1)).2 * ((t (v, 1)).2 * l) = (s (h • v, 1)).2 * ((t (v, 1)).2 * 1) * l
  rw [mul_one, mul_assoc]

theorem IsSkew.inv {g : G} {s : Equiv.Perm (V × Λ)} (hs : IsSkew g s) : IsSkew g⁻¹ s⁻¹ := by
  have h1 : ∀ v l, s⁻¹ (v, l) = (g⁻¹ • v, ((s (g⁻¹ • v, 1)).2)⁻¹ * l) := by
    intro v l
    rw [Equiv.Perm.inv_eq_iff_eq, hs, smul_inv_smul, mul_inv_cancel_left]
  intro v l
  rw [h1 v l, h1 v 1, mul_one]

/-- The permutation of `V × Λ` with a given step and given values. -/
def skewPerm (g : G) (f : V → Λ) : Equiv.Perm (V × Λ) where
  toFun q := (g • q.1, f q.1 * q.2)
  invFun q := (g⁻¹ • q.1, (f (g⁻¹ • q.1))⁻¹ * q.2)
  left_inv q := Prod.ext (inv_smul_smul g q.1) (by
    change (f (g⁻¹ • g • q.1))⁻¹ * (f q.1 * q.2) = q.2
    rw [inv_smul_smul, inv_mul_cancel_left])
  right_inv q := Prod.ext (smul_inv_smul g q.1) (mul_inv_cancel_left _ _)

theorem isSkew_skewPerm (g : G) (f : V → Λ) : IsSkew g (skewPerm g f) := by
  intro v l
  change (g • v, f v * l) = (g • v, f v * 1 * l)
  rw [mul_one]

/-- An action on `V × Λ` over the action on `V` gives a cocycle. -/
theorem isCocycleOn_of_skew {π : G →* Equiv.Perm (V × Λ)} (hπ : ∀ g, IsSkew g (π g)) :
    IsCocycleOn fun v g => (π g (v, 1)).2 := by
  intro v g h
  change (π (g * h) (v, 1)).2 = (π g (h • v, 1)).2 * (π h (v, 1)).2
  rw [map_mul, Equiv.Perm.mul_apply, hπ h v 1, mul_one, hπ g]

/-- A cocycle gives an action on `V × Λ`. -/
def skewHom {θ : V → G → Λ} (hθ : IsCocycleOn θ) : G →* Equiv.Perm (V × Λ) where
  toFun g := skewPerm g fun v => θ v g
  map_one' := Equiv.ext fun q => Prod.ext (one_smul G q.1) (by
    change θ q.1 1 * q.2 = q.2
    rw [hθ.one, one_mul])
  map_mul' g h := Equiv.ext fun q => Prod.ext (mul_smul g h q.1) (by
    change θ q.1 (g * h) * q.2 = θ (h • q.1) g * (θ q.1 h * q.2)
    rw [hθ, mul_assoc])

end Skew

/-! ### Free groups -/

/-- A cocycle of a free group may have any values on the generators. -/
theorem exists_cocycle_free {S V Λ : Type*} [MulAction (FreeGroup S) V] [Group Λ] (f : S → V → Λ) :
    ∃ σ : V → FreeGroup S → Λ, IsCocycleOn σ ∧ ∀ v s, σ v (FreeGroup.of s) = f s v := by
  let π : FreeGroup S →* Equiv.Perm (V × Λ) :=
    FreeGroup.lift fun s => skewPerm (FreeGroup.of s) (f s)
  have hof : ∀ s, π (FreeGroup.of s) = skewPerm (FreeGroup.of s) (f s) := fun s =>
    FreeGroup.lift_apply_of
  have hπ : ∀ g, IsSkew g (π g) := by
    intro g
    induction g using FreeGroup.induction_on with
    | one =>
      rw [map_one]
      exact isSkew_one
    | of s =>
      rw [hof]
      exact isSkew_skewPerm _ _
    | inv_of s ih =>
      rw [map_inv]
      exact ih.inv
    | mul x y hx hy =>
      rw [map_mul]
      exact hx.mul hy
  refine ⟨_, isCocycleOn_of_skew hπ, fun v s => ?_⟩
  rw [hof]
  exact mul_one _

/-! ### Amalgamated products -/

/-- Cocycles of the factors that agree on the base extend to the pushout. -/
theorem exists_cocycle_pushout {ι : Type*} {K : ι → Type*} [∀ i, Group (K i)] {H : Type*} [Group H]
    {φ : ∀ i, H →* K i} {V Λ : Type*} [MulAction (PushoutI φ) V] [Group Λ]
    (σ : ∀ i, V → K i → Λ)
    (hσ : ∀ i v g h, σ i v (g * h) = σ i (PushoutI.of (φ := φ) i h • v) g * σ i v h)
    (τ : V → H → Λ) (hτ : ∀ i v y, σ i v (φ i y) = τ v y)
    (hτ' : ∀ v g h, τ v (g * h) = τ (PushoutI.base φ h • v) g * τ v h) :
    ∃ ρ : V → PushoutI φ → Λ, IsCocycleOn ρ ∧ ∀ i v g, ρ v (PushoutI.of i g) = σ i v g := by
  -- the actions of the factors and of the base
  let a : ∀ i, MulAction (K i) V := fun i => MulAction.compHom V (PushoutI.of (φ := φ) i)
  let b : MulAction H V := MulAction.compHom V (PushoutI.base φ)
  let f : ∀ i, K i →* Equiv.Perm (V × Λ) := fun i =>
    @skewHom (K i) V Λ _ (a i) _ (σ i) (hσ i)
  let k : H →* Equiv.Perm (V × Λ) := @skewHom H V Λ _ b _ τ hτ'
  have hf : ∀ i g q, f i g q = (PushoutI.of (φ := φ) i g • q.1, σ i q.1 g * q.2) := fun _ _ _ => rfl
  have hk : ∀ y q, k y q = (PushoutI.base φ y • q.1, τ q.1 y * q.2) := fun _ _ => rfl
  have hfk : ∀ i, (f i).comp (φ i) = k := by
    intro i
    refine MonoidHom.ext fun y => Equiv.ext fun q => ?_
    rw [MonoidHom.comp_apply, hf, hk, hτ, PushoutI.of_apply_eq_base]
  let π : PushoutI φ →* Equiv.Perm (V × Λ) := PushoutI.lift f k hfk
  have hof : ∀ i g, π (PushoutI.of i g) = f i g := fun i g => PushoutI.lift_of f k hfk g
  have hbase : ∀ y, π (PushoutI.base φ y) = k y := fun y => PushoutI.lift_base f k hfk y
  have hπ : ∀ g, IsSkew g (π g) := by
    intro g
    induction g using PushoutI.induction_on with
    | of i g =>
      intro v l
      rw [hof, hf, hf]
      change (_, σ i v g * l) = (_, σ i v g * 1 * l)
      rw [mul_one]
    | base y =>
      intro v l
      rw [hbase, hk, hk]
      change (_, τ v y * l) = (_, τ v y * 1 * l)
      rw [mul_one]
    | mul x y hx hy =>
      rw [map_mul]
      exact hx.mul hy
  refine ⟨_, isCocycleOn_of_skew hπ, fun i v g => ?_⟩
  change (π (PushoutI.of i g) (v, 1)).2 = σ i v g
  rw [hof, hf]
  exact mul_one _

end TreeableNotStronglyTreeable
