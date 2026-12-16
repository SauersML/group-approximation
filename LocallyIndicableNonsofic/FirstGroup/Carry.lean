/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LocallyIndicableNonsofic.Orders.Letters
public import Mathlib

/-!
# A swap and a carrier for the tower group

Let `W = Tower ρ` for a tame group `Q` (that is, left-orderable and locally indicable), and let `o` be a room.  Then `W × W`
lies in a tame group with two more
elements (`exists_swap_carry`):

* `σ` exchanges the two factors, `σ (a, b) σ⁻¹ = (b, a)`;
* `p` carries the second factor to the room `o` of the first factor, and it commutes with everything that the first factor does in
  the other rooms: `p (base m', m o) p⁻¹ = (base m, 1)` for each family `m`, where `m'` is `m` with `1` in the room `o`.

Both are letters of HNN extensions.  For `p` the edge groups are relatively tame in `W × W`, since they are kernels of
homomorphisms to tame groups, or kernels in such kernels.
-/

@[expose] public section

namespace LocallyIndicableNonsofic.FirstGroup

open Orders Orders.Tower

variable {X Q : Type} [Group Q] {ρ : Q →* Equiv.Perm X}

section edges

variable [DecidableEq X] (ρ) (o : X)

/-- The first edge group: the room `o` is free, and what would be done there is done by the second factor. -/
def outside : (X → Tower ρ) →* Tower ρ × Tower ρ where
  toFun m := (base (Function.update m o 1), m o)
  map_one' := by
    rw [show Function.update (1 : X → Tower ρ) o 1 = 1 from Function.update_eq_self o 1, map_one]; rfl
  map_mul' m m' := by
    refine Prod.ext ?_ rfl
    show base _ = base _ * base _
    rw [← map_mul, ← Function.update_mul, mul_one]

/-- The second edge group. -/
def inside : (X → Tower ρ) →* Tower ρ × Tower ρ := (MonoidHom.inl _ _).comp base

theorem outside_injective : Function.Injective (outside ρ o) := by
  intro m m' h
  have h1 : Function.update m o 1 = Function.update m' o 1 := base_injective (congrArg Prod.fst h)
  have h2 : m o = m' o := congrArg Prod.snd h
  funext x
  by_cases hx : x = o
  · rw [hx, h2]
  · have h3 := congrFun h1 x
    rwa [Function.update_of_ne hx, Function.update_of_ne hx] at h3

omit [DecidableEq X] in
theorem inside_injective : Function.Injective (inside ρ) := fun _ _ h => base_injective (congrArg Prod.fst h)

variable {ρ}

omit [DecidableEq X] in
theorem relTame_inside (h : Tame Q) : RelTame (inside ρ).range := by
  have h1 := relTame_ker (h.prod (tame_tower (ρ := ρ) h)) ((head : Tower ρ →* Q).prodMap (MonoidHom.id (Tower ρ)))
  have h2 : (inside ρ).range = ((head : Tower ρ →* Q).prodMap (MonoidHom.id (Tower ρ))).ker := by
    ext ⟨a, b⟩
    constructor
    · rintro ⟨m, hm⟩
      rw [← hm]; rfl
    · intro hab
      have ha : a ∈ (base : (X → Tower ρ) →* Tower ρ).range := mem_range_base.2 (congrArg Prod.fst hab)
      obtain ⟨m, rfl⟩ := ha
      have hb : b = 1 := congrArg Prod.snd hab
      exact ⟨m, Prod.ext rfl hb.symm⟩
  rwa [h2]

theorem relTame_outside (h : Tame Q) : RelTame (outside ρ o).range := by
  -- first the elements whose first factor does not move the rooms, then among them those that do nothing in the room `o`
  let s : (X → Tower ρ) × Tower ρ →* Tower ρ × Tower ρ := base.prodMap (MonoidHom.id (Tower ρ))
  have hs : Function.Injective s := fun a b hab =>
    Prod.ext (base_injective (congrArg Prod.fst hab)) (show (s a).2 = (s b).2 from congrArg Prod.snd hab)
  have h1 : RelTame s.range := by
    have h2 := relTame_ker h ((head : Tower ρ →* Q).comp (MonoidHom.fst (Tower ρ) (Tower ρ)))
    have h3 : s.range = ((head : Tower ρ →* Q).comp (MonoidHom.fst (Tower ρ) (Tower ρ))).ker := by
      ext ⟨a, b⟩
      constructor
      · rintro ⟨m, hm⟩
        rw [← hm]; rfl
      · intro hab
        have ha : a ∈ (base : (X → Tower ρ) →* Tower ρ).range := mem_range_base.2 hab
        obtain ⟨m, rfl⟩ := ha
        exact ⟨(m, b), rfl⟩
    rwa [h3]
  let e : (X → Tower ρ) × Tower ρ →* Tower ρ := (Pi.evalMonoidHom (fun _ => Tower ρ) o).comp (MonoidHom.fst _ _)
  have h2 := (relTame_ker (tame_tower (ρ := ρ) h) e).map hs h1
  have h3 : (outside ρ o).range = e.ker.map s := by
    ext x
    constructor
    · rintro ⟨m, rfl⟩
      exact ⟨(Function.update m o 1, m o), Function.update_self o 1 m, rfl⟩
    · rintro ⟨⟨m, b⟩, hm, rfl⟩
      have hm' : m o = 1 := hm
      refine ⟨Function.update m o b, Prod.ext ?_ (show Function.update m o b o = b from Function.update_self o b m)⟩
      show base (Function.update (Function.update m o b) o 1) = base m
      rw [Function.update_idem, ← hm', Function.update_eq_self]
  rwa [h3]

end edges

/-- **A swap and a carrier.** -/
theorem exists_swap_carry [DecidableEq X] (h : Tame Q) (o : X) :
    ∃ (L : Type) (_ : Group L) (f : Tower ρ × Tower ρ →* L) (σ p : L), Function.Injective f ∧ Tame L ∧
      (∀ a b, σ * f (a, b) * σ⁻¹ = f (b, a)) ∧
      ∀ m : X → Tower ρ, p * f (base (Function.update m o 1), m o) * p⁻¹ = f (base m, 1) := by
  have hW := tame_tower (ρ := ρ) h
  have hc : RelTame (MulEquiv.prodComm : Tower ρ × Tower ρ ≃* Tower ρ × Tower ρ).toMonoidHom.range := by
    rw [MonoidHom.range_eq_top.2 (MulEquiv.surjective _)]; exact relTame_top
  have hi : RelTame (MonoidHom.id (Tower ρ × Tower ρ)).range := by
    rw [MonoidHom.range_eq_top.2 Function.surjective_id]; exact relTame_top
  obtain ⟨L, _, f, σ, hf, hL, hfr, hσ⟩ := exists_letter (hW.prod hW) Function.injective_id
    (MulEquiv.injective (MulEquiv.prodComm : Tower ρ × Tower ρ ≃* Tower ρ × Tower ρ)) hi hc
  have r1 : RelTame (f.comp (outside ρ o)).range := by
    rw [MonoidHom.range_comp]; exact (relTame_outside o h).map hf hfr
  have r2 : RelTame (f.comp (inside ρ)).range := by
    rw [MonoidHom.range_comp]; exact (relTame_inside h).map hf hfr
  obtain ⟨L', _, f', p, hf', hL', _, hp⟩ := exists_letter hL (i := f.comp (outside ρ o)) (j := f.comp (inside ρ))
    (hf.comp (outside_injective ρ o)) (hf.comp (inside_injective ρ)) r1 r2
  refine ⟨L', inferInstance, f'.comp f, f' σ, p, hf'.comp hf, hL', fun a b => ?_, hp⟩
  have h1 := congrArg f' (hσ (a, b))
  rw [map_mul, map_mul, map_inv] at h1
  exact h1

end LocallyIndicableNonsofic.FirstGroup
