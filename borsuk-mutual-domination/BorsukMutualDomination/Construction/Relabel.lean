/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import BorsukMutualDomination.Construction.Complex

/-!
# More spheres on the complex of a presentation

An empty relator gives a sphere.  `P.withSpheres κ` is the presentation `P` with an empty relator
for every element of `κ`.  Only the number of elements of `κ` matters (`PC.relabelEquiv`).
-/

@[expose] public section

set_option autoImplicit false

namespace BorsukMutualDomination.Construction

open ContinuousMap

namespace PC

variable {S R κ κ' κ'' : Type} (rel : R → List (S × Bool))

/-- The words `rel` and an empty word for every element of `κ`. -/
def sph (κ : Type) : R ⊕ κ → List (S × Bool) := Sum.elim rel fun _ ↦ []

/-- The discs of `PC (sph rel κ)`, with the spheres renamed by `f`. -/
noncomputable def relabelDisc (f : κ → κ') : ∀ r : R ⊕ κ,
    Path (wordPath (loop (sph rel κ')) (sph rel κ r)) (Path.refl (pt (sph rel κ')))
  | Sum.inl r => disc (sph rel κ') (Sum.inl r)
  | Sum.inr k => disc (sph rel κ') (Sum.inr (f k))

/-- The map that renames the spheres. -/
noncomputable def relabel (f : κ → κ') : C(PC (sph rel κ), PC (sph rel κ')) :=
  out (loop (sph rel κ')) (relabelDisc rel f)

theorem relabel_comp (f : κ → κ') (f' : κ' → κ'') :
    (relabel rel f').comp (relabel rel f) = relabel rel (f' ∘ f) := by
  refine hom_ext rfl (fun _ _ ↦ rfl) ?_
  rintro (_ | _) _ _
  · rfl
  · rfl

theorem relabel_id : relabel rel (id : κ → κ) = .id (PC (sph rel κ)) := by
  refine hom_ext rfl (fun _ _ ↦ rfl) ?_
  rintro (_ | _) _ _
  · rfl
  · rfl

theorem homotopic_of_eq {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f g : C(X, Y)}
    (h : f = g) : f.Homotopic g := by
  subst h
  exact Homotopic.refl f

/-- Only the number of spheres matters. -/
noncomputable def relabelEquiv (e : κ ≃ κ') : PC (sph rel κ) ≃ₕ PC (sph rel κ') where
  toFun := relabel rel e
  invFun := relabel rel e.symm
  left_inv := homotopic_of_eq (by rw [relabel_comp, Equiv.symm_comp_self, relabel_id])
  right_inv := homotopic_of_eq (by rw [relabel_comp, Equiv.self_comp_symm, relabel_id])

end PC

/-- The presentation with an empty relator, that is a sphere, for every element of `κ`. -/
def PresData.withSpheres (P : PresData) (κ : Type) [Fintype κ] : PresData where
  S := P.S
  R := P.R ⊕ κ
  rel := PC.sph P.rel κ

end BorsukMutualDomination.Construction
