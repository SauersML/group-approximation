/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import ComputableFiniteQuotients.Solution
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.Perm.Basic

/-!
# Tests of the definitions

Each definition of the shared block is tried on objects where the answer is
known, one where it holds and one where it fails. Nothing here is part of the
compared statement.
-/

set_option autoImplicit false

namespace ComputableFiniteQuotients
namespace ModelTests

/-! ## `Extends` -/

/-- The identity extends the choice `f = g`. -/
example {P : Type} [Group P] {r : ℕ} (g : Fin r → P) : Extends g g :=
  ⟨MonoidHom.id P, fun _ => rfl⟩

/-- The identity element cannot go to an exchange of two points. -/
example : ¬ Extends (fun _ : Fin 1 => (1 : FreeGroup (Fin 2)))
    (fun _ : Fin 1 => Equiv.swap (0 : Fin 2) 1) := by
  rintro ⟨φ, hφ⟩
  have h := hφ 0
  rw [map_one] at h
  have h0 := congrArg (fun e : Equiv.Perm (Fin 2) => e 0) h
  simp at h0

/-! ## Words and presentations -/

/-- The word `x` is a relator of `⟨x | x⟩`. -/
example : FreeGroup.of 0 ∈ relators [[((0 : Fin 1), true)]] :=
  ⟨[(0, true)], List.mem_singleton.mpr rfl, rfl⟩

/-- A presentation without relators has no relator. -/
example (w : FreeGroup (Fin 1)) : w ∉ relators ([] : List (List (Fin 1 × Bool))) := by
  rintro ⟨u, hu, _⟩
  exact absurd hu List.not_mem_nil

/-- The word `x₁ x₀⁻¹`. -/
example : wordCode [((1 : Fin 2), true), (0, false)] = [(1, true), (0, false)] := rfl

/-- The input for the element `x` of `⟨x | x x⟩`, the group with two elements. -/
example : presentationCode [[((0 : Fin 1), true), (0, true)]] (fun _ : Fin 1 => [(0, true)]) =
    (1, [[(0, true), (0, true)]], [[(0, true)]]) := rfl

/-! ## Tables -/

/-- The table of a group with one element, whatever its operation is called. -/
example (D : Group (Fin 1)) : tableCode D (fun _ : Fin 1 => 0) = ([[0]], [0]) := by
  have h : ∀ x : Fin 1, (x : ℕ) = 0 := fun x => by omega
  simp [tableCode, h]

/-! ## The three properties -/

/-- The empty family generates the trivial group, and every choice of no elements extends. -/
theorem extends_unit {F : Type} [Group F] (f : Fin 0 → F) :
    Extends (fun i : Fin 0 => (i.elim0 : Unit)) f :=
  ⟨1, fun i => i.elim0⟩

/-- The trivial group has computable finite quotients, for presentations. -/
example : ByPresentations (fun i : Fin 0 => (i.elim0 : Unit)) :=
  ⟨fun _ => Part.some true, (Computable.const true).partrec, fun _ _ _ _ =>
    ⟨true, Part.mem_some _, fun _ => extends_unit _, fun _ => rfl⟩⟩

/-- The same for tables. -/
example : ByTables (fun i : Fin 0 => (i.elim0 : Unit)) :=
  ⟨fun _ => Part.some true, (Computable.const true).partrec, fun _ _ _ =>
    ⟨true, Part.mem_some _, fun _ => extends_unit _, fun _ => rfl⟩⟩

/-- The same for marked tables. -/
example : ByMarkedTables (fun i : Fin 0 => (i.elim0 : Unit)) :=
  ⟨fun _ => Part.some true, (Computable.const true).partrec, fun _ _ _ _ =>
    ⟨true, Part.mem_some _, fun _ => extends_unit _, fun _ => rfl⟩⟩

/-- Every choice of values for a free basis extends. -/
theorem extends_free {F : Type} [Group F] {r : ℕ} (f : Fin r → F) :
    Extends (fun i : Fin r => FreeGroup.of i) f :=
  ⟨FreeGroup.lift f, fun _ => FreeGroup.lift_apply_of⟩

/-- A free group of finite rank has each of the three properties. -/
example (r : ℕ) : ByPresentations (fun i : Fin r => FreeGroup.of i) ∧
    ByTables (fun i : Fin r => FreeGroup.of i) ∧ ByMarkedTables (fun i : Fin r => FreeGroup.of i) :=
  ⟨⟨fun _ => Part.some true, (Computable.const true).partrec, fun _ _ _ _ =>
      ⟨true, Part.mem_some _, fun _ => extends_free _, fun _ => rfl⟩⟩,
    ⟨fun _ => Part.some true, (Computable.const true).partrec, fun _ _ _ =>
      ⟨true, Part.mem_some _, fun _ => extends_free _, fun _ => rfl⟩⟩,
    ⟨fun _ => Part.some true, (Computable.const true).partrec, fun _ _ _ _ =>
      ⟨true, Part.mem_some _, fun _ => extends_free _, fun _ => rfl⟩⟩⟩

/-- There is a finite list in `F₂ × F₂` for which each of the three properties fails. -/
example : ∃ (P : Subgroup (FreeGroup (Fin 2) × FreeGroup (Fin 2))) (r : ℕ) (g : Fin r → P),
    ¬ ByPresentations g ∧ ¬ ByTables g ∧ ¬ ByMarkedTables g := by
  obtain ⟨P, hP, h⟩ := exists_subgroup
  have : Group.FG P := (Group.fg_iff_subgroup_fg P).mpr hP
  obtain ⟨α, _, f, hf⟩ :=
    Group.fg_iff_exists_freeGroup_hom_surjective_finite.mp ‹Group.FG P›
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin α
  refine ⟨P, n, fun i => f (FreeGroup.of (e.symm i)), h n _ ?_⟩
  have h1 : f = FreeGroup.lift fun a => f (FreeGroup.of a) :=
    FreeGroup.ext_hom _ _ fun a => FreeGroup.lift_apply_of.symm
  have h2 : Set.range (fun i => f (FreeGroup.of (e.symm i))) =
      Set.range fun a => f (FreeGroup.of a) :=
    e.symm.surjective.range_comp fun a => f (FreeGroup.of a)
  rw [h2, ← FreeGroup.range_lift_eq_closure, ← h1]
  exact MonoidHom.range_eq_top.mpr hf

end ModelTests
end ComputableFiniteQuotients
