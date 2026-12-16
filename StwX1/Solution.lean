/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StwX1.Defs
public import StwX1.Model
public import StwX1.Permutation
public import StwX1.Quasidiagonal

/-!
# An amenable trace that is not quasidiagonal

`StwX1/Model.lean` contains a countable group of permutations with almost invariant finite windows.
By `exists_algebra` the closed algebra that it generates on `ℓ²` carries an amenable trace `τ` that
vanishes on every group element without fixed points. If `τ` were quasidiagonal, `trace_eq_one`
would give the value `1` at the commutator of `opX` and `opT⁻¹ * opH 3 * opT`. That commutator has no
fixed points.
-/

@[expose] public section

set_option autoImplicit false

namespace StwX1

open scoped commutatorElement

/-- The generators `opH i` as elements of the group. -/
noncomputable def elH (i : Fin 4) : modelGroup := ⟨opH i, opH_mem i⟩

/-- The generator `opT` as an element of the group. -/
noncomputable def elT : modelGroup := ⟨opT, opT_mem⟩

/-- The generator `opX` as an element of the group. -/
noncomputable def elX : modelGroup := ⟨opX, opX_mem⟩

/-- The element that `opT` conjugates to `opH 3`. -/
noncomputable def elG : modelGroup := elT⁻¹ * elH 3 * elT

theorem elH_pow (i : Fin 4) : elH i ^ 11 = 1 := Subtype.ext (opH_pow i)

theorem elH_central (i j : Fin 4) : CentralPair (elH i) (elH j) :=
  ⟨Subtype.ext (opH_central i j).1, Subtype.ext (opH_central i j).2⟩

theorem elT_conj_mem (i : Fin 4) :
    elT * elH i * elT⁻¹ ∈ Subgroup.closure (Set.range elH) := by
  have hmem : ∀ j, elH j ∈ Subgroup.closure (Set.range elH) := fun j =>
    Subgroup.subset_closure ⟨j, rfl⟩
  by_cases hi : i = 3
  · have h1 : elT * elH 3 * elT⁻¹ = ⁅elH 2, ⁅elH 0, ⁅elH 1, elH 3⁆⁆⁆ := Subtype.ext opT_conj_three
    rw [hi, h1]
    exact bracket_mem (hmem 2) (bracket_mem (hmem 0) (bracket_mem (hmem 1) (hmem 3)))
  · have h1 : elT * elH i * elT⁻¹ = elH i := Subtype.ext (opT_conj i hi)
    rw [h1]
    exact hmem i

/-- **Problem X(1) has a negative answer.** Some separable unital C⋆-algebra carries a tracial
state that is amenable and not quasidiagonal. -/
theorem exists_separable_amenable_not_quasidiagonal :
    ∃ (A : Type) (_ : CStarAlgebra A), TopologicalSpace.SeparableSpace A ∧
      ∃ τ : TracialState A, IsAmenableTrace τ ∧ ¬ IsQuasidiagonalTrace τ := by := by
  obtain ⟨A, hA, τ, U, hsep, hτ, hU, h0⟩ := exists_algebra modelGroup modelWindow
    modelWindow_nonempty (fun _ hσ => almostInvariant_of_mem hσ)
  refine ⟨A, hA, hsep, τ, hτ, ?_⟩
  rintro ⟨M⟩
  have h1 : τ.toLinearMap (U (elX⁻¹ * (elG * elX * elG⁻¹))) = 1 :=
    trace_eq_one M U hU (p := 11) (m := 4) (by norm_num) (by norm_num) elH elH_pow
      (fun i j => (elH_central i j).1) (fun i j => (elH_central i j).2) elT
      elG elX elT_conj_mem
      (by
        have h2 : elT * elG * elT⁻¹ = elH 3 := by
          rw [elG]
          group
        rw [h2]
        exact Subgroup.subset_closure ⟨3, rfl⟩)
      (fun i => Subtype.ext (opH_commute_opX i))
  have h2 : τ.toLinearMap (U (elX⁻¹ * (elG * elX * elG⁻¹))) = 0 := h0 _ no_fixed
  exact one_ne_zero (h1.symm.trans h2)

/-- **The universal statement fails already in the separable unital case**, and hence so does the
printed one: not every amenable tracial state on a separable unital C⋆-algebra is quasidiagonal. -/
theorem not_every_amenable_trace_quasidiagonal :
    ¬ ∀ (A : Type) [CStarAlgebra A] [TopologicalSpace.SeparableSpace A] (τ : TracialState A),
      IsAmenableTrace τ → IsQuasidiagonalTrace τ := by
  intro h
  obtain ⟨A, hA, hsep, τ, hτ, hq⟩ := exists_separable_amenable_not_quasidiagonal
  exact hq (@h A hA hsep τ hτ)

end StwX1
