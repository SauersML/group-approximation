/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ContractingConjugacyProblem.Defs
public import Mathlib.Computability.RE
import Mathlib.Computability.Reduce
import Mathlib.Tactic.Common

/-!
# The conjugacy problem does not depend on the generators

Let two finite families `s` and `t` of permutations generate the same group. Every `s i` and every inverse of it is the
value of a word in the `t j`. If we replace the letters of a word by these words, the value stays the same, and this can
be computed. So if the conjugacy problem is solvable for `t`, it is solvable for `s`: `computablePred_of_closure_eq`.
-/

@[expose] public section

set_option autoImplicit false

open Equiv

namespace ContractingConjugacyProblem

variable {X : Type} {k m : ℕ}

theorem wordValue_append (s : Fin k → Perm (List X)) (v w : List (Fin k × Bool)) :
    wordValue s (v ++ w) = wordValue s v * wordValue s w := by
  show ((v ++ w).map _).prod = (v.map _).prod * (w.map _).prod
  rw [List.map_append, List.prod_append]

theorem wordValue_single (s : Fin k → Perm (List X)) (p : Fin k × Bool) :
    wordValue s [p] = if p.2 = true then s p.1 else (s p.1)⁻¹ := List.prod_singleton

theorem wordValue_single_mem (s : Fin k → Perm (List X)) (p : Fin k × Bool) :
    wordValue s [p] ∈ Subgroup.closure (Set.range s) := by
  have h : s p.1 ∈ Subgroup.closure (Set.range s) := Subgroup.subset_closure (Set.mem_range_self p.1)
  rw [wordValue_single]
  split_ifs
  · exact h
  · exact Subgroup.inv_mem _ h

/-- The inverse of the value of a word is the value of a word. -/
theorem exists_inverse (s : Fin k → Perm (List X)) :
    ∀ w : List (Fin k × Bool), ∃ v : List (Fin k × Bool), wordValue s v = (wordValue s w)⁻¹
  | [] => ⟨[], (inv_one (G := Perm (List X))).symm⟩
  | (i, e) :: w => by
    obtain ⟨v, hv⟩ := exists_inverse s w
    have h1 : wordValue s ((i, e) :: w) = wordValue s [(i, e)] * wordValue s w := wordValue_append s [(i, e)] w
    have h2 : wordValue s [(i, !e)] = (wordValue s [(i, e)])⁻¹ := by
      rw [wordValue_single, wordValue_single]
      cases e with
      | true => rfl
      | false => exact (inv_inv (s i)).symm
    exact ⟨v ++ [(i, !e)], by rw [wordValue_append, hv, h2, h1, mul_inv_rev]⟩

/-- Every element of the group is the value of a word in the generators. -/
theorem exists_word (s : Fin k → Perm (List X)) {g : Perm (List X)} (hg : g ∈ Subgroup.closure (Set.range s)) :
    ∃ w : List (Fin k × Bool), wordValue s w = g := by
  refine Subgroup.closure_induction (p := fun g _ => ∃ w : List (Fin k × Bool), wordValue s w = g) ?_ ?_ ?_ ?_ hg
  · rintro _ ⟨i, rfl⟩
    exact ⟨[(i, true)], (wordValue_single s (i, true)).trans (ite_eq_left rfl)⟩
  · exact ⟨[], rfl⟩
  · rintro _ _ _ _ ⟨v, rfl⟩ ⟨w, rfl⟩
    exact ⟨v ++ w, wordValue_append s v w⟩
  · rintro _ _ ⟨w, rfl⟩
    exact exists_inverse s w

/-- Replace every letter `p` of a word by the word `f p`. If the values of the letters stay the same, the value of the
word stays the same. -/
theorem wordValue_flatMap (s : Fin k → Perm (List X)) (t : Fin m → Perm (List X))
    (f : Fin k × Bool → List (Fin m × Bool)) (hf : ∀ p, wordValue t (f p) = wordValue s [p]) :
    ∀ w : List (Fin k × Bool), wordValue t (w.flatMap f) = wordValue s w
  | [] => rfl
  | p :: w => by
    have h1 : (p :: w).flatMap f = f p ++ w.flatMap f := rfl
    have h2 : wordValue s (p :: w) = wordValue s [p] * wordValue s w := wordValue_append s [p] w
    rw [h1, h2, wordValue_append, hf, wordValue_flatMap s t f hf w]

/-- **Change of generators.** If two finite families generate the same group and the conjugacy problem is solvable for
one of them, it is solvable for the other one. -/
theorem computablePred_of_closure_eq (s : Fin k → Perm (List X)) (t : Fin m → Perm (List X))
    (h : Subgroup.closure (Set.range t) = Subgroup.closure (Set.range s)) (ht : ComputablePred (ConjugateWords t)) :
    ComputablePred (ConjugateWords s) := by
  have hword : ∀ p : Fin k × Bool, ∃ v : List (Fin m × Bool), wordValue t v = wordValue s [p] := fun p =>
    exists_word t (by
      rw [h]
      exact wordValue_single_mem s p)
  choose f hf using hword
  have hcomp : Primrec fun w : List (Fin k × Bool) => w.flatMap f :=
    Primrec.list_flatMap (f := fun w : List (Fin k × Bool) => w) (g := fun _ p => f p) Primrec.id
      ((Primrec.dom_finite f).comp Primrec.snd).to₂
  refine ComputablePred.computable_of_manyOneReducible (q := ConjugateWords t)
    ⟨fun w => (w.1.flatMap f, w.2.flatMap f),
      ((hcomp.comp Primrec.fst).pair (hcomp.comp Primrec.snd)).to_comp, fun w => ?_⟩ ht
  show (∃ g ∈ Subgroup.closure (Set.range s), g * wordValue s w.1 * g⁻¹ = wordValue s w.2) ↔
    ∃ g ∈ Subgroup.closure (Set.range t),
      g * wordValue t (w.1.flatMap f) * g⁻¹ = wordValue t (w.2.flatMap f)
  rw [wordValue_flatMap s t f hf w.1, wordValue_flatMap s t f hf w.2, h]

end ContractingConjugacyProblem
