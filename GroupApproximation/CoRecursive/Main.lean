import GroupApproximation.CoRecursive.Lamps
import Mathlib.GroupTheory.FreeGroup.Reduce

/-!
# Rauzy's Problem 40 has the answer no

A group with named generators is given by a program that stops exactly on the words that are not `1` in it.  A machine
gets the program and stops exactly if the group has a certain property.  Is the property then given by a sequence of
finite sets of words, in the form "for some `n` no word of `A n` is `1`"?  No:

* `riceShapiro_coRecursive_fails_finite`: there is such a property, of groups with three named generators, that is not
  given by any sequence, computable or not, not even among the finite groups;
* `riceShapiro_coRecursive_fails`: the same among all groups that have a program;
* `not_problem40`: the question as printed (`Problem40` in the file `Statement`) has the answer no.

The special numbers follow an example of R. Friedberg (C. R. Acad. Sci. Paris 247 (1958), 852-854): a semi-decidable set
of sequences of zeros and ones that is not open.  We know it from Rauzy's thesis, Theorem 5.2.33, which follows
M. Hoyrup and C. Rojas; we have not read Friedberg's note.  Rauzy recalls it in section 6 of the paper for groups given
by an algorithm for the word problem.  See the file `Statement` for what else is known and what we have not seen.
-/

namespace GroupApproximation.CoRecursive

/-- **The rule fails already for finite groups.**  There is a property of groups marked by three elements that is
semi-decidable from co-recursive presentations and is not given by any sequence of finite sets of words, computable or
not, among the finite groups. -/
theorem riceShapiro_coRecursive_fails_finite :
    ∃ P : Subgroup (FreeGroup (Fin 3)) → Prop, SemidecidableFromCoRP P ∧
      ¬ ∃ A : ℕ → Finset (FreeGroup (Fin 3)), ∀ N : Subgroup (FreeGroup (Fin 3)), N.Normal → N.FiniteIndex →
        (P N ↔ ∃ n, ∀ w ∈ A n, w ∉ N) := by
  refine ⟨Rich, semidecidable_rich, ?_⟩
  rintro ⟨A, hA⟩
  obtain ⟨i, hi⟩ := (hA twoGroup inferInstance inferInstance).1 rich_twoGroup
  obtain ⟨n, hn, hs⟩ := exists_not_special (2 * (A i).sup fun g => g.toWord.length)
  refine hs (special_of_rich ((hA (lampGroup n) inferInstance inferInstance).2 ⟨i, fun g hg => ?_⟩))
  have h1 := hi g hg
  have h2 : g.toWord.length ≤ (A i).sup fun g => g.toWord.length := Finset.le_sup (f := fun g => g.toWord.length) hg
  rw [← FreeGroup.mk_toWord (x := g)] at h1 ⊢
  exact notMem_lampGroup ((Nat.mul_le_mul_left 2 h2).trans hn) h1

/-- The same among all marked groups that have a co-recursive presentation. -/
theorem riceShapiro_coRecursive_fails :
    ∃ P : Subgroup (FreeGroup (Fin 3)) → Prop, SemidecidableFromCoRP P ∧
      ¬ ∃ A : ℕ → Finset (FreeGroup (Fin 3)), ∀ N : Subgroup (FreeGroup (Fin 3)), N.Normal →
        (∃ c, IsCoRecursivePresentation c N) → (P N ↔ ∃ n, ∀ w ∈ A n, w ∉ N) := by
  obtain ⟨P, h1, h2⟩ := riceShapiro_coRecursive_fails_finite
  exact ⟨P, h1, fun ⟨A, hA⟩ => h2 ⟨A, fun N hN hf => hA N hN (exists_isCoRecursivePresentation N hN hf)⟩⟩

/-- **Rauzy's Problem 40 has the answer no.** -/
theorem not_problem40 : ¬ Problem40 := by
  intro h
  obtain ⟨P, hP, hno⟩ := riceShapiro_coRecursive_fails
  obtain ⟨A, _, hA⟩ := h 3 P hP
  refine hno ⟨fun n => ((A n).map FreeGroup.mk).toFinset, fun N hN hc => ?_⟩
  rw [hA N hN hc]
  simp only [List.mem_toFinset, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

end GroupApproximation.CoRecursive
