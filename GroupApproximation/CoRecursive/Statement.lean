import Mathlib.Computability.PartrecCode
import Mathlib.Computability.RE
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.Index

/-!
# Groups given by a program for the words that are not `1`: the question

E. Rauzy, *Remarks and problems about algorithmic descriptions of groups*, arXiv:2111.01190v2 (June 2024), Problem 40
(Rice-Shapiro for co-recursive presentations): "Is it true that if P is a property of marked groups that is
semi-decidable from co-recursive presentations, then there exists a computable sequence (A_n) of finite sets of
relations, such that a marked group (G, S) satisfies P if and only if there exists n so that no relation of A_n
holds in (G, S)?"

This is `Problem40` below.  The answer is no: `not_problem40` in the file `Main`.

*What is said about it elsewhere.*  Rauzy's thesis (*Perspectives on an effective theory of groups*, 2022, page 47):
"We leave it to the reader to state and prove an equivalent of the Rice-Shapiro Theorem for co-recursively presented
groups."  It does not say how this should read.  The paper, version 2, page 11: "we leave as an open problem the
Rice-Shapiro Theorem for co-recursive presentation".  We found no earlier answer to Problem 40.  We have not seen the
version of the paper that appeared in a journal (Int. J. Algebra Comput. 35 (2025), no. 7, 1019-1053,
doi 10.1142/S0218196725500328).

## The definitions of the paper and their form here

* A group marked by `k` elements, up to isomorphism, is a normal subgroup `N` of the free group on `k` letters: the
  words that are `1` (section 2.1 and Definition 21 of the paper).  Here `k` is fixed first.  A property of groups
  marked by three elements is also a property of all marked groups, false for other `k`; so the counterexample with
  `k = 3` answers the question for all `k` together as well.
* A co-recursive presentation is a program whose domain consists of the words that are not `1` (Definitions 20 and 21,
  with `W_i = dom φ_i`).  Programs are Mathlib's `Nat.Partrec.Code`; words are coded by numbers with `Encodable.encode`.
* A property is semi-decidable if an algorithm, given a name of a point, stops exactly if the point has the property
  (section 3.2).  Nothing is asked for programs that are not names.  This is Mathlib's `REPred`.

## Only groups that have a program

Semi-decidability says nothing about a group without a co-recursive presentation.  In the paper a semi-decidable set is
a subset of a numbered set, all points of which have a name, so `Problem40` speaks of the groups that have a program.
If the sequence `A` were asked to work for all marked groups, the answer would be "no" for a reason without interest:
take the property "there is no co-recursive presentation", confirmed by the machine that never stops.  A sequence that
works for all marked groups works for those with a program, so `not_problem40` refutes this reading too.
-/

namespace GroupApproximation.CoRecursive

open Nat.Partrec Encodable

/-- The program `c` is a co-recursive presentation of the marked group `FreeGroup (Fin k) ⧸ N`, where `N` is a normal
subgroup: among the numbers that code words, it stops exactly on the words that are not `1`.  (Nothing is asked for
numbers that code no word.  Normality is a separate hypothesis wherever this is used.) -/
def IsCoRecursivePresentation {k : ℕ} (c : Code) (N : Subgroup (FreeGroup (Fin k))) : Prop :=
  ∀ w : List (Fin k × Bool), (c.eval (encode w)).Dom ↔ FreeGroup.mk w ∉ N

/-- The property `P` of groups marked by `k` elements is semi-decidable from co-recursive presentations. -/
def SemidecidableFromCoRP {k : ℕ} (P : Subgroup (FreeGroup (Fin k)) → Prop) : Prop :=
  ∃ Q : Code → Prop, REPred Q ∧
    ∀ (c : Code) (N : Subgroup (FreeGroup (Fin k))), N.Normal → IsCoRecursivePresentation c N → (Q c ↔ P N)

/-- **Rauzy's Problem 40**, with "marked group" read as "marked group that has a co-recursive presentation". -/
def Problem40 : Prop :=
  ∀ (k : ℕ) (P : Subgroup (FreeGroup (Fin k)) → Prop), SemidecidableFromCoRP P →
    ∃ A : ℕ → List (List (Fin k × Bool)), Computable A ∧
      ∀ N : Subgroup (FreeGroup (Fin k)), N.Normal → (∃ c, IsCoRecursivePresentation c N) →
        (P N ↔ ∃ n, ∀ w ∈ A n, FreeGroup.mk w ∉ N)

/-- A semi-decidable set is the domain of a program. -/
theorem exists_code_of_rePred {α : Type*} [Primcodable α] {p : α → Prop} (hp : REPred p) :
    ∃ c : Code, ∀ a, (c.eval (encode a)).Dom ↔ p a := by
  obtain ⟨c, hc⟩ := Code.exists_code.1 hp
  refine ⟨c, fun a => ?_⟩
  have h : c.eval (encode a) = (Part.assert (p a) fun _ => Part.some ()).map encode := by
    rw [hc]
    simp only [encodek, Part.coe_some, Part.bind_some]
  rw [h]
  constructor
  · rintro ⟨h1, _⟩
    exact h1
  · exact fun h1 => ⟨h1, trivial⟩

/-- **Every finite marked group has a co-recursive presentation**: multiply the letters of the word one after the
other in the finite group. -/
theorem exists_isCoRecursivePresentation {k : ℕ} (N : Subgroup (FreeGroup (Fin k))) (hN : N.Normal)
    (hf : N.FiniteIndex) : ∃ c : Code, IsCoRecursivePresentation c N := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (FreeGroup (Fin k) ⧸ N)
  obtain ⟨g, hg⟩ : ∃ g : Fin k × Bool → FreeGroup (Fin k) ⧸ N, ∀ l, g l = (FreeGroup.mk [l] : FreeGroup (Fin k)) :=
    ⟨_, fun _ => rfl⟩
  have hrun : ∀ (w : List (Fin k × Bool)) (a : FreeGroup (Fin k) ⧸ N),
      w.foldl (fun i l => e (e.symm i * g l)) (e a) = e (a * (FreeGroup.mk w : FreeGroup (Fin k))) := by
    intro w
    induction w with
    | nil =>
      intro a
      rw [List.foldl_nil]
      exact congrArg e (mul_one a).symm
    | cons l w ih =>
      intro a
      have h : ((FreeGroup.mk (l :: w) : FreeGroup (Fin k)) : FreeGroup (Fin k) ⧸ N)
          = g l * (FreeGroup.mk w : FreeGroup (Fin k)) := by
        rw [hg]
        rfl
      simp only [List.foldl_cons, Equiv.symm_apply_apply]
      rw [ih, h, mul_assoc]
  have hp : Primrec fun w : List (Fin k × Bool) => w.foldl (fun i l => e (e.symm i * g l)) (e 1) :=
    Primrec.list_foldl Primrec.id (Primrec.const (e 1))
      ((Primrec.dom_finite fun q : Fin n × (Fin k × Bool) => e (e.symm q.1 * g q.2)).comp Primrec.snd).to₂
  have hq : PrimrecPred fun w : List (Fin k × Bool) => FreeGroup.mk w ∉ N := by
    refine (PrimrecPred.not (Primrec.eq.comp hp (Primrec.const (e 1)))).of_eq fun w => ?_
    simp only [hrun, one_mul, e.injective.eq_iff, QuotientGroup.eq_one_iff]
  obtain ⟨i, hi⟩ := hq
  exact exists_code_of_rePred (ComputablePred.to_re ⟨i, hi.to_comp⟩)

end GroupApproximation.CoRecursive
