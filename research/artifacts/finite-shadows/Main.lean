import GroupApproximation.FiniteShadows.Matrices
import GroupApproximation.FiniteShadows.Overgroup
import GroupApproximation.FiniteShadows.Tables

/-!
# Integer matrices whose finite shadows no program can compute

A *shadow* of a finite list of group elements is a choice of elements of a finite group to which the
list can be sent by a homomorphism on the group that it generates (`IsShadow` in `Statement.lean`).
There is a finite list of matrices in `SL(4, ℤ)`, inside a copy of `F₂ × F₂`, for which no program
decides which choices are shadows.  This holds if the finite group is given by permutations, and
also if it is given by its multiplication table.

**State of these files.**  They were compiled in a test tree with the missing file
Sofic/SoficInvisible.lean put back; cannot be built from main at the moment.  These files belong in
GroupApproximation/FiniteShadows/ and move there, with their root imports, when they can be built
from main.

**The printed questions.**  `exists_list_in_SL4` answers Problem 6 of Dong and Rauzy
(arXiv:2609.15378v1).  `exists_list_in_F2_times_F2` answers Problem 19 of Rauzy
(arXiv:2002.02541v2), together with the standard fact that `F₂ × F₂` is finitely presented and
residually finite; this fact is not proved in these files.  The group `F₂ × F₂` is explicit, but of
the list only the existence is proved.

**What the page says and these theorems do not.**  The page puts `F₂ × F₂` into
`SL(2, ℤ) × SL(2, ℤ)`, in two diagonal blocks.  `Matrices.embed` is built in this way, but the
statement of `exists_list_in_SL4` only says that there is an injective homomorphism from `F₂ × F₂`
to `SL(4, ℤ)`.  The page also says that finite solvable groups of derived length at most three are
enough; that is not proved here.

**The proof** is shorter than the one in `notes/finite-shadows/shadows.pdf` as of 16 December 2026:
it uses one copy of the group and a stable letter where the note glues two copies.  Both use
Higman's embedding theorem.

The proof, in the order of the files:

* `Shadow.lean`: shadows and relations, and what happens to them under injective homomorphisms;
* `Marking.lean`: from a group `S = ⟨a, b, c | c commutes with bᵗ a b⁻ᵗ for t in T⟩` inside a
  finitely presented group, a finite list in `F₂ × F₂` whose shadows see `T`;
* `Overgroup.lean`: for a set `T` that a program can list, such a finitely presented group exists,
  by Higman's embedding theorem;
* `Cards.lean`: finite groups that ask one question about `T`;
* `Program.lean`: the choice of `T` for the halting problem, and the reduction;
* `Tables.lean`: multiplication tables in place of permutations;
* `Matrices.lean`: `F₂ × F₂` in `SL(4, ℤ)`.
-/

namespace GroupApproximation
namespace FiniteShadows

/-- A finite list in `F₂ × F₂` whose finite shadows no program can compute. -/
theorem exists_list_in_F2_times_F2 :
    ∃ (r : ℕ) (g : Fin r → FreeGroup (Fin 2) × FreeGroup (Fin 2)),
      ¬ DecidableByPermutations g ∧ ¬ DecidableByTables g := by
  obtain ⟨W, _, _, i, hi⟩ := exists_overgroup Program.rePred_haltSet
  exact Tables.exists_undecidable i hi

/-- **Integer matrices whose finite shadows no program can compute.**  There is a finite list of
integer matrices of size four and determinant one for which no program decides which choices in
finite groups are shadows.  The matrices lie in a copy of `F₂ × F₂`. -/
theorem exists_list_in_SL4 :
    ∃ (r : ℕ) (A : Fin r → Matrix.SpecialLinearGroup (Fin 4) ℤ),
      (∃ φ : FreeGroup (Fin 2) × FreeGroup (Fin 2) →* Matrix.SpecialLinearGroup (Fin 4) ℤ,
        Function.Injective φ ∧ ∀ i, A i ∈ φ.range) ∧
      ¬ DecidableByPermutations A ∧ ¬ DecidableByTables A := by
  obtain ⟨r, g, h1, h2⟩ := exists_list_in_F2_times_F2
  refine ⟨r, fun i ↦ Matrices.embed (g i),
    ⟨Matrices.embed, Matrices.embed_injective, fun i ↦ ⟨g i, rfl⟩⟩, ?_, ?_⟩
  · rintro ⟨f, hf, hfd⟩
    exact h1 ⟨f, hf, fun N d ↦ (hfd N d).trans (isShadow_map _ Matrices.embed_injective)⟩
  · rintro ⟨f, hf, hfd⟩
    exact h2 ⟨f, hf, fun n _ d hd ↦
      (hfd n d hd).trans (isShadow_map _ Matrices.embed_injective)⟩

/-- Two choices of permutations with the same value tables are shadows together. -/
theorem isShadow_of_permCode_eq {G : Type} [Group G] {r N N' : ℕ} {g : Fin r → G}
    {d : Fin r → Equiv.Perm (Fin N)} {d' : Fin r → Equiv.Perm (Fin N')}
    (h : permCode d' = permCode d) (hs : IsShadow g d') : IsShadow g d := by
  have h1 := List.ofFn_injective h
  rcases r.eq_zero_or_pos with rfl | hr
  · exact ⟨1, fun i ↦ i.elim0⟩
  · have h2 : N' = N := by
      have h3 := congrArg List.length (congrFun h1 ⟨0, hr⟩)
      simpa using h3
    subst h2
    have h4 : d' = d := funext fun i ↦ Equiv.ext fun x ↦
      Fin.ext (congrFun (List.ofFn_injective (congrFun h1 i)) x)
    exact h4 ▸ hs

/-- The same for permutations, with Mathlib's word for a decidable set of inputs.  Here the answer
must also be right, namely "no", on inputs that are not value tables of permutations. -/
theorem exists_list_in_SL4_not_computablePred :
    ∃ (r : ℕ) (A : Fin r → Matrix.SpecialLinearGroup (Fin 4) ℤ),
      ¬ ComputablePred fun c : List (List ℕ) ↦
        ∃ (N : ℕ) (d : Fin r → Equiv.Perm (Fin N)), permCode d = c ∧ IsShadow A d := by
  obtain ⟨r, A, -, h1, -⟩ := exists_list_in_SL4
  refine ⟨r, A, fun h ↦ h1 ?_⟩
  obtain ⟨f, hf, hfe⟩ := ComputablePred.computable_iff.mp h
  refine ⟨f, hf, fun N d ↦ ?_⟩
  have h2 : (∃ (N' : ℕ) (d' : Fin r → Equiv.Perm (Fin N')),
      permCode d' = permCode d ∧ IsShadow A d') = (f (permCode d) = true) :=
    congrFun hfe (permCode d)
  refine (iff_of_eq h2.symm).trans ⟨?_, fun hs ↦ ⟨N, d, rfl, hs⟩⟩
  rintro ⟨N', d', hc, hs⟩
  exact isShadow_of_permCode_eq hc hs

end FiniteShadows
end GroupApproximation
