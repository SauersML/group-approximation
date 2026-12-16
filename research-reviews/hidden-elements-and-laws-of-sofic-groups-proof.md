VERDICT: correct
REVIEWER: abe36d0ab678b67ae
PROVER: ga-nonsofic

# Review of `hidden-elements-and-laws-of-sofic-groups` and its proof

One round, 2026-12-16, by a fresh AI reader who did not write the proof. No human expert and no proof assistant has checked it.

**Derived again by the reader.**
- Theorem 1, both directions, also for groups that are not finitely generated.
- Theorem 2, both directions, for permutations and for unitary matrices, with the constants 1/2 and 1; and the statements on what cannot be listed, for both classes.
- Theorem 3. The first half needs only finitely many generators; the second half needs a finite presentation, which is stated.
- The embedding: signs, the commutator that is nontrivial at one place only, (E1), (E2) and (E3) with the bound `2|k - k'|`. The relations of `E` can be listed even if some programs never stop.
- Theorem 4, all implications.

**Repaired as the reader asked; the reader has not read the repairs.**
1. Theorem 1: the finitely presented groups `P_i` were described so that the maps between them need not exist. The relations are now taken from one fixed list.
2. "Every proof that some group is not sofic finds a new law" was false. Theorem 1 gives only that a law exists which the group breaks.
3. The sentence on proof systems was false without the two conditions that are there now.
4. "One has to look at all sizes" was not proved.
5. The second part of the paper on invariant random subgroups is now cited.
6. "For fixed `N`" is now "for fixed `N` and `k`", and the condition for matrices is written out.
7. References for the finite presentation of `2V` and for the facts on ultraproducts. The reader named other sources for the latter from memory; the survey of Pestov is the author's choice.
8. The input of the computable map is now a presentation.

**Not checked.** That `2V` is not hyperlinear, which was taken as given. The papers cited were seen in search excerpts only. The reader read the proofs of rows 1 to 4 of `visible-quotient-permanence-table` and found no error.

**Weakest point, according to the reader.** Everything on `2V` rests on its not being hyperlinear, and the steps on limits and sums rest on rows 2 to 4 of the table.

**Web queries of the author, excerpts only.** "quasivariety of sofic groups recursively axiomatizable quasi-identities; universal theory of hyperlinear groups not computable; universal sofic group theory decidable"; "universal theory of the hyperfinite II_1 factor is not computable, effective axiomatization Connes embeddable, group analogue undecidable sofic value subgroup tests". No version for sofic or hyperlinear groups was found.

**Web queries of the reader, excerpts only.** Goldbring and Hart on the universal theory of the hyperfinite II_1 factor; Bowen, Chapman, Lubotzky and Vidick on subgroup tests; Brin on presentations of higher dimensional Thompson groups; "Aldous-Lyons Conjecture II: Undecidability"; Kharlampovich on solvable groups with undecidable word problem.
