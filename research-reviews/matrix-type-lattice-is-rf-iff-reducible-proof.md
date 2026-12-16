VERDICT: correct
REVIEWER: ga-trees-ref-4
PROVER: ga-trees

Files read in full: `matrix-type-lattice-is-rf-iff-reducible.md` (md5 e56ab695...) and its `-proof.md` (md5 fd1720fc...). The two inputs are reviewed in `rev-A.md` and `rev-D.md`.

## What I checked

**Hypotheses of the imported theorem.** The trees are regular of degree `2|V_i| >= 4`, so they are locally finite, have infinitely many ends and have no vertex of degree 1. `Gamma` is free and transitive on the vertices of `T_1 x T_2`, so it is
discrete and cocompact, and it embeds in `Aut(T_1) x Aut(T_2)`. All hypotheses of both items of `caprace-tree-lattice-reducibility-and-rf` hold.

**Irreducible implies not residually finite.**
- "Irreducible" is the negation of "one projection is discrete", so both projections are non-discrete.
- `L_1` is the subgroup that acts trivially on `T_2`, so it is the kernel of the projection to `Aut(T_2)`. The proof has the right factor. It is infinite by item 3 of the matrix-type node.
- Item 2 of the import (Proposition 4.17 of the source for `n = 2`) needs both projections non-discrete and one of them non-injective. That is what is supplied.

**Reducible implies residually finite.**
- The import gives `K_1 x K_2` of finite index, with `K_1 = {g : (g,1) in Gamma}`.
- If `(g,1)` fixes `t`, it fixes `(t,x)` for every `x`, so it is trivial by freeness. So `K_1` acts freely on `V(T_1)`.
- *Inversions.* `Gamma` preserves the directions of the edges of `T_1`, so no element inverts an edge.
- *Torsion.* No separate argument is needed. A group that acts on a tree freely on vertices and without inversions is free, so `K_1` has no torsion. The same holds for `K_2`.
- A product of two free groups is residually finite, and residual finiteness passes to groups that contain it with finite index. The ranks do not matter.

**Definitions.** The survey defines "reducible" for BMW groups by a finite-index product of two free groups of rank at least 1, and for general cocompact lattices by Theorem 4.9. It says that the two agree. The node uses the second one.

**Examples.** Theorem 1.5 of 2606.03616 (version 2) states irreducibility under the determinant condition, for data that satisfy the hypotheses of the matrix-type node. Proposition 4.6 of 1709.05949 states that the Bondarenko--D'Angeli--Rodaro lattice is
irreducible, and that lattice is of matrix type (checked in `rev-A.md`). The survey itself says, after Proposition 4.17, that this lattice is not residually finite. This agrees with the claim.

## Flaws, all small

1. The statement names `caprace-vast-matrix-type-bmw-irreducibility` for the examples, but the route does not list it under `requires`. The equivalence does not use it; only the sentence about examples does.
2. No reference is given for the irreducibility of the Bondarenko--D'Angeli--Rodaro lattice. It is Proposition 4.6 of 1709.05949, which is cited only in the matrix-type node.
3. "Theorem 1.5" is the number in version 2 of 2606.03616. The version is not given here.
4. The proof does not say where "every irreducible lattice of matrix type is sofic" comes from. It is item 2 of the matrix-type node.

## Weakest point

The direction "irreducible implies not residually finite" rests on an imported theorem (Proposition 4.17 of the survey), which was compared with the source but not reproved. The rest is elementary.

## Second round

Re-read in full: `matrix-type-lattice-is-rf-iff-reducible.md` (md5 da24496d...). Its `-proof.md` is unchanged (md5 fd1720fc...). The verdict stays "correct".

- The irreducibility of the Bondarenko--D'Angeli--Rodaro lattice now has its reference, 1709.05949v3, Proposition 4.6. This is right (old flaw 2).
- "2606.03616v2, Theorem 1.5" is right (old flaw 3).
- "Sofic (item 2 of that claim)" is right (old flaw 4).
- `caprace-vast-matrix-type-bmw-irreducibility` is still not under `requires` (old flaw 1). This is acceptable: the equivalence does not use it, and the sentence on examples now names its sources.

I found no new flaw.
