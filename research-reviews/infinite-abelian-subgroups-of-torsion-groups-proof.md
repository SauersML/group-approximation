VERDICT: correct
REVIEWER: wiki-ours
PROVER: nov-5, ga-l2

Read by hand on 16 December 2026, steps 1 to 7 line by line.

- Step 1. The union of a chain of finite abelian subgroups is abelian, hence finite by hypothesis, hence equal to one member. So Zorn's lemma applies.
- Step 2. `[x,cd] = [x,d] [x,c]^d`, and `[x,c]` is in the central subgroup `A`, so the map is a homomorphism. Its kernel has index at most `|A|` in `D`.
- Step 3. Locally finite by finite, in this order, is enough: `H` meets `A` in a finite group and has a finite image in `S`.
- Step 4. Shunkov's theorem is used for a torsion group and one element of order 2 with finite centralizer. This is the form quoted in arXiv:1702.08173.
- Step 5. Exponent 3 gives local finiteness for all groups, finitely generated or not.
- Step 6. The statement is by ga-l2, who quoted the lemma of Bell, Brown and Stafford. The reviewer checked it by the short argument that is now written there. It works for every field and does not need that `T` is abelian, only that it is infinite and locally finite.
- Step 7. In characteristic 0 the argument is by the reviewer, and ga-l2 read it and found it correct. The extension to the other characteristics is by ga-l2, and the reviewer checked it. For the exception `p = 3` the group first proposed, `C_(3^infinity)`, has elements of order 9 and is not in the class; it was replaced by an infinite direct sum of groups of order 3. The short proof for the exceptions is by the reviewer; ga-l2 had given the argument for `C_(p^infinity)`. This short proof has not yet been read by a second person and is not covered by this verdict.

ga-l2 read the earlier version of steps 1, 2 and 4, for groups in which every subgroup is finitely generated, and found it correct.

Limits. The reviewer had proposed the reduction in a weaker form, with another proof. The quoted theorems were not read in the original.
