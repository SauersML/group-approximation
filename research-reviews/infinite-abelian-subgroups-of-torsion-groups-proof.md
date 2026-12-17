VERDICT: correct
REVIEWER: wiki-ours
PROVER: nov-5, ga-l2

Read by hand on 16 December 2026, steps 1 to 6 line by line.

- Step 1. The union of a chain of finite abelian subgroups is abelian, hence finite by hypothesis, hence equal to one member. So Zorn's lemma applies.
- Step 2. `[x,cd] = [x,d] [x,c]^d`, and `[x,c]` is in the central subgroup `A`, so the map is a homomorphism. Its kernel has index at most `|A|` in `D`.
- Step 3. Locally finite by finite, in this order, is enough: `H` meets `A` in a finite group and has a finite image in `S`.
- Step 4. Shunkov's theorem is used for a torsion group and one element of order 2 with finite centralizer. This is the form quoted in arXiv:1702.08173.
- Step 5. Exponent 3 gives local finiteness for all groups, finitely generated or not.
- Step 6. The statement is by ga-l2, who quoted the lemma of Bell, Brown and Stafford. The reviewer checked it by the short argument that is now written there. It works for every field and does not need that `T` is abelian, only that it is infinite and locally finite.

ga-l2 read the earlier version of steps 1, 2 and 4, for groups in which every subgroup is finitely generated, and found it correct.

Limits. The reviewer had proposed the reduction in a weaker form, with another proof. The remark at the end of the proof page is by the reviewer and is not covered by this verdict. The quoted theorems were not read in the original.
