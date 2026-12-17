---
rg: 2
id: broue-abelian-defect-group-conjecture
kind: claim
root: true
title: "A block with abelian defect group is derived equivalent to its Brauer correspondent"
---

**OPEN in general (looked up on 2026-12-16).** No proof for all primes and no counterexample was found in web searches on that day. For the prime 2 a full proof is claimed in a preprint that has not been checked by a human (see below).

**Looked up again on 2026-12-17.** Two web searches found nobody who has checked the claimed proof for `p = 2`, and nothing new for odd primes. Two searches can miss things.

**Statement.** Let `p` be a prime, `(K, O, k)` a splitting `p`-modular system that is large enough, and `G` a finite group. Let `B` be a block of `O[G]` with **abelian** defect group `D`, and let `b` be its Brauer correspondent, a block of `O[N_G(D)]`. Then the bounded derived categories of finitely generated modules `D^b(B)` and `D^b(b)` are equivalent.

**In plain words.** The group ring of a finite group, seen at a prime `p`, splits into blocks. Each block has a `p`-group attached, its defect group. The conjecture says: when that `p`-group is commutative, the block and a block of a small local subgroup, the normalizer of the defect group, are two sides of one machine. Complexes of modules on one side translate into complexes of modules on the other, with nothing lost.

**Who asked.** Michel Broué, *Isométries parfaites, types de blocs, catégories dérivées*, Astérisque 181-182 (1990), Section 6. Conjecture 6.1 there is about characters (isotypies); Question 6.2 asks for the equivalence of derived categories. Rickard's stronger *splendid* form asks for an equivalence given by a complex of `p`-permutation bimodules.

**Why it matters.** It would give a structural reason for equalities of numbers between a block and its local partner, for example the number of ordinary characters and the number of simple modules. For abelian defect groups the second equality follows from Alperin's weight conjecture; see `blockwise-alperin-weight-conjecture-holds`. The proof of that theorem builds a number and not an object: on the side of the blocks it gives no complex, bimodule or bijection, and the equality comes from a `p`-adic limit that is zero.

**What is known.**

- Cyclic defect groups (Rickard over `k`, Linckelmann over `O`) and Klein four defect groups.
- `p`-solvable groups, in the splendid form (Harris and Linckelmann).
- Symmetric groups, with related results for general linear groups (Chuang and Rouquier, [arXiv:math/0407205](https://arxiv.org/abs/math/0407205)).
- `SL_2(q)` in its own characteristic, and a number of families of groups of Lie type and sporadic groups.
- Principal blocks: a reduction to simple groups (Marcus), and the case `p = 2`; see Craven and Rouquier, [arXiv:1010.1378](https://arxiv.org/abs/1010.1378).
- `p = 2`, inertial quotient of prime order: Zhou and Zhang, [arXiv:2604.09974](https://arxiv.org/abs/2604.09974).
- `p = 2`, all blocks, **claimed**: Qiyue Tang, *Broué's abelian defect group conjecture for 2-blocks*, [hexagon:2611.00288](https://hexagonmath.org/pdf/2611.00288v3), version 3 of 13 November 2026, in the splendid form over `O`. According to its record the text is mainly AI-generated, and no human has checked it. It relies on the list of 2-blocks of quasisimple groups with abelian defect groups. It was not refereed here.
- Odd primes: only special cases were found, such as those above.
- Surveys: Rouquier, *Derived equivalences and finite dimensional algebras*, [arXiv:math/0603356](https://arxiv.org/abs/math/0603356) (2006); *Rickard's derived Morita theory: review and outlook*, [arXiv:2509.06369](https://arxiv.org/abs/2509.06369), which calls the conjecture open in general.

**The wall.** Local information can give a *stable* equivalence, which ignores projective modules. Whether a stable equivalence between `B` and `b` lifts to a derived one is Question 2.6 in Rouquier's survey, and it is open. Commutativity has to be used there: for the principal 2-block of the Suzuki group `Suz(8)`, whose defect group is not abelian, a stable equivalence exists and a derived one does not (Remark 2.7 there, citing Broué). The same remark calls it a major problem to understand why the defect group should be abelian.

**Not checked here.** The list of known cases is taken from the introductions and surveys linked above, not from the original papers. The searches could have missed a very recent preprint.

## Attempts

Three roads, all of them failed (17 December 2026). The computations are by hand. One independent reader has gone through all three (17 December 2026): the breaks are where the page says and the computations are right, while an earlier version of the last paragraph was wrong and has been corrected. Broué's paper of 1990 and Cliff's paper were not checked at the source. Two further roads were not pursued.

**The test every road has to pass.** Let `B` be the principal 2-block of `Suz(8)`, `P` a Sylow 2-subgroup (order 64, not abelian), `N = P:7` its normalizer and `b` the principal block of `N`. Then:

- `P` is a trivial intersection subgroup, so the group algebra itself, as a bimodule, gives a stable equivalence between `B` and `b` that takes the trivial module to the trivial module.
- Restriction gives an equivalence of cochain algebras `C^*(BSuz(8); k) = C^*(BN; k)`.
- The numbers agree: 10 ordinary characters and 7 simple modules on both sides.

Still `B` and `b` are not derived equivalent (Broué; see also Cliff, *On centers of 2-blocks of Suzuki groups*, J. Algebra 226, 2000). One can see this by hand, over `k` as well. A derived equivalence would give an isometry of the lattices of projective characters. On the side of `B`, with characters of degrees 1, 14, 14, 35 (three), 65 (three), 91, the lattice is orthogonal to `14 - 14'`, `14 + 91 - (sum of the 35s)` and `1 + (sum of the 65s) - 91 - (sum of the 35s)`; it has 18 vectors of norm 2, a root system `A_2 + A_3`. On the side of `b` the Cartan matrix is `I + 9J` of size 7, which gives 42 vectors of norm 2, a root system `A_6`. So an argument that uses only the facts in the list proves something false.

**Road 1: the cochain algebra determines the block.** For a principal block, `D^b(B)` contains the category of perfect modules over `A = C^*(BG; k)` as the part generated by the trivial module, and `A` depends only on the fusion. If `D^b(B)` were the only reasonable enlargement of that part (homologically smooth, with trivial Serre functor, with the given stable category), the conjecture would follow for principal blocks.
*Where it breaks:* `B` and `b` for `Suz(8)` are two such enlargements of the same `A` with the same stable category, and they are not equivalent. That the listed conditions do not determine the enlargement is a theorem, by this example. Whether they do for abelian `D` is open; there only an idea is missing. *What would revive it:* a proof of uniqueness that uses the shape of `A` when `D` is abelian, where up to nilpotent elements it is the ring of invariants of a polynomial ring under the inertial quotient. That is a noncommutative form of the question whether crepant resolutions of one singularity are derived equivalent, a comparison that is in Section 2.5 of Rouquier's survey, and it is open in high dimension.

**Road 2: from equal numbers to an isometry of characters.** The weight conjecture gives equal numbers of ordinary characters and of simple modules when `D` is abelian. A stable equivalence of Morita type over `O` gives an isometry between the lattices of generalized characters that vanish on `p`-regular elements. Together they might force an isometry of all characters, which a derived equivalence needs.
*What it gives:* suppose the inertial quotient `E` is cyclic and permutes the nontrivial elements of `D` regularly. Then the lattice is spanned by one vector of norm `|D|`, and it has `|D|` nonzero entries, so all entries are 1 or -1 and the isometry extends. For cyclic `E` acting freely and `p` odd, Linckelmann ([arXiv:2509.01394](https://arxiv.org/abs/2509.01394), Theorem 4.1) has the perfect isometry under the hypothesis on the number of characters, and the weight conjecture supplies that hypothesis. The same theorem allows `p = 2` if `|E| = |D| - 1`.
*Where it breaks:* take `D = C_7 x C_7` and `E` the binary octahedral group of order 48, which acts regularly on the 48 nontrivial elements. The local block gives the vector `(4,3,3,2,2,2,1,1,1)`: norm 49, nine entries, and these are the degrees of `E` together with a 1. But `(3,3,3,3,3,1,1,1,1)` and `(5,3,3,1,1,1,1,1,1)` also have norm 49 and nine nonzero entries, all prime to 7, and there is no fourth such vector up to order and signs. The orthogonal lattices have 14, 32 and 32 vectors of norm 2, so the other two would exclude a derived equivalence. That these numbers do not force the isometry is a theorem. No block with one of the other two vectors is known, and whether one can exist is open; there an idea is missing. The centre does not exclude it either (a remark of the reader; the author of this page has checked the argument): for each of the three vectors the centre of the block over `O` is `O*1 + 49*O^9` inside `O^9`. *What would revive it:* a reason why a block with this local structure cannot have one of the other two vectors.

**Road 3: tilting step by step until the local block is reached.** Okuyama's method changes `B` by a chain of derived equivalences. The hope was a nonnegative integer that is read off from the images of the simple modules in the stable category of `b` and drops at every step.
*Where it breaks:* the same integer would be defined for `Suz(8)`, where no chain can end at `b`. So no such integer works for all stable equivalences, and a proof that one drops must use something that fails for `Suz(8)`. That much is a theorem. The rest is the lack of an idea: no particular integer was defined and tested here. *What would revive it:* a quantity that is not available for `Suz(8)`. Rouquier's suggestion in Section 3.2.2 of his survey is a grading: the group algebra of an abelian `D` is graded, and the grading passes to `B` through a stable equivalence, but it is not known whether it can be chosen without negative degrees.

**What is missing.** If `D` is abelian, then there are a stable equivalence of Morita type from `b` to `B` and objects `X_1, ..., X_l` of `D^b(B)`, one for each simple module of `b` and isomorphic in the stable category to its image, such that

1. `Hom(X_i, X_j[m]) = 0` for all `m < 0`,
2. `Hom(X_i, X_j) = 0` for `i` different from `j`, and `Hom(X_i, X_i) = k`,
3. the `X_i` together generate `D^b(B)`.

This would give the conjecture over `k`. By a theorem of Rickard (*Equivalences of derived categories for symmetric algebras*, J. Algebra 257, 2002, Theorem 5.1, for `k` algebraically closed; [arXiv:math/0201052](https://arxiv.org/abs/math/0201052)) such objects are the images of the simple modules of a symmetric algebra that is derived equivalent to `B`. By a theorem of Linckelmann (*Stable equivalences of Morita type for self-injective algebras and p-groups*, Math. Z. 223, 1996, Theorem 2.1) a stable equivalence of Morita type that takes simple modules to simple modules is a Morita equivalence, so that algebra is Morita equivalent to `b`. Theorem 6.1 of Rickard's paper is this whole step in one statement. Rickard's theorems were looked up in the arXiv version. Linckelmann's was seen only as Lemma 2.1 of [arXiv:1011.4429](https://arxiv.org/abs/1011.4429) quotes it, for self-injective algebras that are indecomposable and not simple.

Condition 2 cannot be left out. An earlier version of this page did so, and the reader pointed out that the sentence is then true for every block that has a stable equivalence of Morita type with `b`, also for `Suz(8)`, if direct summands are allowed in "generate": take the images of the simple modules as modules and add all indecomposable projective modules to one of them.

Roads 1 and 3 end here. Road 2 ends earlier, at the isometry of characters, which every derived equivalence needs. Question 2.6 of Rouquier's survey asks for more than the conjecture: whether each given stable equivalence lifts.
