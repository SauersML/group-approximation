---
rg: 2
id: broue-abelian-defect-group-conjecture
kind: claim
root: true
title: "A block with abelian defect group is derived equivalent to its Brauer correspondent"
---

**OPEN in general (looked up on 2026-12-16).** No proof for all primes and no counterexample was found in web searches on that day. For the prime 2 a full proof is claimed in a preprint that has not been checked by a human (see below).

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

Stopped after the reading; no road on the proof side was carried out.
