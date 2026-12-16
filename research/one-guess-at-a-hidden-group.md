---
rg: 2
id: one-guess-at-a-hidden-group
kind: claim
title: "Somebody walks in an unknown quotient of G and may name it once. If G has max-n and all its quotients are residually finite, then the best chance of being right is 1/(l+1), where l is the greatest number of infinite steps in a chain of normal subgroups of G (for instance 1/(d+1) for Z^d). The number l adds up over products, grows at most by the factor [G:H] in a normal subgroup H of finite index with the same two properties, and for polycyclic G equals the Hirsch length in some subgroup of finite index exactly if G has polynomial growth"
distinct_from:
  local-rules-measure-what-finite-networks-can-imitate: "That asks whether a local rule can tell a finite network from an infinite one, with an error for one fixed radius. Here the walk may be as long as one likes, the hidden world is any quotient of a known group, and the question is how often one has to change one's mind."
  amenability-cannot-be-learned-from-finite-balls: "That shows that one property cannot be learned in the limit in the space of all groups. This computes the exact chance of naming the whole group with a bounded number of statements."
---

**The game.** `G` is a finitely generated group with a fixed finite generating set, `B(r)` is its ball of radius `r`. A *world* is a normal subgroup `N` of `G`; one walks in `G/N`. At time `r` one has explored the ball of radius `r` and knows `N n B(r)`, that is, which words of length at most `r` are closed. A *rule* has random bits. At every time `r = 0, 1, 2, ...` it either is silent or names a normal subgroup, and this depends only on what it has seen and on its random bits. It is *right* in the world `N` if it makes at least one and only finitely many statements and the last one is `N`. Let `χ_k(G)` be the supremum, over all rules that never make more than `k` statements, of the infimum over all worlds `N` of the probability that the rule is right in `N`.

Let `N(G)` be the compact space of all normal subgroups of `G` (a closed subset of `{0,1}^G`). `N(G)^(0) = N(G)`, and `N(G)^(j+1)` is the set of accumulation points of `N(G)^(j)`.

**Theorem 1.** If `N(G)^(n)` is not empty and `N(G)^(n+1)` is empty, for a whole number `n`, then `χ_k(G) = min(1, k/(n+1))` for all `k >= 1`, and the supremum is attained. If there is no such `n`, then `χ_k(G) = 0` for all `k`.

So `χ_1(G)` is one of the numbers `1, 1/2, 1/3, ..., 0`. It is 1 exactly if `G` has only finitely many normal subgroups.

**The number `l(G)`** is the greatest `n` for which there are normal subgroups `1 = N_0 < N_1 < ... < N_n` of `G` such that `N_(i-1)` has infinite index in `N_i` for all `i` (`l(G)` is infinite if there is no greatest `n`). Let `R` be the class of finitely generated groups in which every ascending chain of normal subgroups becomes constant and all quotients are residually finite. It contains the virtually polycyclic groups and the finitely generated metabelian groups (P. Hall), and `SL_n(Z)` for `n >= 3`.

**Theorem 2.** Let `G` be in `R`.

1. `χ_k(G) = min(1, k/(l(G)+1))` for all `k`, and `χ_k(G) = 0` if `l(G)` is infinite.
2. If `l(G)` is finite and `k <= l(G)+1`, an optimal rule is this. Choose at random `k` of the numbers `0, ..., l(G)`, all sets of `k` numbers with the same probability. At time `r` let `P` be the quotient of `G` by all closed words of length at most `r`. Name `P` if `l(P)` is one of the chosen numbers, `P` was not the last statement, and every element of a finite normal subgroup of `P` is a product of at most `r` generators and inverses of generators.
3. The chance is not better if one has to name only the number `l(G/N)`, or only the isomorphism type of `G/N`, or, for virtually polycyclic `G`, only the Hirsch length of `G/N`. In particular, if `l(G)` is finite, then for `k = 1` and the question for the number `l(G/N)` no walk, however long, is better than a blind guess.

**Theorem 3.** Let `G` and `H` be in `R`.

1. For a normal subgroup `A` of `G`, `l(G) = l_G(A) + l(G/A)`, where `l_G(A)` counts chains of normal subgroups of `G` inside `A`. `G x H` is in `R`, and `l(G x H) = l(G) + l(H)`.
2. If `H` is a normal subgroup of finite index in a group `K`, then `K` is in `R` and `l(K) <= l(H) <= [K:H] l(K)`. For every value of the index both bounds occur.
3. If `G` is virtually polycyclic, then `l(G)` is at most the Hirsch length `h(G)`. There is a subgroup `H` of finite index with `l(H) = h(H)` if and only if `G` is virtually nilpotent, that is, if and only if `G` has polynomial growth.

**Examples.** For the following groups `l` is: `Z^d`: `d`; a finitely generated nilpotent group: its Hirsch length; `Z^2 x| Z` with a hyperbolic matrix: 2; `BS(1,n)` for `n >= 2`, and the lamplighter group `Z/2 wr Z`: 2; `SL_n(Z)` for `n >= 3`: 1; `SL_n(Z)^m`: `m`. For a discrete cocompact group of motions of Euclidean space it is the number of irreducible summands of the rational representation of its point group. So it is 1 for 8 and 2 for 9 of the 17 wallpaper groups. Of the 230 space groups it is 1 for the 36 cubic ones, 2 for the 120 tetragonal, trigonal and hexagonal ones, and 3 for the 74 orthorhombic, monoclinic and triclinic ones.

**Theorem 4 (outside `R` an easy group can have an impossible square).** There is a finitely generated solvable group `G` with `χ_1(G) = 1/4` and `χ_k(G x G) = 0` for all `k`.

For this group `l(G) = 4` and `l(G x G) = 8`. So the formula of Theorem 2 is false without the hypothesis on `G`, for `G` by a little and for `G x G` completely.

**Theorem 5 (nothing has to be known in advance).** For every `m` there is one rule without random bits for all groups with `m` generators such that: if the group is not virtually polycyclic, the rule is silent for ever; if it is, then the rule speaks, its last statement is right, and if its first statement was `P`, then it makes at most `l(P)` further statements. (We do not claim that a program can carry out this rule.)

**Known.** That the least number of changes of mind is given by a rank of Cantor-Bendixson type is due to Luo and Schulte (*Mind change efficient learning*, Inform. and Comput. 204 (2006)), for languages. The equality of this rank with `l(G)` in the class `R`, its values for nilpotent groups, for `Z^d x| F` and for wreath products, and its additivity are due to Cornulier (*On the Cantor-Bendixson rank of metabelian groups*, Ann. Inst. Fourier 61 (2011), [arXiv:0904.4230](https://arxiv.org/abs/0904.4230), Propositions 1.1, 3.14, 4.1-4.4 and Lemma 3.10 in version 3). For ideals of rings the number of changes was computed by Stephan and Ventsov (*Learning algebraic structures from text*, Theoret. Comput. Sci. 268 (2001)). Learners with coins and a bounded number of changes have been studied for computable functions since Freivalds, Wiehagen and Pitt; the thresholds that we saw there (such as `n/(2n-1)` for one statement, see Ambainis, [arXiv:cs/9902026](https://arxiv.org/abs/cs/9902026)) come from computability and are different ones. We found no earlier statement of the formula for the chance, of part 3 of Theorem 2, of the bound for subgroups of finite index for groups, or of Theorem 4 (seven web searches on 16 December 2026, excerpts only; we have not read the papers on probabilistic learners in full).

**Status.** Written by an AI agent. Another AI agent read the statement and the proof ([review](../research-reviews/one-guess-at-a-hidden-group-proof.md)). It found one missing case in Theorem 2, one false example and a title without its hypothesis, proposed the repairs and a shorter proof for the bound in Theorem 3, and read the repaired pages. No human expert has read it, and it is not formalised.
