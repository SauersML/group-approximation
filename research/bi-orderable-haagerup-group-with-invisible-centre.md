---
rg: 2
id: bi-orderable-haagerup-group-with-invisible-centre
kind: claim
title: "A bi-orderable group with the Haagerup property has a central element z of infinite order such that every normal subgroup lies in <z> or contains z; its finite pieces occur in the lifts of SL(2,Z[1/N]) to the universal cover of SL(2,R)"
distinct_from:
  bi-orderable-group-with-invisible-centre: "That is the same statement for Sp(2g,R) with g >= 2, without the Haagerup property. This is the case g = 1. Its proof is different in the first half, because there are no commutator relations between root groups; units of the ring take their place."
  sl2-half-central-extension-not-residually-amenable: "That is about lifts of SL(2,Z[1/p]), which have finite abelianization and so no order from both sides."
  deligne-sl2-z-1-p-weakly-bernoulli-lift: "That asks for certain actions of SL(2,Z[1/p]) that would make its lifts sofic. This gives a bi-orderable group that is sofic if all such lifts, for all denominators N, are."
---

**In short.** Two open questions ask whether a good property forces finite models: an order from both sides, and a proper action on a Hilbert space (the Haagerup property). Here is one group that has both properties and that no proper quotient can explain. It is a test for both questions at once.

**The group.** Let `s` be a transcendental real number and

    R = { p(s)/q(s) : p, q polynomials with integer coefficients, q(0) = 1 }.

Let `Q` be the group of all matrices in `SL(2,R)` that become 1 for `s = 0`, and `E` its preimage in the universal cover of the Lie group `SL(2,`**R**`)` over the real numbers **R**. Let `z` generate the kernel of `E -> Q`.

**Theorem.**

1. `E` is bi-orderable. `E/<z> = Q` is residually finite and residually torsion-free nilpotent.
2. If `N` is a normal subgroup of `E`, then `N <= <z>` or `z in N`.
3. `E` has the Haagerup property.
4. For `N >= 1` let `L_N` be the preimage of `SL(2,Z[1/N])` in the universal cover of `SL(2,`**R**`)`. Every finite piece of the multiplication table of `E` occurs in some `L_N`. So if all `L_N` are sofic (hyperlinear), then `E` is sofic (hyperlinear).

As in `bi-orderable-group-with-invisible-centre`, it follows from 2 that `z` is trivial in every finite, solvable or amenable quotient of `E`, and that the class of `E` in `H^2(Q;Z)` is not the pullback of a class of a proper quotient of `Q`.

**What it is good for.**

- *A no for `E` is a no for both questions.* If `E` is not hyperlinear, then neither an order from both sides (`bi-orderable-groups-are-hyperlinear`) nor the Haagerup property (Pestov, [arXiv:0804.3968](https://arxiv.org/abs/0804.3968), Question 9.5) makes a group hyperlinear. The same holds for "sofic".
- *Part 4 leads to a classical family.* `L_N` is a lattice in the product of the universal cover of `SL(2,`**R**`)` and the groups `SL(2,`**Q**`_p)`, `p` a prime divisor of `N`. For `N = p` the question whether its quotients `L_p/<z^m>` are sofic is open on the page `sl2-z-1-p-universal-cover-quotients-are-sofic`. So a yes for these arithmetic groups gives a yes for `E`.
- *Compare rank two.* For `Sp(2g,Z)`, `g >= 5`, the lift is not sofic ([arXiv:2612.24298](https://arxiv.org/abs/2612.24298), Corollary C), by property (T). That argument has no counterpart here, since `E` has the Haagerup property.

**What it does not say.** We do not know whether `E`, or `L_N` for some `N > 1`, is sofic or hyperlinear.

**Credit.** Part 3 puts together the theorem of Guentner, Higson and Weinberger on countable subgroups of `SL(2)` over a field (*The Novikov conjecture for linear groups*, Publ. Math. IHES 101 (2005); Theorem 5.4 according to [arXiv:1408.5238](https://arxiv.org/abs/1408.5238)) and the Haagerup property of the universal cover of `SL(2,`**R**`)` (Cherix, Cowling, Jolissaint, Julg and Valette, *Groups with the Haagerup property*, 2001; for simple Lie groups the property depends only on the local isomorphism class, see Theorem 6.1 in [arXiv:1401.7541](https://arxiv.org/abs/1401.7541)). We saw both only as they are quoted in these later papers. Part 3 also follows at once from a theorem of Y. de Cornulier (*Kazhdan and Haagerup properties in algebraic groups over local fields*, Theorem 1.14, quoted as Theorem 1.10 in arXiv:1408.5238): the universal cover of `SL(2,`**R**`)` has the Haagerup property even as a discrete group. That such centres can be invisible goes back to Deligne (1978). Two web searches on 16 December 2026 (excerpts only) found no such group, and nothing on whether the groups `L_N` are sofic or hyperlinear; MathSciNet and zbMATH were not covered.

**Status.** Proved by hand in `bi-orderable-haagerup-group-with-invisible-centre-proof` by an AI agent. The review file says who read it. No human expert and no proof assistant has checked it.
