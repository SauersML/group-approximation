---
rg: 2
id: hopfian-profinite-completions-of-abelian-groups-proof
kind: route
title: "Shift the summands of a basic subgroup along an infinite chain of increasing orders"
target: hopfian-profinite-completions-of-abelian-groups
requires: []
---
This is the proof of M. Brescia, E. Ingrosso and M. Trombetti ([arXiv:2607.19193v1](https://arxiv.org/abs/2607.19193v1)), in our words. Taken as known: every abelian group has a `p`-basic subgroup (Kulikov), and a topologically finitely generated profinite group is topologically Hopfian.

**Reduction to one prime.** `Â` is the product of its Sylow subgroups `Â_p`, and `Â_p` is the pro-`p` completion of `A`. A continuous homomorphism from a pro-`p` group to a pro-`q` group is trivial for `p ≠ q`. So a continuous endomorphism of `Â` is a product of endomorphisms of the `Â_p`, and `Â` is topologically Hopfian if and only if all `Â_p` are. Fix `p`.

**A basic subgroup.** Let `B ≤ A` be `p`-basic. This means: `B` is a direct sum of groups `B_i`, `i` in `I`, each infinite cyclic or cyclic of order a power of `p` greater than 1; `B ∩ p^m A = p^m B` for all `m ≥ 1`; and `A = B + pA`. From the last property `A = B + p^m A` for all `m`.

*`A/pA` is finite if and only if `I` is finite.* For `A/pA = (B + pA)/pA`, which is isomorphic to `B/(B ∩ pA) = B/pB`, a direct sum of copies of `Z/p` indexed by `I`.

*`B` and `A` have the same pro-`p` completion.* Let `F` be a finite abelian group with `p^m F = 0`. A homomorphism `g : B → F` extends to `A` in exactly one way. If `g'` is an extension and `a = b + p^m x` with `b` in `B`, then `g'(a) = g(b)`. Conversely this formula is well defined: if `b + p^m x = b' + p^m x'`, then `b - b'` is in `B ∩ p^m A = p^m B`, so `g(b) = g(b')`. So the finite `p`-quotients of `A` and `B` correspond to each other, and the inclusion induces an isomorphism of the completions.

**If `I` is finite,** then `B` is finitely generated. So `Â_p` is topologically finitely generated and therefore topologically Hopfian.

**If `I` is infinite,** then `Â_p` is not topologically Hopfian. Let `h(i)` be `n` if `B_i` has order `p^n`, and `∞` if `B_i` is infinite. There are different indices `i_1, i_2, ...` with `h(i_1) ≤ h(i_2) ≤ ...`: either one value occurs infinitely often, or infinitely many finite values occur. So there are surjective homomorphisms `B_(i_(k+1)) → B_(i_k)`. Let `σ` be the endomorphism of `B` that is 0 on `B_(i_1)`, equal to these maps on the `B_(i_(k+1))`, and the identity on all other summands. It is surjective, and `B_(i_1)` is in its kernel.

`σ` extends to a continuous endomorphism of the pro-`p` completion of `B`. Its image is compact and contains the dense image of `B`, so it is surjective. The map from `B` to its pro-`p` completion is injective, because `B` is a direct sum of groups that are residually finite `p`-groups. So the kernel contains the nontrivial image of `B_(i_1)`.

This proves that 1, 2 and 3 are equivalent: if `I` is infinite, `Â_p` is not topologically finitely generated, since it is not topologically Hopfian.

**The example.** Each `Z[1/q]` is residually finite, since a nonzero element is not divisible by all powers of a prime `p ≠ q`. So `G` is residually finite. There is no nonzero homomorphism from `Z[1/q]` to `Z[1/q']` for primes `q ≠ q'`, because no nonzero element of `Z[1/q']` is divisible by all powers of `q`. So every endomorphism of `G` maps each summand to itself. There it is the multiplication by a number. If the endomorphism is surjective, none of these numbers is 0, so it is injective. Hence `G` is Hopfian. As `Z[1/q_i]/2Z[1/q_i]` has order 2 for odd `q_i`, the group `G/2G` is infinite. ∎
