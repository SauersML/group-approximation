---
rg: 2
id: bi-orderable-group-with-invisible-centre
kind: claim
title: "There is a bi-orderable group with a central element z of infinite order such that every normal subgroup lies in <z> or contains z, although the quotient by <z> is residually finite and residually torsion-free nilpotent"
distinct_from:
  bi-orderable-group-that-is-not-mf: "That group is sofic, and its finite models fail only in the operator norm. Here nothing is said about models that are not homomorphisms; the statement is about all quotients, and whether this group is sofic is open."
  torsion-free-bilipschitz-pair-only-one-sofic: "That is Deligne's extension of a lattice in Sp(2g,R). It has property (T) and finite abelianization, so it has no order from both sides. This is the preimage of a dense subgroup of the same Lie group, and it is bi-orderable."
  lodha-moore-group-is-bi-orderable-and-not-lea: "That bi-orderable group has finite pieces that fit into no amenable group. This one is about quotients: every quotient that keeps the central element is the group itself up to the centre."
---

**In short.** Deligne found a central extension by `Z` of a group of integer matrices whose centre is almost invisible in all finite quotients. That group has property (T), so it cannot be ordered from both sides. Here is a relative of it that can.

**The group.** Let `g >= 2`, and let `s` be a transcendental real number. Let

    R = { p(s)/q(s) : p, q polynomials with integer coefficients, q(0) = 1 },

a subring of the real numbers. "Put `s = 0`" is a ring homomorphism `R -> Z`. Let `Q` be the group of all matrices in `Sp(2g,R)` that become 1 for `s = 0`. Let `E` be the preimage of `Q` in the universal cover of the Lie group `Sp(2g,`**R**`)` over the real numbers **R**, and let `z` be a generator of the kernel of `E -> Q`, which is infinite cyclic and central.

**Theorem.**

1. `Q` is residually torsion-free nilpotent and residually finite. `E` is bi-orderable.
2. If `N` is a normal subgroup of `E`, then `N <= <z>` or `z in N`.

**Consequences.**

- (a) `z` is trivial in every finite, every nilpotent, every solvable and every amenable quotient of `E`. For otherwise the kernel lies in `<z>`, and `Q` would be amenable; but `Q` contains a free group of rank 2.
- (b) The class of the extension `E` in `H^2(Q;Z)` is not the pullback of a class of any quotient `Q/M`, `M != 1`. For then `E` would have a normal subgroup that is isomorphic to `M` and meets `<z>` only in 1.
- (c) If `E` is not sofic (hyperlinear), then some finitely generated bi-orderable group is not sofic (hyperlinear), since `E` is the union of its finitely generated subgroups.

**What it is good for.** Is every bi-orderable group sofic, or hyperlinear? (`bi-orderable-groups-are-hyperlinear`.) A residually torsion-free nilpotent group is sofic, because its nilpotent quotients see everything. A central extension by `Z` is the next step, and there this reason can fail completely: by (a) and (b) no proper quotient helps. So `E` is a test for both answers. In the language of `central-extension-residual-is-schur-obstruction-image`, `E` is hyperlinear if and only if its class is trivial on the subgroup `B(Q)` of `H_2(Q;Z)`.

**Why the denominators are needed.** Take the polynomial ring `Z[s]` in the place of `R`. Then `X(t)`, with `t` going from 0 to `s`, is a path in the Lie group from 1 to the matrix `X = X(s)`. So the group lifts to the universal cover, and the extension is a direct product with `Z`. In `R` some `1 + s f(s)` with a negative value at `s` is invertible. It changes its sign between `0` and `s`, and there the matrix with its inverse has a pole. This cuts the path.

**What it does not say.** We do not know whether `E` is sofic or hyperlinear. The known proof that Deligne's extension of `Sp(2g,Z)`, `g >= 5`, is not sofic ([arXiv:2612.24298](https://arxiv.org/abs/2612.24298)) uses property (T). No infinite subgroup of a bi-orderable group has it.

**Credit.** The idea that the centre of such an extension can be invisible is Deligne's (*Extensions centrales non résiduellement finies de groupes arithmétiques*, 1978). The elements `w(b)` and the computation of `w(1)^4` are classical (Steinberg, Matsumoto; Milnor, *Introduction to algebraic K-theory*). Two web searches on 16 December 2026 (excerpts only) found no such group with an order from both sides; MathSciNet and zbMATH were not covered.

**Status.** Proved by hand in `bi-orderable-group-with-invisible-centre-proof` by an AI agent. The review file says who read it. No human expert and no proof assistant has checked it.
