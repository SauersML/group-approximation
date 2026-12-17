---
rg: 2
id: bernoulli-paradox-is-seen-by-coin-orbit-relations
kind: claim
title: Whether the Bernoulli shifts over a group have an additive entropy depends only on the orbit relations of its cheap coins, not on the group law
distinct_from:
  bernoulli-rokhlin-entropy-is-an-orbit-relation-invariant: that shows that a relative Rokhlin entropy of Bernoulli bundles depends only on the orbit relation; this shows it for direct factors and for the threshold of the paradox.
  bernoulli-entropy-or-paradox: that defines the paradox and its threshold h_0; this computes h_0 from orbit relations.
---
**ESTABLISHED** by [[bernoulli-paradox-is-seen-by-coin-orbit-relations-proof]].

**Setting.** `R` is an ergodic probability-measure-preserving countable equivalence relation with infinite classes on `Y`, and `[y]` is the class of `y`. A *bundle* over `R` is a measurable field of probability spaces `Z_y` that depends only on `[y]`. Isomorphisms of bundles are measurable fields of isomorphisms that also depend only on the class. Example: `B_h^R`, with `Z_y = A^[y]` and `H(A) = h`; these are the Bernoulli extensions of L. Bowen, D. Hoff and A. Ioana (https://arxiv.org/abs/1509.01723). For the relations used below they depend only on `h`. `x_Y` is the product over `Y`. Let `h_0(R)` be the infimum of
the finite `h` for which `B_h^R = B_h'^R x_Y Z` for some `h' > h` and some bundle `Z`; it is infinity if there is none. This is the threshold `h_0` of `bernoulli-entropy-or-paradox` with relations in place of groups.

**Theorem.** Let `G` be countably infinite, `0 < c < infinity`, and `R_c` the orbit relation of the Bernoulli shift `B_c` over `G`. Then

    h_0(R_c) <= h_0(G) <= h_0(R_c) + c.

So `h_0(G)` is the limit of `h_0(R_c)` for `c -> 0`, and `G` is paradoxical if and only if `R_c` is, for one finite `c` or for all.

**Corollary.** Let `G`, `G'` be countably infinite, and suppose that for arbitrarily small `c, c'` the orbit relation of `B_c` over `G` is isomorphic to that of `B_c'` over `G'`. Then `h_0(G) = h_0(G')`. So an additive entropy with `v(B_h) = h` exists over `G` if and only if it exists over `G'`.

**Example.** Let `H` be any countable group. By L. Bowen, https://arxiv.org/abs/0906.4573, and Ornstein and Weiss, all nontrivial Bernoulli shifts over `Z * H` and over `Z^2 * H` have isomorphic orbit relations. So `h_0(Z * H) = h_0(Z^2 * H)`, also when `H` is not sofic. For sofic groups the statement only says that infinity equals infinity.

**What it does not say.** A paradox over the orbit relation of some other free action of `G` need not come from one over `G`. For paradoxical `G`, infinite `L` and a free ergodic action `Y_0` of `G`, the relation of `G x L` on `Y_0 x {0,1}^L` has threshold 0 (item 5 of `bernoulli-entropy-or-paradox`), and `h_0(G x L)` is unknown in general, for example for `L = Z`. So we do not claim that measure
equivalent groups have the same threshold.

**Open.** Is there a group with an additive entropy, for example a sofic group, and a free action of it whose orbit relation is paradoxical?

**Credit.** L. Bowen and R. Tucker-Drob, https://arxiv.org/abs/1805.03552, study direct Bernoulli factors under orbit equivalence for superrigid groups (weak Pinsker entropy). We found no earlier source for the statement here.

**Status.** Written and checked by AI only. No human has checked it.
