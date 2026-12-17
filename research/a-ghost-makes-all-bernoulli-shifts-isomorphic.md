---
rg: 2
id: a-ghost-makes-all-bernoulli-shifts-isomorphic
kind: claim
title: All or nothing - if some Bernoulli shift over G absorbs a direct factor of a Bernoulli shift that is not a point, then all nontrivial Bernoulli shifts over G are isomorphic
distinct_from:
  bernoulli-shifts-above-rokhlin-supremum-are-isomorphic: that asks for collapse above the Rokhlin supremum, and allows a positive finite supremum; this asks for total collapse, so also for supremum zero, but only over groups with an absorption.
  zero-rokhlin-supremum-forces-bernoulli-collapse: that starts from an entropy that vanishes; this starts from an absorbed action.
  bernoulli-entropy-or-paradox: that proves the alternative "rank or paradox"; this asks that every ghost makes a paradox and that a paradox is never bounded below.
---
**OPEN.** Notation of `bernoulli-entropy-or-paradox`: a ghost is an action `X`, not a point and a direct factor of a Bernoulli shift, with `X x B_h = B_h` for some finite `h`; `h_0(G)` is the infimum of the heights `h` of a paradox `B_h = B_h' x Z`, `h < h'`.

**Conjecture.** Over every countably infinite group either there is no ghost, or all Bernoulli shifts `B_h`, `0 < h <= infinity`, are isomorphic.

It has two halves.

- **(i) A ghost makes a paradox.** Proved when the ghost has finite memory (`finite-memory-ghosts-give-bernoulli-paradox`), in particular when it comes from `ST = 1 != TS` over a finite field (`stable-finiteness-failure-gives-bernoulli-paradox`).
- **(ii) A paradox has no lowest height:** `h_0(G)` is `0` or infinity. Proved for `G x L` when `G` is paradoxical and `L` has finite subgroups of unbounded order.

**Test case.** The torsion-free hyperbolic groups `G_p` of Mghirbi and Douglas (https://arxiv.org/abs/2611.04599) have `h_0(G_p) <= log p`. Are the 2-shift and the 3-shift isomorphic over `G_p`?

**What kind of idea is needed.** Half (ii) does not follow from the rules for products alone. Take the set `[0, 1)` with one more element, and let every sum that reaches 1 be that element. It is a commutative monoid with countable sums, it obeys every rule about products
that the known proofs use, and in it the paradox begins exactly at height 1. In the neighbouring subject of C*-algebras this really happens: M. Rordam (https://arxiv.org/abs/math/0204339) built a simple C*-algebra that is finite although its
2 x 2 matrices are properly infinite. So a proof has to use dynamics: something that turns a paradox at height `h` into one at height `h/2`.

## Attempts

- **Finite subgroups.** This is how `h/r` is reached over `G x L`: a finite subgroup of order `r` that commutes with `G` acts trivially, and a coset carries one die instead of `r`. A torsion-free group has none.
- **Tiles in place of finite subgroups, over `G x Z`.** Cut `Z` at random into tiles of length `r` and use one die per tile. Beside the tiling the paradox at height `h/r` works. But `G` acts trivially on the tiling, so the tiling is not mixing, it is not a factor of
  a Bernoulli shift, and it cannot be absorbed afterwards. What remains is a relative statement, item 5 of `bernoulli-entropy-or-paradox`.
- **Rescaling by orbit equivalence.** If, for arbitrarily small `c`, the orbit relation of `B_c` over a paradoxical `G` has a nontrivial fundamental group, then `h_0(G) = 0`. One factor `t < 1` is enough: free actions of `G` on sets of measure at most `t` inside that relation.
  The reason: a set of measure `t` carries `t` times the entropy (compare Bowen and Tucker-Drob, https://arxiv.org/abs/1805.03552, Theorem 5.8), so a paradox at `h` over the small copy is one at about `th + c`, and the gap can be made larger than `c`. This is a sketch.
  For many groups the fundamental group is trivial by theorems of Gaboriau and Popa, so this helps only where such rescaled copies are found by hand.
