---
rg: 2
id: binary-lamp-degree-does-not-depend-on-the-pair
kind: claim
title: "All nonsofic lamp groups of Kun and Thom with lamps of order 2 have the same degree in the order of imitation"
distinct_from:
  lamp-degrees-are-ordered-by-divisibility: "That changes the lamps and keeps the pair of groups. This keeps the lamps and changes the pair."
---

**OPEN.** Sub-question of `minimal-nonsofic-imitation-degree-exists`, where the order `<=` and the share `c(G|H)` are defined.

**Exact statement.** For any two choices of the parameters `(q, r, d)` in Theorem E of Kun and Thom, https://arxiv.org/abs/2608.06222, each of the two groups `W_(Z/2)` is below the other.

**Known.** The sofic radicals of all these groups are isomorphic. By `sofic-radical-does-not-determine-the-imitation-degree` this does not decide the question. For a fixed characteristic these groups are contained in each other as the parameters grow, and for different characteristics two of them lie below the lamp group of a product pair. So if the statement is false in one characteristic, then `nonsofic-group-strictly-below-binary-lamps` is true for some choice of the parameters (`binary-lamp-degrees-of-all-pairs-are-directed`).

**What it would mean.** The degree would depend on the lamps only, and not on the rigid groups that hide them.

## Attempts

- **Refute it by rigidity of labels: a plan, nothing proved (2026-12-16).** This plan was stopped by a safety filter on 2026-12-16 and is not continued. Let `d < d'`. We expect that the lamp group for `d'` variables is not below the one for `d` variables. Suppose that it is. A model then gives labels in `Q = EL_r(F_q[x_1^(+-1), ..., x_d^(+-1)]) x| SL_d(Z)` for the elements of the larger group `Q'`, which form a cocycle over a measure-preserving action, with values in an ultrapower of `Q`.
  1. *The outer group.* `SL_(d')(R)` has no nontrivial continuous homomorphism to `SL_d(R)`, nor to a matrix group over a field with a non-archimedean absolute value. So Zimmer's theorem suggests that, after a change of base points, the labels of a subgroup of finite index in `SL_(d')(Z)` are trivial. *Missing:* the theorem for values in ultrapowers, that is for labels that are not bounded along the sequence of models.
  2. *The inner group.* For each primitive vector `m` it contains the lattice `EL_r(F_q[x^m, x^(-m)])`, to which rigidity theorems apply. The sizes of its labels should give a random linear function on `Z^(d')` whose law is invariant under a subgroup of finite index in `SL_(d')(Z)`. Only the function `0` has such a law. *Missing:* the step from these lattices, which generate the inner group, to the inner group itself.
  3. *The end.* If all labels are finite in this sense, then the lamp group for `d'` is sofic, which is false.

  By `binary-lamp-degrees-of-all-pairs-are-directed` this would also prove `nonsofic-group-strictly-below-binary-lamps` for `d'` variables.
