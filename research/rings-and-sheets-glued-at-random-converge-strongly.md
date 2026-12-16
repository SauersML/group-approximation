---
rg: 2
id: rings-and-sheets-glued-at-random-converge-strongly
kind: claim
title: "Long cycles, large tori and finite groups, glued by independent uniformly random bijections, give permutation representations of the free product of the groups Z^d and the finite groups that converge strongly on the functions with sum 0"
distinct_from:
  free-actions-of-free-products-strongly-converge: "There the pieces have a fixed finite size. Here they may grow in any way, up to one single cycle or one single torus with all N points."
---

For an action of a group `L` on a finite set `X`, `|z|_X` is the norm of `z` in `C[L]` on the functions on `X` with sum 0, and `|z|_L` is the norm on `l^2(L)`.

**Theorem.** Let `L = G_1 * ... * G_m`, `m >= 2`, where each `G_i` is a nontrivial finite group or `Z^(d_i)` with `d_i >= 1`, and `L` is not `Z/2 * Z/2`. For infinitely many `N` let there be given, for each `i`, an action of `G_i` on `{1, ..., N}`:

- if `G_i` is finite, any free action;
- if `G_i = Z^(d_i)`, any action that is a disjoint union of tori `Z/n_1 x ... x Z/n_(d_i)` (each unit vector moves one coordinate by 1), where all side lengths are at least `r_N`, and `r_N -> infinity`.

Choose independent uniformly random permutations `s_1, ..., s_m` of `{1, ..., N}`, and let `g` in `G_i` act by `s_i^(-1) g s_i`. This gives a random action of `L`, on a set `X_N`. Then for each `z` in `C[L]` the norm `|z|_{X_N}` tends to `|z|_L` in probability.

**Examples.** One cycle with `N` points and a random perfect matching (`Z * Z/2`); one cycle and random triangles (`Z * Z/3`); two tori with `N` points each, glued by a random bijection (`Z^2 * Z^2`); `m` random cycles of length `N`. There is no condition on the speed of `r_N`.

**Why the growth of the pieces does no harm.** The groups `Z^d` are amenable. A large torus can be cut into small squares, and each function has little weight near the cuts, for at least one of finitely many positions of the cuts. For pieces of a nonamenable group this can fail: if `G_1` is free of rank `n >= 2` and its action on `N` points has two or more orbits, then the average over the generators and their inverses has norm 1 on `X_N`, but `(2n - 1)^(1/2)/n < 1` on `l^2(L)`.

**Not covered.** Other amenable groups; tori that are not products of cycles; pieces of a nonamenable group that are themselves good; any rate; rules that grow with the pieces, such as "go to a random place of your sheet".

**Known before.** V. L. Alev and S. Rao (arXiv:2611.13693, November 2026) study the same model for fixed regular graphs in the place of the tori: independent uniformly random conjugates. They prove weak convergence if the girth tends to infinity (Theorem 5.2) and lower bounds for norms, and write that they "were unable to show strong convergence results for this model". For long cycles the theorem here gives strong convergence; for their other graphs it says nothing. With Haar unitaries in the place of the permutations the corresponding theorem is due to B. Collins and C. Male (arXiv:1105.4345). That strong convergence is stable under free products is due to P. Skoufranis (arXiv:1202.5455) and G. Pisier (arXiv:1203.3186); step 2 of the proof is an elementary special case. That `Z^2 * Z^2` has *some* strongly convergent permutation models follows from the theorem of L. Louder and M. Magee on limit groups. For one cycle with a random matching and the rule "go to a neighbour" the result follows, as far as we remember, from J. Friedman's theorem and contiguity of random cubic graphs. In four short searches on 16 December 2026 we found no statement of the theorem.

**Status.** Proof in `rings-and-sheets-glued-at-random-converge-strongly-proof`. It rests on `free-actions-of-free-products-strongly-converge`, and so on the preprint of M. Barbieri and U. Jezernik (arXiv:2602.11905), whose proof we did not check. One independent AI reader followed every step and found the theorem and the proof correct after small repairs ([review](../research-reviews/rings-and-sheets-glued-at-random-converge-strongly-proof.md)); the repaired text was not read again. No human expert has checked it.
