---
rg: 2
id: separable-walls-carry-imitation-proof
kind: route
title: Replace every edge group by a subgroup of finite index that still separates the letters of one word
target: separable-walls-carry-imitation-in-graphs-of-groups
requires:
  - free-kernel-tree-actions-embed-in-free-generalized-wreath
  - elek-szabo-sofic-permanence
---

# Proof

Let `P` be one of the three properties. We use for countable groups:

- (a) subgroups and finite direct products of groups with `P` have `P`, and free groups have `P`;
- (b) if a subgroup of finite index has `P`, the group has `P`;
- (c) if for every `g != 1` in `B` there is a homomorphism from `B` to a group with `P` that does not kill `g`,
  then `B` has `P`.

For residually finite groups all three are elementary. For sofic groups they are in Elek and Szabo
(`elek-szabo-sofic-permanence`); for (b) pass to a normal subgroup of finite index. For hyperlinear groups (a)
and (b) hold by direct sums, tensor products and induced representations of approximate representations. For (c),
in both cases, only finitely many elements matter at a time, and finitely many homomorphisms separate them from
1, so (a) applies.

**Reduction.** `G` acts without inversions on its Bass--Serre tree, and the vertex stabilizers are the conjugates
of the `G_v`. The kernel of `f` meets each of them trivially, so it acts freely. So `G` embeds in `F(X) x| Q`, where `Q = f(G)`, `X` is the set of oriented edges of the
quotient of the tree by the kernel, and the stabilizers in `Q` of the points of `X` are conjugates in `Q` of the
groups `f(G_e)` (`free-kernel-tree-actions-embed-in-free-generalized-wreath`, with the last item of its proof). A
separable subgroup of `A` that lies in `Q` is separable in `Q`, and conjugates of separable subgroups are
separable. So it is enough to show:

*If `Q` has `P`, and `X` is a disjoint union of orbits `Q/H_i` with `H_i` separable in `Q`, then
`W = F(X) x| Q` has `P`.*

**Proof of this.** We use (c). Let `(u, q) != 1` be in `W`. If `q != 1`, project to `Q`. Let `q = 1`. Then `u` is a
nonempty reduced word in finitely many letters `x_1, ..., x_k`, which lie in finitely many orbits; let `I` be the
set of these orbits. For two different letters `g H_i` and `g' H_i` of the same orbit, `g^-1 g'` is not in `H_i`,
so there is a subgroup of finite index in `Q` that contains `H_i` and not `g^-1 g'`. Let `K_i` be the
intersection of these finitely many subgroups. Then different letters among the `x_j` have different images in
`Y`, the disjoint union of the finite sets `Q/K_i`, `i` in `I`. Map `F(X) x| Q` to `F(Y) x| Q` by
`g H_i -> g K_i` for `i` in `I`, all other letters to 1, and the identity on `Q`. This is a homomorphism. It maps
`u` to a reduced word of the same length, so `u` is not killed.

`Y` is finite. So the kernel `Q_0` of the action of `Q` on `Y` has finite index in `Q`, and `F(Y) x Q_0` is a
subgroup of finite index in `F(Y) x| Q`. By (a) and (b), `F(Y) x| Q` has `P`. ∎

**The test.** Let `g H g^-1` be a subgroup of `H`, and let `N` be a normal subgroup of finite index in `A`. In
`A/N` the images of `H` and `g H g^-1` have the same number of elements, so they are equal, and `H` is contained
in `g H g^-1 N`. If `H` is separable, so is `g H g^-1`, and then `g H g^-1` is the intersection of the sets
`g H g^-1 N`. So `H = g H g^-1`.

**The examples.** In `BS(1,2)` the element `a` conjugates `<c>` to the proper subgroup `<c^2>`, so `<c>` is not
separable. For the loop: let `f` be a homomorphism from `BS(1,2)` to a group `A`, injective on `<c>`. Then `f(<c^2>)` is conjugate to `f(<c>)` in `A` and properly contained in it, so by the test neither is
separable. ∎
