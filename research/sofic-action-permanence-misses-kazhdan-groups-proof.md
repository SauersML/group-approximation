---
rg: 2
id: sofic-action-permanence-misses-kazhdan-groups-proof
kind: route
title: A Kazhdan relation inside a group built by the operations fixes a vertex or dies in the quotient, so it descends to a smaller group
target: sofic-action-permanence-misses-kazhdan-groups
requires: []
---

**Sources.** [AD] is C. Anantharaman-Delaroche, *Cohomology of property T groupoids and applications*, https://arxiv.org/abs/math/0308158. All relations are countable and p.m.p., and null sets are ignored. A cocycle on `T` is a Borel map `c: T -> G` with `c(x,y) c(y,z) = c(x,z)`. Its kernel is the subrelation `{c = e}`. It is trivial if `c(x,y) = e` only for `x = y`; then for fixed `x` the map `y -> c(x,y)` is injective on the class of `x`. (++)

## 1. Three lemmas

Let `T` be a Kazhdan relation on `(Y, nu)`.

**Lemma 1.** If `A` has positive measure, then `T|A` is a Kazhdan relation. *Proof.* `T` and `T|A` are similar, and property (T) is invariant under similarity for ergodic relations ([AD], Proposition 5.1). If `T|A` had finite classes on a set of positive measure, then `T` would have a Borel set of positive measure that meets every class in at most one point; this is impossible for a p.m.p. relation with infinite classes. ∎

**Lemma 2.** Let `c: T -> G` be a cocycle with trivial kernel and `G -> (X, mu)` a p.m.p. action. Let `T'` be the relation on `Y x X` in which `(y,x)` and `(y',x')` are equivalent if `(y,y')` is in `T` and `x = c(y,y') x'`. Then almost every ergodic component of `T'` is a Kazhdan relation, and `c'((y,x),(y',x')) = c(y,y')` is a cocycle on it with trivial kernel. *Proof.* `T'` preserves `nu x mu`. For given `(y,x)` each `y'` in the class of `y` gives exactly one `x'`, so the classes are infinite, and `T'` is the semidirect product of the `T`-space `Y x X` with `T`. Almost every ergodic component is an invariant probability measure whose image in `Y` is `nu`, because `nu` is ergodic. So it is an ergodic measure preserving extension of `(Y, nu)`, and it has property (T) by [AD], Theorem 5.15(i). If `c(y,y') = e`, then `y = y'` and `x = x'`. ∎

**Lemma 3.** If `T` has a cocycle into `G` whose kernel has finite classes, then `G` is not in `K`. *Proof.* A relation with finite classes has a Borel set `A` that meets every class in exactly one point, and `A` has positive measure. The cocycle has trivial kernel on `T|A`, which is a Kazhdan relation by Lemma 1. ∎

## 2. Item 1

**Subgroups.** Clear from the definition.

**Haagerup groups.** Let `c: T -> H` be a cocycle with trivial kernel, `H` with the Haagerup property. By [AD], Theorem 5.31, there are a Borel map `t: Y -> H` and a finite subgroup `F` of `H` with `t(y) c(y,y') t(y')^(-1)` in `F`. Let `A` be a set of positive measure on which `t` is constant, `t = h`. Then `c` maps `T|A` into the finite set `h^(-1) F h`. By (++) the classes of `T|A` are finite, against Lemma 1.

**Measure equivalence.** Let `H` be in `K` and `G` measure equivalent to `H`. There is a standard measure space `(W, m)` with commuting free measure preserving actions of `G` and `H` that have fundamental domains of finite measure. Let `X` be a fundamental domain for `H`. Then `G` acts on `X`, preserving the finite measure: `g.x` is the point of `X` in the `H`-orbit of `gx`, and `g.x = a(g,x) g x` with `a(g,x)` in `H`. We have `a(gk, x) = a(g, k.x) a(k, x)`.

Suppose that `c: T -> G` is a cocycle with trivial kernel. Take `T'` on `Y x X` as in Lemma 2 and put `d((y,x),(y',x')) = a(c(y,y'), x')`. This is a cocycle: if `x' = c(y',y'').x''`, then `a(c(y,y'), x') a(c(y',y''), x'') = a(c(y,y''), x'')`. If `d = e` on a pair, then with `g = c(y,y')` we have `x = g x'` in `W`, so `g^(-1) x` is in `X`. For almost every `w` in `W` the set of `g` in `G` with `gw` in `X` is finite, because the sum over `g` of `1_X(gw)`, integrated over a fundamental domain of `G`, is `m(X)`. By (++) for `c`, the kernel of `d` has finite classes almost everywhere, hence on almost every ergodic component of `T'`. By Lemmas 2 and 3 `H` is not in `K`, a contradiction.

**Trees.** Let `G` act without inversions on a countable tree with vertex set `V`, with vertex stabilizers in `K`. The tree has a `G`-invariant orientation. Suppose that `c: T -> G` is a cocycle with trivial kernel. Then `T` acts on the bundle `Y x V` of oriented trees by `(y,y')(y',v) = (y, c(y,y') v)`. By [AD], Theorem 5.24(ii), there is an invariant section, that is, a Borel map `f: Y -> V` with `f(y) = c(y,y') f(y')`. (This is Theorem 4.2 of Adams and Spatzier. A direct argument: fix a vertex `v_0`. The function `d(v_0, c(y,y') v_0)` on `T` is conditionally negative definite, so by [AD], Theorem 5.22, it is bounded on `T|E` for some `E` of positive measure. For `y` in `E` the set of all `c(y,y') v_0`, `y'` in `E` equivalent to `y`, is bounded, and its center is a vertex or the midpoint of an edge; in the second case take the source of the edge. This choice is equivariant and extends to the saturation of `E`.) Let `f` be constant, equal to `v`, on a set `A` of positive measure. Then `c` maps `T|A` into the stabilizer of `v`, with trivial kernel, and `T|A` is a Kazhdan relation. So the stabilizer is not in `K`, a contradiction.

**Extensions with Haagerup quotient.** Let `N` be normal in `G`, `N` in `K`, and `Q = G/N` with the Haagerup property. Suppose that `c: T -> G` is a cocycle with trivial kernel. Apply [AD], Theorem 5.31, to the composition with `G -> Q`. As above there are a set `A` of positive measure and a finite subgroup `F` of `Q` such that `c` maps `T|A` into the preimage `G'` of `F`. So `G'` is not in `K`. But `N` has finite index in `G'`, so `G'` is measure equivalent to `N` and is in `K`. This is a contradiction.

**Treeable groups.** Let `G` have a free p.m.p. action on `(X, mu)` whose orbit relation has a treeing. Suppose that `c: T -> G` is a cocycle with trivial kernel. Take an ergodic component of `T'` on `Y x X` as in Lemma 2. Equivalent points `(y,x)` and `(y',x')` have the same orbit `Gx = Gx'`. Let `Z` be the bundle whose fiber over `(y,x)` is the orbit `Gx` with the tree given by the treeing; `T'` acts on it by the identity maps `Gx' = Gx`. By [AD], Theorem 5.24(i), there is an invariant section of vertices or of edges. So there is a Borel choice of a set `P(y,x)` of one or two points of `Gx` that depends only on the `T'`-class. Choose a Borel map `h` into `G` with `h(y,x) x` in `P(y,x)`, and a set `A` of positive measure on which `h` is constant. If `(y,x)` and `(y',x')` are equivalent points of `A`, then `h x'` is in `P(y,x)`. So for given `(y,x)` there are at most two possible `x'`. Since the action is free, `x'` determines `c(y,y')`, and by (++) it determines `y'`. So the classes of `T'|A` have at most two points, against Lemma 1.

## 3. Item 2

`K` contains the amenable groups, which have the Haagerup property, and the treeable groups. It is closed under subgroups and measure equivalence, and under extensions with amenable quotient. An amalgam or an HNN extension acts without inversions on its Bass-Serre tree, and the vertex stabilizers are conjugates of the factors or of the base group.

Let `G` be the union of an increasing sequence of subgroups `G_n`, all in `K`. Take the graph with vertex set the disjoint union of the sets `G/G_n` and an edge from `gG_n` to `gG_(n+1)` for all `g` and `n`. Every vertex has exactly one neighbor on the next level. So there is no cycle, because a vertex of lowest level in a cycle would have two such neighbors. The graph is connected, because `g^(-1)h` lies in some `G_k`. So it is a countable tree. `G` preserves the levels, so it acts without inversions, and the stabilizers are conjugates of the `G_n`. Hence `G` is in `K`.

So `K` contains the smallest such class, which is `S_0`.

## 4. Item 3

Let `H` be an infinite group with property (T); it is countable. Its Bernoulli shift on `[0,1]^H` is essentially free and ergodic, so the orbit relation is ergodic with infinite classes, and it is isomorphic to the groupoid of the action. It has property (T) by [AD], Corollary 5.16(i). The map `c(x,y) = g` for `x = gy` is a cocycle into `H` with trivial kernel. So `H` is not in `K`.

If `G` is in `S_0`, then every group measure equivalent to `G` and every subgroup of such a group is in `S_0`, hence in `K`, so it is not infinite with property (T). ∎
