---
rg: 2
id: tree-stable-properties-survive-higman-embedding-proof
kind: route
title: Read the Aanderaa-Cohen construction as a short chain of trees
target: tree-stable-properties-survive-higman-embedding
requires:
  - aanderaa-cohen-tower-subgroups-are-decidable
---

**Source of the construction.** M. Chiodo and R. Vyas, *Torsion, torsion length and finitely presented groups*, https://arxiv.org/abs/1604.03788v3, Sections 4.1 and 4.2, after D. E. Cohen's book and Aanderaa-Cohen. We use their notation and their step (22): `H_3` is finitely presented and contains `C`.

## Item 1: the chain

Let `C` have `n` generators.

| Group | How it is made |
|---|---|
| `Z` | HNN extension of the trivial group |
| `Z^2` | HNN extension of `Z` with the identity of `Z` |
| `K = Z^2 * Z` | free product |
| `K_M` | HNN extension of `K` with finitely many stable letters `r_i, l_j` |
| `C x F_n` | HNN extension of `C` with `n` stable letters, each with the identity of `C` |
| `H_1 = K_M * (C x F_n) * Z` | free product |
| `H_2` | HNN extension of `H_1` with one stable letter `p` |
| `H_3` | HNN extension of `H_2` with finitely many stable letters `a_i, k` |

Each line is a tree step, and each group is finitely generated. The edge groups of `H_2` need not be finitely generated. Put `H = H_3`.

## Item 2: the criterion

**HNN extensions lie in amalgamated products** (the argument of Higman, Neumann and Neumann). Let `G` be a group, `f : A -> B` an isomorphism between subgroups, and `G* = <G, t : t a t^-1 = f(a), a in A>`. In `K = G * <u>` the subgroups `G` and `u^-1 A u` generate their free product `U`. In `L = G * <v>` the subgroups `G` and `v^-1 B v` generate their free product `V`. There is an isomorphism `U -> V` that is the identity on `G` and sends `u^-1 a u` to `v^-1 f(a) v`. Let `Q = K *_{U = V} L`, and `t = v u^-1` in `Q`. Then

```text
t a t^-1 = v (u^-1 a u) v^-1 = v (v^-1 f(a) v) v^-1 = f(a),
```

so there is a homomorphism `G* -> Q`. It is injective. Take a reduced word `g_0 t^{e_1} g_1 ... t^{e_k} g_k` with `k >= 1` and every `e_i = 1` or `-1`, and write `t = v u^-1` and `t^-1 = u v^-1`. Cut it into pieces that lie by turns in `K` and in `L`:

```text
t g t    = v | u^-1 g | v | u^-1          t^-1 g t^-1 = u | v^-1 g | u | v^-1
t g t^-1 = v | u^-1 g u | v^-1            t^-1 g t    = u | v^-1 g v | u^-1
```

(`g_0` goes to the first piece and `g_k` to the last one). No piece lies in `U` or `V`:

- a piece with a single letter `u^±1` or `v^±1` has exponent sum `1` or `-1` in this letter, and in `U` and `V` all exponent sums are 0;
- `u^-1 g u` lies in `U` only if `g` is in `A`, and `v^-1 g v` lies in `V` only if `g` is in `B`, by the normal form in a free product. In a reduced word this does not happen at these places.

So the image is a product of at least two pieces by turns outside the amalgamated subgroup, and it is not trivial.

**The chain.** Let `P` be as in item 2, and let `C` have `P`. The trivial group has `P`, as a subgroup of `Z`. Free products are amalgamated products over the trivial group. If `G` is finitely generated and has `P`, then `K` and `L` are finitely generated and have `P`, so `Q` has `P`, and so has its subgroup `G*`. An HNN extension with several stable letters is made with one after the other, and the groups on the way are finitely generated. So all groups in the chain have `P`.

## Item 3: rigid subgroups

Let `S <= H` have property FA. It acts on the Bass-Serre tree of the last tree step, so a conjugate of `S` lies in a vertex group. This conjugate has property FA again. We go down the chain. At the end a conjugate of `S` lies in `C` or is trivial. All groups of the chain on this way are subgroups of `H`, so the conjugations are made in `H`. Finite groups have property FA (Serre).

## Item 4: dimension

For a graph of groups, `cd` of the fundamental group is at most the maximum of `cd` of the vertex groups and `1 + cd` of the edge groups. The same holds for the geometric dimension, by gluing mapping cylinders. We write only `cd`. If `cd C` is infinite, there is nothing to prove.

- `cd K = 2`, so `cd K_M <= 3`. `cd (C x F_n) <= cd C + 1`. So `cd H_1 <= max(3, cd C + 1)`.
- The edge groups of `H_2` are free (step (11)). So `cd H_2 <= max(2, cd H_1) <= max(3, cd C + 1)`.
- The edge groups of `H_3` are isomorphic to `A` or to `A_+` (steps (15) and (20)). By steps (16) and (19) these are HNN extensions, with stable letter `p`, of the groups `<t, x, d, b>` and `<U, d, b>`, and their edge groups are free, because they lie in the edge groups of `H_2`.
  - `<t, x, d, b>` is free, because `<t, x>` is free in `K = <x, y : [x, y]> * <t>`.
  - `<U, d, b> = T'_M * <d> * F(b)`. Here `T'_M` is the HNN extension of the free group `T_M` with stable letters `r_i, l_j` and free edge groups; this uses that `T_M` is good in `K`, which is proved in Section 3 of [aanderaa-cohen-tower-subgroups-are-decidable-proof](aanderaa-cohen-tower-subgroups-are-decidable-proof.md). So `cd T'_M <= 2`.
  - So `cd A <= 2` and `cd A_+ <= 2`, and `cd H_3 <= max(3, cd H_2) <= max(3, cd C + 1)`.

**Two generators.** By Higman, Neumann and Neumann a group `H` with `m` generators embeds in a group with two generators, an HNN extension of `H * F_2` over a free group of rank `m + 1`. If `H` is finitely presented, so is this group. The step does not raise the bound, because its edge groups are free, and it is again a tree step. So items 1 to 3 also stay true.

## The examples

- *Torsion-free*: a finite subgroup of an amalgamated product is conjugate into a factor.
- *Finite cohomological dimension*: the inequality above.
- *Finite asymptotic dimension*: G. Bell and A. Dranishnikov, https://arxiv.org/abs/math/0111087v2, Theorem 1': for a finite graph of groups with finitely generated vertex groups of asymptotic dimension at most `n` the bound is `n + 1`.
- *Property A*: R. Willett, https://arxiv.org/abs/math/0612492v2, Theorem 2.3.11. For discrete groups it is the same as exactness.
- *Coarse embeddability into Hilbert space*: M. Dadarlat and E. Guentner, Trans. Amer. Math. Soc. 355 (2003), 3253-3275 (amalgamated products are in the abstract; we did not read the paper).
- *Finite decomposition complexity*: E. Guentner, R. Tessera and G. Yu, Groups Geom. Dyn. 7 (2013), 377-402, the theorem in the introduction.
- *Baum-Connes with coefficients*: H. Oyono-Oyono, K-Theory 24 (2001), 115-134, Theorem 1.1, as quoted by W. Lück and H. Reich, https://arxiv.org/abs/math/0402405v1, Section 5.4.6: for a countable group that acts on a tree without inversion it holds if and only if it holds for the vertex stabilizers. It passes to subgroups; and for amalgamated products this gives the last condition.
