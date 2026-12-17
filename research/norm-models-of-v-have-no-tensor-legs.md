---
rg: 2
id: norm-models-of-v-have-no-tensor-legs
kind: claim
title: "Thompson's V has no operator-norm models in which the leaves of a tree are independent tensor factors that the group permutes, at any error below the largest possible one"
distinct_from:
  thompson-v-mf-models-overlap-disjoint-involutions: that is the exact rank rule for all models of V; this applies the same comparison (one swap against two disjoint swaps) to a natural way of building models, and finds that it never works, for any size of the factors.
---

**Proved by hand by an AI agent; a second AI agent has read the proof and found it correct. No human expert has read it.** Proof: `norm-models-of-v-have-no-tensor-legs-proof`.

**The construction that is excluded.** An element of `V` is a pair of binary trees with the same number of leaves and a permutation of the leaves. So one would like to have spaces `H_k` (states with `k` roots) with
- `H_k = L^(⊗k) ⊗ F_k`, where `L` has finite dimension `l >= 2`, `F_k` is finite-dimensional, and permutations of the roots permute the factors `L`;
- a unitary "expansion" that replaces one root by its two children, `L ⊗ F_k -> L ⊗ L ⊗ F_(k+1)`, such that expansions of different roots commute up to a small error.

Such data give near-representations of `V` on `H_1`: expand along the first tree, permute, contract along the second tree.

**Theorem.** Let `W : L^(⊗2) ⊗ F_2 -> L^(⊗4) ⊗ F_4` be ANY unitary map, with `l >= 2`. Let `s` exchange the two factors on the left, and let `s'` exchange the two pairs (1,2) and (3,4) on the right. Then `||W s W^* - s'|| = 2`, the largest possible value.

If `W` expands both roots, `W s W^*` should be close to `s'`. So the error isn't small, it's maximal, for every `l`.

**In the average norm the obstacle disappears:** the two ranks differ by about a fraction `1/(2l)` of the dimension. The explicit finite models in "Thompson's groups are sofic" (Chaudkhari, Juschenko, Muliarchyk, arXiv:2610.25415) live with an error of this kind.

**What is not excluded.** Models in which two roots can never be in the same state. The exact rule is in `thompson-v-mf-models-overlap-disjoint-involutions`: a swap of two disjoint cylinders and a product of two such swaps have `-1` eigenspaces of the same dimension.
