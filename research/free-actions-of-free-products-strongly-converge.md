---
rg: 2
id: free-actions-of-free-products-strongly-converge
kind: claim
title: "For finite groups G_1, ..., G_m, independent uniformly random FREE actions on N points give representations of G_1 * ... * G_m on the functions with sum 0 that converge strongly to the regular representation"
distinct_from:
  amenable-by-modular-has-strong-permutation-models: "That uses the case Z/2 * Z/3, due to Shen and Wu, and builds on it. This is the statement about random actions itself, for all finite factors."
---

**Theorem.** Let `m >= 2`, let `G_1, ..., G_m` be nontrivial finite groups, and let `L = G_1 * ... * G_m` be not amenable (that is, not `Z/2 * Z/2`). Let `N` run through the common multiples of the orders `|G_i|`. For each `i` choose a free action of `G_i` on `{1, ..., N}`, uniformly at random among all free actions, independently. Together they give an action of `L`. For each `z` in the group ring `C[L]` the norm of `z` on the functions with sum 0 tends to its norm on `l^2(L)`, in probability. (The proof does not use that `L` is not amenable.)

**Known before.** M. Barbieri and U. Jezernik (arXiv:2602.11905, Theorem 1.1) prove this for uniformly random actions that need not be free. There elements of finite order do have fixed points, typically about `N^(1/2)` for order 2. For free actions they name two earlier results: Bordenave and Collins (Annals of Mathematics 190, 2019) for matchings, that is `Z/2`, and Shen and Wu (arXiv:2511.02517, Theorem 4.8) for `Z/2 * Z/3`. We found no statement for other finite groups (three short searches on 16 December 2026).

**How it is proved.** The theorem of Barbieri and Jezernik is used as it stands. Their random action is changed only at the few points with a nontrivial stabilizer. The new action is uniformly random among the free ones. Far from the changed points nothing happens, and near them the action looks like `L` modulo a cyclic group.

**Status.** Proof in `free-actions-of-free-products-strongly-converge-proof`. It rests on the preprint of Barbieri and Jezernik, whose proof we did not check. One independent AI reader followed every step and found it correct ([review](../research-reviews/free-actions-of-free-products-strongly-converge-proof.md)). No human expert has checked it.
