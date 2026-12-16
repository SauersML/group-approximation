---
rg: 2
id: independent-permutation-characters-force-cyclic-proof
kind: route
title: "Permutation characters see only cyclic subgroups, and on these they form a triangular matrix"
target: independent-permutation-characters-force-cyclic
requires: []
---
This is the proof of M. Brescia, E. Ingrosso and M. Trombetti ([arXiv:2608.16957v1](https://arxiv.org/abs/2608.16957v1)), in our words.

An element `g` fixes `xH` if and only if `x^-1 g x` is in `H`, that is, if `x^-1 ⟨g⟩ x ≤ H`. So `π_H(g)` depends only on the conjugacy class of the cyclic subgroup `⟨g⟩`. Let `c` be the number of these classes. The span of all `π_H` has dimension at most `c`.

Let `C_1, ..., C_c` be representatives of the classes of cyclic subgroups with `|C_1| ≤ ... ≤ |C_c|`, and let `g_j` generate `C_j`. If `π_(C_i)(g_j) ≠ 0`, then a conjugate of `C_j` lies in `C_i`. So `|C_j| ≤ |C_i|`, and if the orders are equal, `C_i` and `C_j` are conjugate and `i = j`. Hence the matrix of the numbers `π_(C_i)(g_j)` is triangular. Its diagonal entries are not 0, because `g_i` fixes the coset `C_i`. So the `π_(C_i)` are linearly independent, and the dimension is `c`.

If all `π_H`, one for each class of subgroups, are linearly independent, then the number of classes of subgroups is at most `c`. So every subgroup is cyclic, also `G` itself. Conversely, if `G` is cyclic, all subgroups are cyclic, and the characters are the `π_(C_i)`. ∎
