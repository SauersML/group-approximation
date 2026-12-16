---
rg: 2
id: quasirandom-groups-need-large-matrix-blocks
kind: claim
artifacts: [research/artifacts/matrix-scores/one-neuron.c, research/artifacts/matrix-scores/one-neuron.txt]
title: Averages of traces of products of three k x k matrices with bounded cubes miss the multiplication table of a finite group by a fixed amount, however many matrices are averaged, unless k is at least of the order of the smallest dimension of a nontrivial irreducible representation
---
**Setting.** `G` is a finite group with `n >= 2` elements. `D` is the smallest and `d_max` the largest dimension of a nontrivial irreducible complex representation. `tr` is the normalized trace on `k x k` matrices and `|A| = (A*A)^(1/2)`. A *score* of block size `k` and weight `W` is a function

`s(x,y,z) = E_i tr(A^i_x B^i_y C^i_z)` on `G x G x G`,

where `i` runs through a probability space (its size is the *width*), all `A^i_x, B^i_y, C^i_z` are complex `k x k` matrices, and `E_i tr|A^i_x|^3 <= W^3`, `E_i tr|B^i_x|^3 <= W^3`, `E_i tr|C^i_x|^3 <= W^3` for every `x`. The *table* is `T(x,y,z) = 1` if `xyz = 1` and `0` otherwise.

**Claim.** Put `theta = (n/(n-1)) W^3 (k/D)^(1/2)`.

1. *(Floor at every width.)* Every score of block size `k` and weight `W` has `max |s - T| >= (1 - theta)/2`.
2. *(In the mean.)* It also has `||s - T||_2 >= (1 - theta) ||T - 1/n||_2`, where `||.||_2` is the root mean square over all triples. The component of `s` along `T - 1/n`, which is what distinguishes the table from a constant, is at most `theta` times `T - 1/n`.
3. *(Price.)* So an exact fit `s = T` needs `W^3 >= (1 - 1/n) (D/k)^(1/2)`. Conversely, there is an exact fit of finite width with `W^3 <= (2 d_max/k)^(1/2)` if `k <= d_max`, and with `W = 1` if `k >= d_max`. (An exact fit always has `W >= 1`.)
4. *(Memorising.)* Giving every triple with `xyz = 1` a block of its own fits exactly with `k = 1` and `W^3 = n`.

**What it says.** At bounded weight, width cannot replace block size. If `d_max` is at most a constant times `D`, as for the groups `PSL_2(q)`, the price of the table in blocks of size `k <= d_max` is `(D/k)^(1/2)` up to a constant factor. More blocks do not lower it. For bounded `k` and `W` and `D -> infinity` the error tends to at least `1/2`, which is what the constant score `1/2` achieves: nothing is learned.

**Example.** For the alternating group `A_5` (`n = 60`, `D = 3`) and numbers instead of matrices (`k = 1`) with `W = 1`, the error is at least `0.206` for some triple, at every width. An exact fit with numbers costs `W^3 >= 1.70`; averaging over matrix coefficients of all irreducible representations costs `2.44` (see the proof); memorising costs `60`. A cyclic group of order 60 has an exact fit with `k = 1` and `W = 1`, by characters.

**How sharp it is.** (Numerical, not part of the claim.) For `k = 1` and `W = 1`, the component of `s` along `T - 1/n` is largest for the translates of one triple of functions on `G`: Hölder's inequality over `i` gives one direction, averaging over translations the other. A search over such triples finds the values `0.551`, `0.534`, `0.433`, `0.409` for `A_5`, `PSL_2(7)`, `A_6`, `PSL_2(11)`, where the bound `theta` is `0.587`, `0.581`, `0.449`, `0.448`. The functions found have 95 to 100 percent of their mass in the irreducible representations of dimension `D`.

**Infinite groups.** For a countable group that is not hyperlinear no block size suffices at weight `W = 1`: `matrix-scores-fit-a-group-iff-hyperlinear`.

**Known before.** Checked 16 December 2026 (web search, this repository). The lower bound is the mixing inequality of Gowers (*Quasirandom groups*, 2008) and Babai, Nikolov and Pyber (2008), for matrix-valued functions. Morwani, Edelman, Oncescu, Zhao and Kakade ([arXiv:2311.07568](https://arxiv.org/abs/2311.07568), Theorem 9) find the exact optimum of a related problem for networks with one hidden layer (a margin, with an `L_(2,3)` norm, for certain groups with real representations); the sum of `d^(5/2)` in their formula, divided by `n`, is up to a constant the value of the exact fit in the proof here for `k = 1`. Huh, Horesh and Jeong ([arXiv:2511.23152](https://arxiv.org/abs/2511.23152)) treat exact fits by one large block and another cost, and show that the cheapest is the regular representation. We found no earlier statement on block size against width, or on a floor for approximate fits.
