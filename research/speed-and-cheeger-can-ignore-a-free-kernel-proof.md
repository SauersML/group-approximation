---
rg: 2
id: speed-and-cheeger-can-ignore-a-free-kernel-proof
kind: route
title: "Let the kernel ride along with the quotient; count edges in forests; find a deleted block with positive frequency"
target: speed-and-cheeger-can-ignore-a-free-kernel
requires: []
---

Generating sets are finite and symmetric. `|g|` is the word length. The simple random walk is `x_n = s_1 ... s_n` with independent uniform `s_i` in `S`. The image `S'` of `S` is counted with multiplicity, so the image of the walk is the walk of the image. In the two examples of parts 1 and 2 all multiplicities are equal, and nothing changes if `S'` is taken as a set. In the general statements of part 2 and in part 3 the multiplicity is needed. For example, let `A = Z/2 x Z/17` with the generators `(1,j)`, `j` in `Z/17`, and `K = Z/17`. Syllables of `A` have length at most 2, and only 2 of the 19 generators are the letters `z, z^-1`, so the speed of `A * Z` is at most `6/19`. The image of the generators as a set gives the 3-regular tree, with the larger speed `1/3`.

## 1. Speed

`S = S_0 x T_0` with `S_0 = {a, a^-1, b, b^-1}` and `T_0 = {1, t, t^-1, u, u^-1}`. It is symmetric. It contains `(s,1)` for `s` in `S_0`, and `(s,1)^-1 (s,v) = (1,v)`, so it generates `G`.

**Length.** If `|n| <= |q|`, then `|(q,n)| = |q|`. The length is at least `|q|` because the first coordinate moves by one letter in each step. For the other direction write `q` as a word of `|q|` letters and `n` as a product of `|q|` elements of `T_0`, filled up with the element 1. Pair them.

**Walk.** Write `x_m = (q_m, n_m)`. The coordinates are independent walks. `|q_m|` goes up with probability 3/4 and down with probability 1/4 away from the identity, so `|q_m|/m -> 1/2` almost surely. `n_m` rests with probability 1/5 and otherwise makes a step of the same kind, so `|n_m|/m -> (4/5)(1/2) = 2/5` almost surely. Hence almost surely `|n_m| <= |q_m|` for all large `m`, and then `|x_m| = |q_m|`. Since `|x_m|/m <= 1`, the expectations converge too. So `sigma(G,S) = 1/2`, which is also the speed of the walk `q_m` on `G/N`.

*Remark.* The same proof works for every group `Q` with positive speed and every finitely generated group `N`, if weights are allowed: take the product of the step distribution of `Q` with a step distribution on `N` that rests with a large enough probability.

## 2. Cheeger constant

`T` consists of `(a,1), (a,t), (b,1), (b,u)` and their inverses. It generates `G`.

**Upper bound.** `(a,1)` and `(a,t)` generate the group `<a> x <t>`, a copy of `Z^2`. For `X_L = {(a^i, t^j) : 0 <= i, j < L}` all but `O(L)` of the `4 L^2` edges with these labels stay inside `X_L`. The other `4 L^2` edges leave it. So the share of edges that leave is `1/2 + O(1/L)`, and `phi(G,T) <= 1/2`.

**Lower bound.** Let `X` be a finite nonempty subset of `G`. The elements `(a,1), (b,1)` are free generators of a free group. The edges with these labels therefore form a forest on `X`, with fewer than `|X|` edges. The same holds for `(a,t), (b,u)`: they are free generators, because their first coordinates are. So fewer than `2|X|` edges lie inside `X`. Each of them is counted from both ends. Hence more than `8|X| - 4|X| = 4|X|` edges leave `X`, and `phi(G,T) >= 1/2`.

**Quotient.** In `G/N = <a,b>` with its four generators a finite set `X` spans a forest, so more than `4|X| - 2|X|` edges leave it, and long paths come close to this. So `phi = 1/2`. Counting each generator twice does not change the ratio.

**Amenable kernels.** Let `N` be amenable and `Q = G/N`. Choose representatives `r(q)`. For `s` in `S` with image `s'` we have `r(q) s = c(q,s) r(q s')` with `c(q,s)` in `N`. Given a finite set `Y` in `Q`, only finitely many `c(q,s)` with `q` in `Y` occur. Take a finite set `F` in `N` that is almost invariant under right multiplication by them, and `X = {n r(q) : n in F, q in Y}`. The share of edges leaving `X` is as close as we like to that of `Y`. So `phi(G,S) <= phi(Q,S')`.

**Quotients in general.** The inequality `phi(G,S) >= phi(Q,S')` holds for every `N`. For a finite set `X` in `G` let `f(q)` be the number of points of `X` over `q`. Among the pairs `(x,s)` with `x` in `X` over `q`, at least `max(f(q) - f(q s'), 0)` have `x s` outside `X`. Let `Y_j` be the set where `f >= j`. The sum of `max(f(q) - f(q s'), 0)` over all pairs `(q,s)` is the sum over `j` of the number of pairs that leave `Y_j`, so it is at least `phi(Q,S') |S| (|Y_1| + |Y_2| + ...) = phi(Q,S') |S| |X|`.

**A case where it is strict.** Suppose that a symmetric subset `R` of `S` lies in `N` and generates a nonamenable group. The edges with labels in `R` leave `X` at least `phi(<R>,R) |R| |X|` times. The other edges leave `X` at least `phi(Q,S') |S| |X|` times by the argument just given, because labels in `R` do not move `q`. So `phi(G,S) >= phi(Q,S') + phi(<R>,R)|R|/|S|`.

## 3. Free products

Let `A` be a nontrivial group with generating set `S_A`, `Gamma = A * <z>`, with generating set `U = S_A` together with `z, z^-1`. Let `M` be a nontrivial normal subgroup of `Gamma`, `pi : Gamma -> Gamma/M` the projection, and `w_n` the walk on `Gamma`. Lengths in `Gamma/M` are taken with respect to the image of `U`.

**A good element of `M`.** Every element of `Gamma` has a normal form, an alternating product of nontrivial syllables from `A` and from `<z>`. Its length is the sum of the lengths of the syllables. `M` contains an element `k != 1` whose normal form begins and ends with a syllable from `A`. To see this take `g != 1` in `M`. If `g` lies in `A`, take `k = g`. If `g` is a power of `z`, take `k = a g a^-1` with `a != 1` in `A`. Otherwise `z^m g z^-m` begins and ends with a power of `z` for large `m`, and we take `k = a z^m g z^-m a^-1`.

**Lengths.** Suppose that the normal form of `w` contains `c` disjoint blocks, each equal to the normal form of `k` and each a union of whole syllables. Delete them. The image in `Gamma/M` does not change, because `k` lies in the normal subgroup `M`. So

  `|w| - |pi(w)| >= c |k| >= c`.   (1)

**Frequency.** Let `r = |k|` and `L = r + 2`. For a multiple `i` of `L` let `D_i` be the event that

- (past) the normal form of `w_i` does not end in a negative power of `z`,
- (now) the next `L` steps spell `z k z`, with a fixed word of length `r` for `k`,
- (future) the walk `v_m = s_{i+L+1} ... s_{i+L+m}`, `m >= 0`, never visits `z^-1`.

These three use different steps, so they are independent. The automorphism of `Gamma` that fixes `A` and inverts `z` preserves the walk, so ending in a negative power is as likely as ending in a positive one, and the past condition has probability at least 1/2. The second has probability at least `|U|^-L`. The third has a probability `p > 0`: `Gamma` contains a free group of rank two, so the walk is transient. If it visited `z^-1` with probability one, then by the same symmetry it would visit `z` with probability one, and from there, by translation, return to 1 with probability one, against transience.

Suppose `D_i` happens and `n = i + L + m` with `m >= 0`. A path from 1 to an element whose normal form begins with a negative power of `z` must pass through `z^-1`. So `v_m` does not begin with a negative power of `z`, and `z v_m` begins with a positive one. Hence the normal form of `w_n` is that of `w_i z`, then that of `k`, then that of `z v_m`. So `w_n` has a block `k` directly after the prefix `w_i z`. If `D_i` and `D_j` both happen with `i < j`, then `j >= i + L`, and by the same reasoning `w_j z` begins with `w_i z`, then `k`, then a positive power of `z`. So the block that belongs to `j` begins after the end of the block that belongs to `i`. Different `i` give disjoint blocks.

Hence the expected number of disjoint blocks in `w_n` is at least `(n/L - 2) p / (2 |U|^L)`. By (1), after division by `n`,

  `sigma(Gamma) - sigma(Gamma/M) >= p / (2 L |U|^L) > 0`.

**The case used below.** If `K` is a nontrivial normal subgroup of `A` and `M` is the normal subgroup of `Gamma` generated by `K`, then `Gamma/M = (A/K) * <z>`. This `M` is a free product of infinitely many conjugates of `K`, so it is not finitely generated, and this case is not covered by the conjecture.

## 4. Continuum many speeds

Let `H` be the group of matrices

```
1  f  h
0 t^m g
0  0  1
```

with `f, g, h` in `F_2[t, t^-1]` and `m` an integer (P. Hall). It is generated by `d = diag(1,t,1)` and the two matrices `e_1 = 1 + E_12`, `e_2 = 1 + E_23` of order two: conjugation by powers of `d` gives `1 + t^i E_12` and `1 + t^j E_23`, and their commutators are `1 + t^(i+j) E_13`. The matrices `c_i = 1 + t^i E_13` are central, and they are a basis of a vector space `C` over the field with two elements.

Number the rational numbers as `q_i`, `i` in `Z`. For real `x` let `V_x` be the span of all `c_i` with `q_i < x`. It is central, hence normal. Put `A_x = H/V_x` and `Gamma_x = A_x * Z`, with the six generators `d, d^-1, e_1, e_2, z, z^-1`. For every `x` these six are pairwise different, because `V_x` changes only the entry `h`, and `d, d^-1, e_1, e_2` differ from each other and from 1 already in `f, m, g`. If `x < x'`, then `V_x` is properly contained in `V_x'`, because there are rational numbers in between. So `A_x'` is the quotient of `A_x` by a nontrivial normal subgroup, and part 3 in its last case gives `sigma(Gamma_x) > sigma(Gamma_x')`.
