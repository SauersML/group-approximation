---
rg: 2
id: free-group-shift-factors-count-like-full-shifts-proof
kind: route
title: Exchanging two edges of a finite graph does not change the count when both edges look like trees, and a tower of subgroups makes the limit exact
target: free-group-shift-factors-count-like-full-shifts
requires:
  - full-p-shift-over-rfrs-groups-is-direct-prime
---
Write `N(V) = |X(V)|` and let `S` be a free basis of `G`. A finite `G`-set is a finite set with one permutation for each `s` in `S`, any permutations. We draw it as a graph with labelled edges `v -> sv`.

**Facts.** The homeomorphism gives a bijection `A^V = X(V) x X'(V)`, for every `V`. So `N(V)` divides `|A|^|V|`, and the uniform measure on `A^V` goes to the uniform measure on `X(V)`. The symbol of `x` at a place `v`, written `x(v)`, depends only on the values of `a` in `A^V` in the ball of radius `r` around `v`. `X` is of finite type, and it has a `G`-fixed
point `x0`, which gives a constant colouring in `X(V)` for every `V`.

**Switching lemma.** Let `V'` arise from `V` by one exchange: for one `s`, edges `u -> u_1`, `w -> w_1` are replaced by `u -> w_1`, `w -> u_1`. Let `U` be the ball of radius `r + 1` around these four points, and `n(U, V)` the number of colourings in `X(V)` that equal `x0` off `U`. Then `N(V)/N(V') = n(U, V)/n(U, V')`. So:
- the ratio lies between `1/C` and `C`, where `C` depends only on `X`, `r` and the rank;
- it is 1 if the four points have disjoint tree-like neighbourhoods of a certain fixed radius `R` after the two edges are removed.

*Proof.* For uniform `a` in `A^V`, `1/N(V) = P(x = x0 everywhere) = P(x = x0 off U) P(x = x0 on U | x = x0 off U)`. For places off `U` the rule never reaches the four points. So the first factor is the same for `V` and `V'`. As `x` is uniform on `X(V)`, the second factor is `1/n(U, V)`. As `X` is of finite type and `x0` is allowed everywhere, `n(U, V)` depends
only on a bounded neighbourhood of `U`. In the tree-like case this neighbourhood is, for `V` and for `V'`, the disjoint union of two trees around an edge labelled `s`, with `U` in the same position. []

**Two pictures with few short cycles have nearly the same count.** Let `V_n`, `V'_n` be `G`-sets with `n` points in which, for every radius, all but `o(n)` points have tree-like neighbourhoods. Then `log N(V_n) - log N(V'_n) = o(n)`.
- *Overlay.* Renumber `V'_n` by a random permutation; `N` does not change. Let `W` be the graph with the edges of both. For every radius the expected number of points where `W` is not tree-like is `o(n)`: follow a reduced word in the edges of both graphs from a random point. A word that uses only one graph returns
  to its start at `o(n)` points by hypothesis. Take a word that uses both, cut into its segments in one graph each. Every point where it changes from one graph to the other is uniformly distributed, so the probability that some segment returns to its own start is `o(1)`. If none does, the random numbering makes the end of the word a new random point, up to probability
  `O(1/n)`, so the word returns to its start with probability `O(1/n)`. So such words close up at `o(n)` points in expectation. Fix a renumbering that is good for a slowly growing radius. Call the exceptional points bad.
- *The path.* Treat the `s` in `S` one after the other. Let `s` act as `g` on `V_n` and as `t` on `V'_n`. Let `(p_1, ..., p_k)` be a cycle of `t g^(-1)`, and `q_j = g^(-1)(p_j)`. So `g: q_j -> p_j` and `t: q_j -> p_(j+1)`. Step `j` replaces the edges `q_j -> p_1`, `q_(j+1) -> p_(j+1)` by `q_j -> p_(j+1)`, `q_(j+1) -> p_1`. After `k - 1` steps the cycle is done.
  At every moment all edges, except the one that ends in `p_1`, belong to `W`.
- *Good steps.* Suppose that `W` is tree-like with radius `4R` at `q_j` and at `p_1`, and that `p_1` is further than `2R + 3` from `q_j` in `W`. Without the two exchanged edges the present graph lies in `W`. The points `q_j`, `p_(j+1)`, `q_(j+1)` are joined in the tree-like part of `W` by the edges `q_j -> p_(j+1)` and `q_(j+1) -> p_(j+1)`, neither of which is
  present now. So the four points have disjoint tree-like neighbourhoods, and the step does not change `N`.
- *Bad steps.* Choose `p_1` not bad if the cycle allows it. Each `q_j` occurs once. So the number of bad steps is at most a constant times the number of bad points plus a constant times the number of cycles. Cycles with fewer than `m` points consist of points that are bad at radius `2m`, and there are at most `n/m` others. So for each `m` the number is at most
  `o(n) + const n/m`, hence `o(n)`. Each bad step changes `log N` by at most `log C`. []

So there is a number `b_0` with `(1/|V_n|) log N(V_n) -> log b_0` for every sequence as above; sequences with different numbers of points are compared by taking disjoint copies, since `N` is multiplicative on disjoint unions.

**The exact count.** Let `L` have finite index in `G`. `L` is free of finite rank, so it is RFRS. Take a tower `L = L_0 > L_1 > ...`. Restricted to `L`, `A^G` is the full shift over `L` with alphabet `A^[G:L]`, so item 1 of `full-p-shift-over-rfrs-groups-is-direct-prime` for `L` gives `|X^(L_i)| = |X^L|^[L:L_i]`. The `G`-sets `G/L_i` have, for every radius, tree-like neighbourhoods at all points for large `i`:
the stabilizer of a point is one of finitely many conjugates `g L_i g^(-1)`, `g` in a set of representatives of `G/L`, and each of these sequences decreases to 1. So

    log b_0 = lim (1/[G:L_i]) log |X^(L_i)| = (1/[G:L]) log |X^L|.

For `L = G` this says `b_0 = |X^G| = b`. So `|X^L| = b^[G:L]` for all `L`. Every finite `G`-set is a disjoint union of sets `G/L`, so `N(V) = b^|V|`.

**Sofic entropy.** For a free group every sofic approximation can be changed, for each group element at `o(n)` points, into a sequence of true `G`-sets as above. A fixed point of `X'` embeds `X` in `A^G`, and then `X` is the set of points fixed by a local rule `A^G -> X`. We take "`x` is fixed by it" as the rules of `X`. The same rule projects `A^V` onto `X(V)` and fixes `X(V)`. A colouring of `V` that obeys the rules of `X` except at `dn` points is moved by it into `X(V)` with at most `const dn` changes. So the number of
such colourings, up to small Hamming distance, is at most `N(V) exp(o(n))` as `d -> 0`: the topological sofic entropy is at most `log b`. The image of a uniform `a` in `A^V` is uniform on `X(V)`, and by locality its statistics are close to those of the measure on `X` with probability tending to 1. So the measure entropy is at least `log b`. The measure entropy is at most the topological one. []
