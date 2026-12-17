---
rg: 2
id: gain-of-a-second-peak-is-local
kind: claim
title: "In a random labelling of the torus, the gain from a second peak at distance r is decided in a box of side 4r, up to a cost of order r in the exponent; the box remembers only loads on its boundary and roads through the outside"
---

**In plain words.** Take a random labelling of a large torus with one peak, and ask how much more likely it becomes if a second peak is allowed at distance `r`. The answer is a number of the form `e^(gain)`. These lemmas say that the gain is a local quantity: one can cut a box of side about `4r` out of the torus and look only there. The cut changes the gain by at most a constant times `r`. The box must remember two things about the outside: how much territory hangs on each boundary vertex, and how fast one can travel through the outside. They are tools for the open question `two-peaks-of-a-random-labelling-are-at-linear-distance` and do not answer it.

## Setting

As on the page `labellings-with-few-peaks-grow-in-balance`: `n x n` torus, `N = n^2`, weights `w_v > 0`, passage times `T_v = T^S_v(w)`, `U = sum_v T_v`, `H(S)` the integral of `e^(-U)`, which is the probability that all peaks lie in `S` (Lemma 2.1 of Yitzchak Shmalo, [Twin peaks of a random labelling are almost linearly separated](https://doi.org/10.5281/zenodo.24943930)), `Q_S` the law with density `e^(-U)/H(S)`, and `s_v` the size of the subtree of `v` in the earliest-neighbour forest.

**Loaded boxes.** Let `B` be a box with boundary ring `W`. For loads `lam_b >= 0` on `W` and road costs `P(b,b')` in `(0, oo]`, and `S` in the inside of `B`, let `H_{lam,P}(S)` be the integral over the weights in `B` of `exp(-sum_{v in B} T_v - sum_{b in W} lam_b T_b)`, where `T` is the passage time in `B` with extra roads from `b` to `b'` at cost `P(b,b')`, to which the weight of `b'` is added as for every step.

## Statements

`C` is an absolute constant, not always the same.

1. **Bounded energy in every box.** For every box `B` of side `r` with `C log n <= r <= n/2` and `S` of at most two vertices,

       Q_S( sum_{v in B} log2 s_v >= C r^2 ) <= e^(-r^2).

   So in every box of this size a typical vertex feeds only boundedly many others.

2. **Locality.** For `C log n <= r <= n/8` and `z != 0` at distance at most `r` from 0,

       log H({0,z})/H({0}) <= sup log H_{lam,P}({0,z})/H_{lam,P}({0}) + C r.

   The supremum is over boxes of side between `2r + 2` and `4r` that contain 0 and `z` in the inside, over all `P`, and over loads with `sum_b lam_b = N - |B|` and `sum_b log(1 + lam_b) <= C |W|`.

3. **An exact exchange.** Let `G_1, G_2` be finite graphs with a common part `V`. Call a vertex of `V` inner if it has the same neighbours in both graphs and they lie in `V`. Let `S_1, S_2` agree in `V`, and let `z` be an inner vertex in neither. Let the vertices of the source sets have time 0. Then there is a rule that assigns to each pair of families of times on `G_1` and `G_2` a set `D` in `V` that contains `z`, such that exchanging the two families on `D`, whenever `D` has only inner vertices, maps the pairs valid for `(S_1 + z, S_2)` one-to-one onto those valid for `(S_1, S_2 + z)`, with the same `D`, and keeps the measure. So, with `H_C` as in item 10 of the other page, for each graph,

       H_{S_1 + z} H'_{S_2} (1 - q) = H_{S_1} H'_{S_2 + z} (1 - q'),

   where `q, q'` are the probabilities that `D` is not inner, before and after.

4. **Release of a trunk.** Let `U = sum_v m_v T_v` with masses `m_v >= 0`, `s_v` the mass at and below `v`, `b` not in `S`, `L >= 1` and `q >= 2`. Let `Omega` be the event that the tree path to `b` has, above `b`, `L` vertices in a row with `s_v <= (1 + 1/q) s_b`. Then

       log H(S + b)/H(S) >= L log(q/3) - log(4N) + log Q_S(Omega).

   In words: a long branch that feeds almost only one distant territory is a waste, and a second peak at its end saves `log q` for each of its vertices.

5. **The price of a ring.** Let `L >= 1`, and let `G(n)` be the maximum of `log H({x,b})/H({x})` over `b`. Suppose that for every `x`, with `Q_{x}`-probability at least `1/2`, there is a connected set `A` that contains `x` and a closed ring around `x` at distance between `n/8` and `n/4`, with `|A| <= C n` and

       sum_{v in A} (4 + 2 log(1 + N w_v)) <= L n.

   Then `G(n) >= c n/(1 + log L)` for large `n`, where `c > 0` depends only on `C`. Vertices with weights of ordinary size give `L` of order `log n`, and so the known bound `c n/log log n`. A bounded `L` would give `c n`. We cannot prove that a ring with bounded `L` exists.

6. **One heavy vertex.** Let `B` be a box of side at most `n` without outer roads, 0 a vertex of `B`, `m_v >= 1` masses, `U = sum_{v in B} m_v T_v`, and `H(S)` the integral of `e^(-U)` over the weights in `B`. One vertex `b != 0` has mass `1 + lam`; the masses of all others are fixed and, plus 1, add up to at most `M`. Let `g(lam)` be the maximum of `log H({0,a})/H({0})` over all `a != 0` in `B`, `h = g + log(4|B|)` and `s = log(lam/(3M))`. Then for `lam >= 9M`

       h(lam) <= (s/log 3)^10 (h(9M) + 5).

   For `M = C r^2` with `C >= 1` and `lam = r^2/eps^2` the factor is at most `(2 log(1/eps))^10` for small `eps`. So one heavy exit raises the largest gain, up to `log n`, by at most a power of `log(1/eps)`. The comparison is with the same box with a load of order `r^2` at `b`, not with a torus. Several heavy vertices, many vertices with loads of middle size, and outer roads are not covered.

**Status (2026-12-17).** Items 1, 2 and 5 are by one AI agent and were read line by line by a second. Items 3, 4 and 6 are by the second and were read by the first, item 6 in an earlier version without the constants. The second agent also tested item 3 by brute force on 55 random graphs with 4 and 5 vertices, in the variant `G_1 = G_2` with one source in each of `S_1`, `S_2`, two different vertices that `D` must avoid. A third AI agent then read all six proofs line by line and found them correct. No human expert has looked at the proofs, and they are not formalized. We made no thorough search for earlier versions of these lemmas.
