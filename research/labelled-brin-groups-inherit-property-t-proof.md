---
rg: 2
id: labelled-brin-groups-inherit-property-t-proof
kind: route
title: "Average a fixed vector of nV over the translates by indicator functions of small disjoint sets"
target: labelled-brin-groups-inherit-property-t
requires: []
---

**Notation.** `G = nV`, `A = LC(X,Z)`, `W = A x| G`. A *brick* is a product of `n` cylinder sets. *Clopen* means clopen in `X`. For a clopen
set `U`, let `s_U` in `A` be the indicator function of `U`, seen as an element of `W`. The group `W` is written multiplicatively. Then:
- `g s_U g^{-1} = s_{gU}` for `g` in `G`;
- `s_U s_{U'} = s_{U u U'}` if `U` and `U'` are disjoint;
- the elements `s_U` commute with each other, and they generate `A`.

Call an ordered pair `(U,U')` of nonempty clopen sets *free* if `U` and `U'` are disjoint and their union is not `X`.

**Step 0. Transitivity.** `G` acts transitively on ordered partitions of `X` into `m` nonempty clopen sets, for each `m`. Indeed every nonempty clopen set
is a disjoint union of `k` bricks for all large `k`, because one brick can be cut into two. So two such partitions `(P_i)` and `(Q_i)` can be refined into
bricks, with equally many bricks in `P_i` and in `Q_i` for each `i`. The map that sends the bricks of the first partition to those of the second in order, by
the canonical prefix replacements, is in `nV`. Therefore `G` is transitive on nonempty proper clopen sets (take `m = 2`) and on free pairs (`m = 3`).

**Step 1.** *Lemma.* Let `W` act unitarily on a Hilbert space and let `v` be a vector fixed by `G`. Let `d = |s_U v - v|` for a
nonempty proper clopen `U`; it does not depend on `U`, by Step 0 and because `s_{gU} v - v = g(s_U v - v)` for `g` in `G`. Then there is a vector `v'` with these properties:
- (a) `v'` is fixed by `G`;
- (b) `v'` is fixed by `s_U` for every clopen `U`;
- (c) `|v' - v| <= d`.

*Proof.* Write `v_U = s_U v` for `U` nonempty, proper and clopen. Then `g v_U = v_{gU}` for `g` in `G`. By Step 0 the number `c = <v_U, v_{U'}>` is the
same for all free pairs. Exchanging `U` and `U'` shows that `c` is real. Also `|v_U| = |v|`.

Let `p` be a point of `X`. A *`p`-sequence* is a sequence `S = (U_1, U_2, ...)` of nonempty pairwise disjoint clopen sets such that every neighbourhood of `p`
contains all but finitely many `U_i`. Such sequences exist, because `X` has no isolated points. For `i` different from `j` the pair `(U_i,U_j)` is free,
since a third term is disjoint from both. Let `a_N` be the average of `v_{U_1}, ..., v_{U_N}`. For `N <= M`,

    <a_N, a_M> = c + (|v|^2 - c)/M,

so `|a_N - a_M|^2 = (|v|^2 - c)(1/N - 1/M)`, and `a_N` converges to a vector `v_S`. Dropping finitely many terms of `S` does not change `v_S`.

*`v_S` does not depend on `S`.* Let `S` be a `p`-sequence and `S'` a `q`-sequence with `p` different from `q`. After dropping finitely many terms, the terms of `S`
are disjoint from those of `S'`. Then every pair `(U_i, U'_j)` is free. With averages `a_N` and `a'_N` this gives `<a_N, a'_N> = c`, while
`|a_N|^2` and `|a'_N|^2` tend to `c`. So `|a_N - a'_N|` tends to 0, and `v_S = v_{S'}`. If `p = q`, compare both with a sequence at a third point.
Call the common limit `v'`.

(a) `g v_S = v_{gS}`, and `gS` is a `gp`-sequence, so `g v' = v'`.

(b) Let `U` be nonempty, proper and clopen. Choose `p` outside `U` and a `p`-sequence `S` whose terms are disjoint from `U`. Put `b_N = s_U a_N`. It is
the average of the vectors `v_{U u U_i}`, `i <= N`. For `i` different from `j` the pair `(U u U_i, U_j)` is free, since a third term `U_k` is disjoint from both. So
`<b_N, a_N>` is `c` plus a term of size at most `2|v|^2/N`. Since `|b_N| = |a_N|` and `|a_N|^2` tends to `c`, `|b_N - a_N|` tends to 0. So `s_U v' = v'`.
For `U = X` write `s_X = s_U s_{X - U}`. For `U` empty, `s_U = 1`.

(c) Each `v_U` is at distance `d` from `v`, so all averages and their limit are at distance at most `d`. QED

**Step 2. Property (T).** Fix a nonempty proper clopen set `U_0`. Suppose `G` has (T): there are a finite set `F` in
`G` and `e > 0` such that, for every unitary representation of `G` and every vector `z`, the distance from `z` to the space of `G`-fixed vectors is at most
`(1/e) max_{g in F} |gz - z|`. (This is the usual definition, applied to the component of `z` orthogonal to the fixed vectors.) Let `F'` be `F` together with the element `s_{U_0}`.

Let `W` act unitarily, and let `z` be a unit vector with `|wz - z| <= r` for all `w` in `F'`. Let `v_0` be the projection of `z` to the `G`-fixed vectors.
Then `|z - v_0| <= r/e`, and `|s_{U_0} v_0 - v_0| <= r + 2r/e`. The lemma, applied to `v_0`, gives a
vector `v'` with `|v' - v_0| <= r + 2r/e`. So `|v'| >= 1 - r - 3r/e`, and `v'` is not zero if `r` is small enough, depending only on `e`.

The vector `v'` is fixed by `G` and, by (b), by all `s_U`. These elements generate `A`: a locally constant map is an integer combination of the indicator functions
of the finitely many sets of a clopen partition. So `v'` is a nonzero vector fixed by `W`. Therefore `W` has property (T). QED
