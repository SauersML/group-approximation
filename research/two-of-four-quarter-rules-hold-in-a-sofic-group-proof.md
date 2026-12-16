---
rg: 2
id: two-of-four-quarter-rules-hold-in-a-sofic-group-proof
kind: route
title: Insert a letter behind the first zero, but only above the first random mark, and let one half remember the mark
target: two-of-four-quarter-rules-hold-in-a-sofic-group
requires: [subexponential-activity-rn-groups-are-sofic]
---

**Which pairs.** The rules (R1) to (R3) do not change if one renames `L` and `R`, or `B` and `T`, or exchanges the two directions, and (R4 xy) goes to the rule for the renamed quarter. So there are two cases: opposite quarters `LB, RT`, and neighbouring quarters `LB, LT`. In the first case read `B` as `L` and `T` as `R`: the swaps in Thompson's group `V` on six Cantor sets satisfy (R1) to (R3), (R4 LB) and (R4 RT) and are not 1, and `V` is sofic (`subexponential-activity-rn-groups-are-sofic`, or arXiv:2610.25415). The rest is the case `LB, LT`.

`X = {0,1}`. `Omega_0` is the set of sequences in `X^omega` that are 0 from some point on, and `0*` is the zero sequence. For a word `w` and a map `f` on sequences, `f w` is the map `u -> f(wu)`.

## 1. Two ways to cut a marking

A *marking* is a map `mu : Omega_0 -> {0,1}`; points with value 1 are *marked*. Its *stop* is `k(mu) = min { k : 1^k 0* is marked }`. Let `A` be the set of markings such that `k(mu w)` is finite for every word `w`. For `K >= 0` let

    B_K(1^k 0 u) = 1^k 0 0 u,   T_K(1^k 0 u) = 1^k 0 1 u   (0 <= k < K),      B_K(1^K u) = 1^K 0 u,   T_K(1^K u) = 1^K 1 u.

`B_K` and `T_K` are injective, and `X^omega` is the disjoint union of their images; the same holds for `Omega_0`. Directly from the definition:

- (1.1) `B_K(1^k 0*) = 1^k 0*` for all `k <= K`;
- (1.2) for `K >= 1`: `B_K(1u) = 1 B_(K-1)(u)`, `T_K(1u) = 1 T_(K-1)(u)`, `B_K(0u) = 00u`, `T_K(0u) = 01u`.

For `mu` in `A` put `mu L = mu 1`, `mu R = mu 0` and, with `K = k(mu)`, `mu B = mu o B_K`, `mu T = mu o T_K`. Let `P` be the probability measure on markings for which all points are marked independently with probability `1/q`. Then `P(A) = 1`.

**Lemma 1.**
1. `mu -> (mu L, mu R)` and `mu -> (mu B, mu T)` are bijections from `A` to `A x A`. Both carry `P` to `P x P`.
2. If `0*` is not marked in `mu`, then `mu L B = mu B L`, `mu L T = mu T L`, `mu B R = mu R R` and `mu T R = mu R L`.

*Proof.* (1) For `L, R` this is clear, because `k(mu)` is 0 or `1 + k(mu L)`. By (1.1), `k(mu B) = k(mu)`. Conversely, let `(b, t)` be in `A x A` and `K = k(b)`. There is exactly one marking `mu` with `mu o B_K = b` and `mu o T_K = t`. By (1.1) `k(mu) = K`, so `mu B = b`, `mu T = t`, and `mu` is the only marking with this property. For words `w` that are long compared with `K`, `B_K` and `T_K` map `w X^omega` to a set `w' X^omega` by `wu -> w'u`, and all long words `w'` occur; and `k(mu w)` is at most `j + k(mu w 1^j)`. So `mu` is in `A` if and only if `mu B` and `mu T` are.
For the measure, fix `K`. The event `k(mu) = K` says that `1^k 0*` is not marked for `k < K` and marked for `k = K`, and leaves all other marks independent. `B_K` and `T_K` form a bijection from two copies of `Omega_0` to `Omega_0`, and by (1.1) it carries the points `1^k 0*`, `k <= K`, of the first copy to themselves. So `P` on the event `k(mu) = K` goes to `P x P` on the event `k(b) = K`.

(2) Now `K = k(mu) >= 1` and `k(mu L) = K - 1`. By (1.2) `mu L B(u) = mu(1 B_(K-1)(u)) = mu(B_K(1u)) = mu B L(u)`, and the same for `T`. And `mu B R(u) = mu(B_K(0u)) = mu(00u)`, `mu T R(u) = mu(01u)`. ∎

## 2. Exchange of parts

Let `a = (a_1, ..., a_6)` be in `A^6`. Its *part* `a_x` is `a_i` for the cell `x = i`, and `a_i L, a_i R, a_i B, a_i T` for the halves of `i`. For disjoint `x, y` let `[x y] a` be the tuple whose part `x` is `a_y`, whose part `y` is `a_x`, and which otherwise does not change: cells that do not meet `x, y` keep their entry, and if only one half of a cell is exchanged, the other half in the same direction keeps its entry. By Lemma 1 this is well defined and preserves `P^6`.

**Lemma 2.**
1. (R1), (R2), (R3) hold exactly for these maps.
2. (R4 LB) and (R4 LT) for the cells `i, e, f` hold at every tuple in which `0*` is not marked in `a_i`.

*Proof.* (1) (R1) and (R3) are clear. In (R2), `[a b]^[c d] = [a' b']`, let first `c, d` be cells. Then `[c d]` exchanges two coordinates of `A^6`, and conjugation renames them. Otherwise `c` or `d` is a half. Then `a` cannot lie strictly inside `c` or `d`: strictly inside a half it would have depth 2, and strictly inside a cell its image would have depth 2. So `a`, and in the same way `b`, is equal to `c` or `d` or disjoint from both. Hence the different ones among `a, b, c, d` are pairwise disjoint. Disjoint halves of one cell have the same direction. So one can cut each cell in one direction, or not at all, such that `a, b, c, d` are parts of this cutting. In these coordinates all maps in (R2) exchange two coordinates, and (R2) is a rule for transpositions.

(2) Let `{y, y'} = {B, T}`, and let `h = R` if `y = B`, `h = L` if `y = T`; define `h'` by `y'` in the same way. Write `a = a_i`, `c = a_f`. All words in (R4) are palindromes, so the order of reading does not matter. The left side exchanges the parts `e, iL`, then `ey, f`, then `e, iL`. The result: `e` keeps its entry, `f` gets `a L y`, and `i` gets the marking `p` with

    p R = a R,    p L y = c,    p L y' = a L y'.

The right side leaves `e`, gives `a y L` to `f`, and `i` gets the marking `s` with `s y' = a y'`, `s y R = a y R`, `s y L = c`. Since `p R = a R`, the point `0*` is not marked in `p` either. By Lemma 1(2) for `a` and `p`:

    a L y = a y L;
    p y' L = p L y' = a L y' = a y' L   and   p y' R = p R h' = a R h' = a y' R,   so  p y' = a y';
    p y R = p R h = a R h = a y R,      p y L = p L y = c.

So `p = s`. ∎

*Remark.* Part 1 of Lemma 2 uses only two bijections from a set onto the set of its pairs. Part 1 of Lemma 1 without measure, Lemma 1(2) and Lemma 2 remain true, with the same proof, if markings `mu` are replaced by pairs `(mu, f)`, where `f` is any map from `X^omega` to a set, and `(mu, f) L = (mu 1, f 1)`, `(mu, f) B = (mu o B_K, f o B_K)` with `K = k(mu)`, and so on. The map `f` gives names to the points.

## 3. Every move is an element of V

Let `c_1, ..., c_6` be six words of length 5 that begin with `11`, and `V_1` the group of elements of Thompson's group `V` supported in `11 X^omega`. A marking `M` gives the tuple `a(M) = (M c_1, ..., M c_6)`. For now let `a(M)` be in `A^6`. Let `e_x^M` be the map from `X^omega` onto the part `x`: `u -> c_i u`, `c_i 1 u`, `c_i 0 u`, `c_i B_K(u)`, `c_i T_K(u)` for `x = i, iL, iR, iB, iT`, where `K = k(M c_i)`.

Let `g = [x y]` and `a' = g a(M)`. Let `e'_w` be the same maps, formed with the stops of the entries of `a'`. The *element* `v = v(g, M)` of `V_1` is the identity outside the six cells, and it carries parts to parts: `v(e_x^M(u)) = e'_y(u)`, `v(e_y^M(u)) = e'_x(u)`, and `v(e_w^M(u)) = e'_w(u)` for the other parts `w` of the cutting used for `g`. This is a homeomorphism with finitely many pieces, each of which replaces a prefix, so it is in `V_1`. By construction `a(M o v^(-1)) = a'`.

**Lemma 3.** Let `g_r ... g_1 = 1` be one of the rules (R1), (R2), (R3), (R4 LB), (R4 LT), written as a word in the involutions `[x y]`; for the last two assume that `c_i 0*` is not marked in `M`. Put `M_0 = M`, `v_t = v(g_t, M_(t-1))` and `M_t = M_(t-1) o v_t^(-1)`. Then `v_r ... v_1 = 1`.

*Proof.* Use pairs as in the remark, and start with `(M c_i, u -> c_i u)` in cell `i`. By the definition of `v`, after `t` steps the entry of cell `i` is `(M_t c_i, u -> (v_t ... v_1)^(-1)(c_i u))`. By Lemma 2 for pairs the last tuple is the first one. So `v_r ... v_1` is the identity on the cells, and outside it is the identity anyway. ∎

The stops involved in `v(g, M)` are those of the entries of `a(M)` and of `a'`. If they are at most `k_0`, then `v(g, M)` replaces prefixes of length at most `R = k_0 + 7` by prefixes of length at most `R`. So it has depth at most `R` in the sense of the page quoted in Section 4. Moreover the condition and `v(g, M)` then depend only on `M` at points `w 1 0*` with `|w| <= R`.

## 4. Permutations of finite sets

We use Sections 1 and 2 of `subexponential-activity-rn-groups-are-sofic-proof` with `d = 2`. In short: a *node* is a word `w`; it stands for the point `w10*`, and in this way `V_1` acts on nodes. A *state* is `z = (T, m)`, `T : [n] x X -> [n]`, `m : [n] -> [q]`; the set `Z` of states has the uniform measure. The address `a_z` of the empty node is 1, and `a_z(wx) = T(a_z(w), x)`. `z` is *`D`-tree-like* if `a_z` is injective on nodes of length at most `D`. For `v` in `V_1` of depth at most `R` and `D >= 10R` a new state `v.z = (T', m)` is defined there, and Lemma 1 there says:

- (4.1) `a_(v.z)(v(w)) = a_z(w)` if the node `v(w)` has length at most `D - 2R`;
- (4.2) `v'.(v.z) = (v'v).z` for `v, v'` of depth at most `R`;
- (4.3) if `v != 1`, then `v.z != z`.

Nodes get longer by at most `2R` under `v` and `v^(-1)`. The marking `M_z` of a state: `w10*` is marked if `m(a_z(w)) = 1`, and also if `|w| > D`; all other points are not marked. Because of the marks beyond `D`, `a(M_z)` is always in `A^6`. By (4.1)

- (4.4) `M_(v.z) = M_z o v^(-1)` at all points `w10*` with `|w| <= D - 2R`.

**Choice of the numbers.** Let `S` be the finite set of all `[x y]` and `0 < eps < 1`. Take `q >= 1/eps`, then `k_0` with `6(|S| + 1)(1 - 1/q)^(k_0 + 1) <= eps/2`, then `R = k_0 + 7`, `D = 80R`, and `n` so large that a random state is `D`-tree-like with probability at least `1 - eps/2`.

Let `Good` be the set of `D`-tree-like states `z` for which all entries of `a(M_z)` and of `g a(M_z)`, `g` in `S`, have stops at most `k_0`. Given that `z` is `D`-tree-like, the marks at the points `w10*`, `|w| <= D`, are independent with probability `1/q`. The condition on the stops depends only on such points. Every `g` in `S` preserves `P^6`, so each of the `6(|S| + 1)` stops is larger than `k_0` with probability `(1 - 1/q)^(k_0 + 1)`. Hence `|Good| >= (1 - eps)|Z|`.

**The permutations.** For `g` in `S` and `z` in `Good` let `phi(g) z = v(g, M_z).z`.

- *Injective.* Let `z' = phi(g) z` and `v = v(g, M_z)`. By (4.4) and Lemma 3 for (R1), `v(g, M_(z')) = v(g, M_z o v^(-1)) = v^(-1)`, and `v^(-1).z' = z` by (4.2). So `z'` determines `z`. Extend `phi(g)` to a permutation `Phi(g)` of `Z`.
- *Rules.* Let `g_r ... g_1 = 1` be a rule as in Lemma 3; so `r <= 6`. Let `z_0 = z` and `z_t = Phi(g_t) z_(t-1)`. Since the `Phi(g)` are permutations, all of `z_0, ..., z_(r-1)` are in `Good` for all but `6 eps |Z|` states `z`. For (R4) assume also that `c_i 0*` is not marked in `M_z`; this excludes at most `(1/q + eps)|Z| <= 2 eps |Z|` more. For the remaining `z` let `M_t`, `v_t` be as in Lemma 3 with `M = M_z`. By induction, `z_t = (v_t ... v_1).z`, and `M_(z_t) = M_t` at all `w10*` with `|w| <= 78R - 4Rt`: the elements `v_t` agree with `v(g_t, M_(z_(t-1)))`, because these depend only on points with `|w| <= R`; the second statement is (4.4); the first is (4.2), as all products have depth at most `6R` and `80R >= 60R`. For `t = r` we get `z_r = 1.z = z`.
- *Every swap moves every good state.* Let `g = [x y]` and `z` in `Good`. Then `v(g, M_z) != 1`. If `x, y` lie in different cells or are `iL, iR`, this is clear. For `x = iB`, `y = iT` it maps `c_i B_K(0u) = c_i 00u` to `c_i T_(K')(0u)`, which is `c_i 01u` or `c_i 10u`. By (4.3) `phi(g) z != z`.

So all rules hold for the permutations `Phi(g)` up to normalized Hamming distance `8 eps`, and every `Phi(g)` fixes at most `eps |Z|` states. For `eps = 1/2, 1/3, 1/4, ...` this gives elements `[x y]` of a metric ultraproduct of finite symmetric groups that satisfy (R1), (R2), (R3), (R4 LB) and (R4 LT) exactly and have distance 1 from the identity. They generate a countable subgroup, which is sofic. ∎

**Why not three quarters in this way** (a heuristic, not a proof). If `0*` is not marked, then `mu B R = mu R R`, so `mu R B = mu B R` would say that `B` and `R` agree on `mu R`, which fails. More generally, let the second direction be defined by marks and let `B` commute with both `L` and `R`. Then a stop must be found on every path down the binary tree, not only on the line `1, 11, 111, ...`. Rare marks do not cut this tree to a finite one, so infinitely many cells would change.
