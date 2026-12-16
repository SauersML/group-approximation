---
rg: 2
id: normal-kazhdan-subgroups-make-loops-cheap-proof
kind: route
title: One repaired map for each reduced word in the free quotient, multiplied by t and conjugated by the letters of P
target: normal-kazhdan-subgroups-make-loops-cheap
requires: [kazhdan-almost-commutants-repair-linearly]
---

Words act from the left: in `l_n ... l_1` the letter `l_1` acts first.

**0. Presentations.** Let `S` be a finite generating set of `N`, and let `b_1, ..., b_r in P` map to a basis of `P/N`. Then `P` is the semidirect product of `N` and the free group on the `b_i`, and `G` is the semidirect product of `N` and the free group `F` with basis `b_1, ..., b_r, t`, where `t` acts trivially on `N`.

Let a finite presentation of `P` be given, and choose words in its letters for the elements of `S` and for the `b_i`. The relators of `G` are those of `P` and `[t,s]`, `s in S`. We use these consequences of the relators of `P`:
- a finite set `R_0` of words in `S`, relations of `N`, such that `<S | R_0>` has property (T). It exists: by Ozawa's theorem (https://arxiv.org/abs/1312.5431) property (T) of `N` is witnessed by an identity in the group algebra that needs only finitely many relations (the existence of `R_0` is a theorem of Shalom);
- for each `s in S` and each letter `l = b_i` or `b_i^-1` the relation `l^-1 s l = u_(l,s)` with a word `u_(l,s)` in `S`. Let `L >= 1` be at least the length of these words;
- for each letter `y` of the given presentation of `P` the relation `y = y'` with a word `y'` in the `s` and `b_i`.

There are finitely many of them, and each is a product of conjugates of relators. So if permutations are given for the letters of `G`, with largest error `e` at the relators, there is a constant `D >= 1`, which depends only on the presentation, such that each of these relations fails at a fraction of at most `D e` of the points.

**1. The price.** Fix permutations of a finite set `X` with `m` points for the letters of `G`, and let `e` be the largest fraction of points moved by a relator. The elements `s` and `b_i` act by their words. We use `gr(V)`, `P(V)` (here written `per(V)`) and the constant `C_0` of `kazhdan-almost-commutants-repair-linearly` for `<S | R_0>`. The set `B` of points moved by an element of `R_0` has at most `|R_0| D e m` points.

*Two estimates.* Let `V` be a bijection between two subsets of `X`.
- For `l = t` or `t^-1`: `per(lV) <= per(V) + 2|S| e m`. For `s in S` the points `(sx, lsVx)` and `(sx, slVx)` differ only if `Vx` is one of the at most `em` points at which `ls` and `sl` differ. The first ones form the image of `s gr(V)` under `1 x l`, the second ones form `s gr(lV)`, and `gr(lV)` is the image of `gr(V)` under `1 x l`.
- For `l = b_i` or `b_i^-1`: `per(l V l^-1) <= |S| (L per(V) + 4 D e m)`. For `s in S` let `u = u_(l,s)`. The permutations `s l` and `l u` differ at most at `D e m` points. So `s gr(lVl^-1) = {(s l z, s l Vz)}` and `{(l u z, l u Vz)}` differ by at most `4 D e m` points. The second set is the image of `u gr(V)` under `l x l`, and `gr(lVl^-1)` is the image of `gr(V)`. And `|gr(V) triangle u gr(V)| <= L per(V)`.

*The maps.* For a letter `l` of `F` and a bijection `V` between subsets let `l * V = lV` if `l = t` or `t^-1`, and `l * V = l V l^-1` if `l = b_i` or `b_i^-1`. In both cases `gr(l * V)` is the image of `gr(V)` under a permutation of `X x X` that depends on `l` only, and `l^-1` gives the inverse permutation. For each reduced word `v in F` we define a bijection `U_v` between subsets of `X`: `U_1` is the identity of `X`, and if `lv` is longer than `v`, then `U_(lv)` is the bijection that part 1 of the repair claim gives for `l * U_v`. So `per(U_v) <= C_0 |B| <= C_0 |R_0| D e m` for all `v`, and by the two estimates there is a constant `C_1`, which depends only on the presentation, with

(a) `per(U_v) <= C_1 e m`,

(b) `|gr(l * U_v) triangle gr(U_(lv))| <= C_1 e m` for all `v in F` and all letters `l`.

If `lv` is shorter than `v`, then `v = l^-1 (lv)` is longer than `lv`, so `gr(l^-1 * U_(lv))` is close to `gr(U_v)`. Apply the permutation for `l`: `gr(U_(lv))` is close to `gr(l * U_v)`.

*Following a word.* Let `w = l_n ... l_1` be a word in the letters `s`, `b_i`, `t` that is trivial in `G`. For `x in X` let `(q_0,p_0) = (x,x)`. If `l_i` is a letter of `P`, let `(q_i,p_i) = (l_i q_(i-1), l_i p_(i-1))`; if `l_i` is `t` or `t^-1`, let `(q_i,p_i) = (q_(i-1), l_i p_(i-1))`. Let `v_i` be the image of `l_i ... l_1` in `F`. The point `(q_0,p_0)` lies in `gr(U_1)`. If `(q_(i-1),p_(i-1))` lies in `gr(U_(v_(i-1)))`, then `(q_i,p_i)` lies in `gr(U_(v_i))`, except for at most `C_1 e m` points: for letters from `S` by (a), since `v_i = v_(i-1)`; for the other letters by (b), since the step is the permutation that maps `gr(U_(v_(i-1)))` to `gr(l_i * U_(v_(i-1)))`. As `q_(i-1)` is the image of `x` under a permutation that depends only on `w` and `i`, each exceptional point comes from at most one `x`. So `(q_n,p_n)` lies in `gr(U_(v_n))` for all but `n C_1 e m` points `x`.

Now `v_n = 1`, because `w` is trivial in `G`, so `U_(v_n)` is the identity and `p_n = q_n`. We have `p_n = w x` and `q_n = w_P x`, where `w_P` arises from `w` by deleting the letters `t`. This word is trivial in `P`, since `t -> 1` is a homomorphism `G -> P`. So `w` and `w_P` differ at a fraction of at most `n C_1 e` of the points.

Now let `w` be a word of length `n` in the given letters of `P` and `t`, trivial in `G`. Replace each letter `y` of `P` by `y'`. The new word has length at most `K n`, with a constant `K`, and it differs from `w` at a fraction of at most `n D e` of the points. Its word `w_P` differs from the word that arises from `w` by deleting the letters `t`, also by at most `n D e`. The latter is trivial in `P` and has length at most `n`, so it moves at most the fraction `A_P(n) e`. Together `d(w) <= (K C_1 n + 2 D n + A_P(n)) e`. This proves 1.

**2. The area.** Let `u` be a word in the generators of `P` for an element of `N`. In a van Kampen diagram for `[t,u] = t u t^-1 u^-1` the letter `t` occurs only in the cells `[t,s]`, two times in each. So these cells form strips, and one strip leads from the edge `t` of the boundary to the edge `t^-1`. The label of a side of this strip is a word in `S` which is equal to `u` in `G`, and its length is the number of cells of the strip. Apply `t -> 1`: the word is equal to `u` in `P`, so in `N`. So the strip has at least `|u|_S` cells.

**3. Hyperbolic groups.** The Dehn function of `P` is linear, so `A_P(n) <= C n`, and 1 gives the first part. For the second part we show that `N` is at least exponentially distorted.

Fix the word metric of `P` for the generators `S`, `b_i`, and let `P` be `delta`-hyperbolic, `delta > 0`. Let `b = b_1`, and let `h : P -> Z` be the homomorphism with `h(N) = 0`, `h(b_1) = 1` and `h(b_i) = 0` for `i > 1`. As an infinite subgroup of a hyperbolic group, `N` contains an element `a` of infinite order. The stabilizer of the limit point `b^(-infinity)` of the powers `b^-n` is a virtually cyclic group that contains `b`. If it contained `a`, then `a^i = b^j` for some `i, j` different from 0, and `h` would give `0 = j`. So `a b^(-infinity)` is different from `b^(-infinity)`, and there is a constant `K` such that for all `n` every geodesic from `b^-n` to `a b^-n` has a point at distance at most `K` from `1`. Multiply by `b^n` from the left: every geodesic from `1` to `u_n = b^n a b^-n` has a point at distance at most `K` from `b^n`.

Let `l_n = |u_n|_S`. A shortest word in `S` for `u_n` gives a path of length `l_n` in the Cayley graph of `P` from `1` to `u_n` whose vertices lie in `N`. In a `delta`-hyperbolic space every point of a geodesic is at distance at most `delta |log_2 l| + 1` from every path of length `l` with the same end points (Bridson and Haefliger, *Metric spaces of non-positive curvature*, III.H.1.6). So the distance from `b^n` to `N` is at most `K + delta |log_2 l_n| + 2`. But `h` changes by at most 1 along an edge, `h(b^n) = n` and `h(N) = 0`, so this distance is at least `n`. So `l_n >= 2^((n - K - 2)/delta)`. The word `[t, b^n a b^-n]` has length at most `4n + 2|a| + 2`, and by 2 its area is at least `l_n`.

**4. Residual finiteness.** `P` is a subgroup of `G`. If `P` is residually finite, so is `N`, and `G` is the semidirect product of the finitely generated residually finite group `N` with a free group of finite rank. Such a group is residually finite (Malcev). QED
