---
rg: 2
id: geodesics-regular-for-every-generating-set-proof
kind: route
title: If the group acts by plus or minus one, short loops can be moved anywhere and Dickson's lemma applies; otherwise a turn or a gate forces the automaton to compare two numbers
target: geodesics-regular-for-every-generating-set
requires: []
---
Generating sets are finite and closed under inverses. `|w|` is the length of a word `w`, and `|g|_S` is the smallest length of a word over `S` with value `g`. We write `S*` for the set of all words over `S`, and `Geo(G,S)` for the set of geodesic words.

## 1. Theorem 1, (b) implies (a)

Let `g a g^(-1) = a^(e(g))` with `e(g) in {1,-1}`; if `A = 1`, then `G` is finite and there is nothing to prove. We write `A` additively, so `g a g^(-1) = e(g) a`. Let `Q = G/A`, and let `S` be a generating set.

**Loops.** Let `R` be the set of words over `S` without a nonempty subword (of consecutive letters) whose value lies in `A`. The prefixes of such a word, including the empty one, have different images in `Q`. So its length is less than `|Q|`, and `R` is finite. Let `U` be the set of nonempty words `u` with value `v(u)` in `A` such that no shorter nonempty subword of `u` has its value in `A`. These words have length at most `|Q|`, so `U` is finite. For `u = s_1 ... s_l` in `U` let `u' = s_l^(-1) ... s_1^(-1)`. Then `u' in U`, `|u'| = |u|` and `v(u') = -v(u)`.

**Reading a word.** Read `w` letter by letter and keep a word `r in R` and numbers `n_u >= 0`, `u in U`. At the beginning `r` is empty and all `n_u` are 0. If the next letter is `s`, look at `r s`. If it is in `R`, it is the new `r`. If not, then `r s = r' u`, where `u` is a nonempty suffix with value in `A`. There is only one such suffix. Indeed, for two of them, `u_2 = y u_1`, the value of `y` would be in `A`, but `y` is a subword of `r in R`. Hence `u in U`. The new `r` is `r'`. If `e(r') = 1`, we add 1 to `n_u`; if `e(r') = -1`, we add 1 to `n_(u')`. At the end we have a pair `d(w) = (r, n)`.

Define the value and the length of a pair by

    val(r,n) = (sum_u n_u v(u)) r,        len(r,n) = |r| + sum_u n_u |u|.

By induction `w` has the value `val(d(w))` and the length `len(d(w))`. For the step: if the prefix read so far has the value `alpha r`, `alpha in A`, then `alpha r s = alpha r' u = (alpha + e(r') v(u)) r'`, and `e(r') v(u)` is `v(u)` or `v(u')`. Conversely, every pair `(r,n)` is realized by a word with this value and this length: write every `u in U` exactly `n_u` times, and then `r`. So

    w is not geodesic  <=>  some pair (r',n') has the same value as d(w) and a smaller length.          (1)

**Dickson's lemma.** For `r in R` let `N_r` be the set of those `n` for which some pair has the same value as `(r,n)` and a smaller length. If `n in N_r`, with the pair `(r',n')`, then `n + k in N_r` for all `k` with entries `>= 0`, with the pair `(r', n'+k)`, since `A` is abelian. So `N_r` is closed upwards. By Dickson's lemma it has finitely many minimal elements. Let `K` be larger than all entries of the minimal elements, for all `r in R`. Whether `n in N_r` depends only on the numbers `min(n_u, K)`.

So an automaton that keeps `r` and the numbers `min(n_u, K)` decides (1). It has finitely many states. So `Geo(G,S)` is regular. QED

**Fellow travelers.** Let `w` be a word that is not geodesic, `d(w) = (r,n)`, and let `n^0 <= n` be a minimal element of `N_r` with a shorter pair `(r^1,n^1)` of the same value. There are finitely many such data, and we fix one choice of `(r^1,n^1)` for each `(r,n^0)`. Let `w^1` be the following word: first every `u` exactly `n^1_u` times; then the loops of `w` in the order in which they were closed, each in the form `u` or `u'` in which it was counted, but with `n^0_u` of the loops counted as `u` left out, for each `u`; then `r^1`. It has the value of `w` and is shorter. When a loop of `w` is closed, the prefix of `w` has a value `alpha r'` with `r' in R`. The prefix of `w^1` up to the corresponding place has the value `alpha + beta`, where `beta` takes only finitely many values. The distance is the length of `r'^(-1) beta`, which is bounded. Between two such places both words have boundedly many letters: a word in which no loop is closed lies in `R`. So `w` and `w^1` fellow travel asynchronously with a constant that depends only on `S`. This is the falsification by fellow traveler property as defined by Neumann and Shapiro.

## 2. Theorem 1, (a) implies (b)

Suppose (b) fails, and let `S_0` be a generating set of `G`. We construct a generating set `S` that contains `S_0` and is bad.

**The geometry.** Let `V` be the real vector space `A (x) R`, and let `rho(g)` be the linear map of `V` given by conjugation with `g`. The group `rho(G)` is finite, since `A` acts trivially. As the second cohomology of the finite group `G/A` with coefficients in `V` vanishes, there is a map `tau : G -> V` with

    tau(gh) = tau(g) + rho(g) tau(h),        tau(a) = a  for a in A.                                      (2)

Choose a scalar product on `V` that is invariant under `rho(G)`. Some `rho(t)` is neither `1` nor `-1`. Then some `x_0 in A` is not an eigenvector of `rho(t)`: otherwise `rho(t)` would be a scalar, and a scalar of finite order that maps `A` to `A` is `1` or `-1`. So the finite set `O = {rho(g) x_0, -rho(g) x_0 : g in G}` is not contained in a line. Let `P` be the convex hull of `O`. All points of `O` have the same norm, so all of them are vertices of `P`. As `P` has dimension at least 2, `x_0` lies on an edge of `P`. Let `y_0` be the other end. It is not `-x_0`, since the segment from `x_0` to `-x_0` contains the center of `P`. From here on let `t in G` and `sigma in {1,-1}` be such that `y_0 = sigma rho(t) x_0`. The vectors `x_0, y_0` are linearly independent.

There is a linear function `f_0` on `V` with `f_0 = 1` on the edge and `f_0 < 1` on the rest of `P`. Let `h_0` be a linear function with `h_0(x_0) = 0` and `h_0(y_0) = 1`.

**The generating set.** We may assume `t in S_0` (add `t` and `t^(-1)`). For a natural number `N` let

    x = 3N x_0,   y = 3N y_0,   p = N(2x_0 + y_0),   q = N(x_0 + 2y_0),       S = S_0 ∪ {±x, ±p, ±q}.

All these are elements of `A`. Let `f = f_0/(3N)` and `h = h_0/(3N)`. Then

    f(x) = f(p) = f(q) = f(y) = 1,     h(x) = 0,  h(p) = 1/3,  h(q) = 2/3,  h(y) = 1.

For `s in {±x, ±p, ±q}` and `g in G`, `rho(g) s` lies in `3N P`, so `f(rho(g) s) <= 1`. The numbers `f_0(rho(g) tau(s))` and `h_0(tau(s))`, `s in S_0`, `g in G`, are bounded, and the bound does not depend on `N`. So for large `N` we have

    |f(rho(g) tau(s))| < 1/3   and   |h(tau(s))| < 1/3      for all s in S_0, g in G.                       (3)

Fix such an `N`, so large that `±x, ±p, ±q` are not in `S_0`. We call them the *big* letters.

**The words.** Let `n, m >= 1`, and let `w_(n,m)` be the word `x^n t (sigma x)^m t^(-1)`, where `sigma x` is the letter `x` or its inverse. It has the length `n + m + 2`. Its value is `n x + m rho(t)(sigma x) = n x + m y in A`.

**Claim.** *`w_(n,m)` is geodesic if and only if `m > 2n`.*

*If `m <= 2n`.* Choose `beta in {0,1}` with the parity of `m`, `gamma = (3m - beta)/2` and `alpha = n + m - beta - gamma`. If `m` is even, then `alpha = n - m/2 >= 0`. If `m` is odd, then `m <= 2n - 1` and `alpha = n - (m+1)/2 >= 0`. The sum `alpha x + beta p + gamma q` has the `y`-coefficient `(beta + 2 gamma)/3 = m`. Its coefficients add up to `n + m`, so the `x`-coefficient is `n`. So `n x + m y` is the value of a word of length `n + m`, and `w_(n,m)` is not geodesic.

*If `w_(n,m)` is not geodesic.* Let `v` be a word of length `l <= n + m + 1` with the value `n x + m y`. By (2), `n x + m y` is the sum of the vectors `rho(g_i) tau(s_i)`, where `s_i` is the `i`-th letter of `v` and `g_i` the value of the prefix before it. Let `j` be the number of letters of `v` in `S_0`. Apply `f`: `n + m <= (l - j) + j/3`, with strict inequality if `j > 0`. So `2j/3 < 1` or `j = 0`, and hence `j <= 1`. The value of `v` and all big letters lie in `A`. So if there is a letter in `S_0`, it lies in `A` as well. Hence all prefixes lie in `A`, all `rho(g_i)` are 1, and `n x + m y` is simply the sum of the letters of `v`. Let `k` be the number of letters `-x, -p, -q`. If `j = 0`, then `f` gives `n + m = l - 2k`. As `l <= n + m + 1`, we get `k = 0` and `l = n + m`. If `j = 1`, let `s` be the letter in `S_0`. Then `n + m = l - 1 - 2k + f(s)`. So `f(s)` is an integer, hence 0 by (3), and again `k = 0`, `l = n + m + 1`. In both cases `n x + m y` is a sum of `n + m` elements of `{x, p, q}`, and possibly of one more vector `s` with `|h(s)| < 1/3`. Apply `h`:

    m < (2/3)(n + m) + 1/3,      that is,   m < 2n + 1.

So `m <= 2n`. This proves the claim.

**Not regular.** Suppose an automaton recognizes `Geo(G,S)`. For two numbers `n < n'` it is in the same state after reading `x^n` and `x^(n')`. Then it accepts both or none of the words `w_(n,m)` and `w_(n',m)`, for all `m`. But for `m = 2n + 1` the first is geodesic and the second is not. So `Geo(G,S)` is not regular. QED

## 3. Retracts

**Lemma.** *Let `R` be a subgroup of `G`, and let `r : G -> R` be a homomorphism that is the identity on `R`. If `G` is finitely generated and always good, then `R` is always good.*

Proof. Let `S_R` be a generating set of `R`, and let `T` be a generating set of `G`. Let `S` consist of `S_R`, the elements `g r(g)^(-1)`, `g in T`, and their inverses. It generates `G`, since `r(g) in R`. The map `r` sends each element of `S` to an element of `S_R` or to 1. So if a word over `S` has a value `h in R`, then we get a word over `S_R` with the value `h` that is not longer. Hence a word over `S_R` is geodesic for `(G,S)` if and only if it is geodesic for `(R,S_R)`. So `Geo(R,S_R)` is the intersection of `Geo(G,S)` with the regular set of all words over `S_R`. QED

## 4. Theorem 2

If the graph has no edges, `G` is free, hence hyperbolic, and always good by Cannon's theorem (Epstein and others, *Word processing in groups*, Section 3.4). If it has all edges, `G` is free abelian, and always good by Theorem 1.

Suppose that there is an edge, but not all edges. Then some vertex `a` has a neighbor `z` and a vertex `b != a` that is not a neighbor of `a`. Otherwise every vertex with a neighbor would be a neighbor of all other vertices; as there is an edge, this would hold for all vertices, and all edges would be present. Killing all vertices except `a, b, z` is a homomorphism of `G` onto the subgroup generated by `a, b, z` that is the identity there. By Section 3 we may assume that `a, b, z` are all the vertices. If `b` and `z` are neighbors, then `G = F x <z>` with `F` free on `a, b`. If not, then `G = <a,z> * <b>` with `<a,z>` free abelian of rank 2.

Let `c_1 = b^(-1) a z b` and `c_2 = b^(-1) a z^(-1) b`, and let `S` consist of `a, b, z, c_1, c_2` and their inverses.

**Claim.** *`|a^k z^l|_S = min(k + |l|, k + 2)` for `k >= |l| >= 0` with `k + l` even.*

Upper bound: `a^k z^l` has length at most `k + |l|`. With `i = (k+l)/2` and `j = (k-l)/2` we have `b c_1^i c_2^j b^(-1) = a^k z^l`, and this word has length `k + 2`.

Lower bound: let `v` be a word over `S` with the value `a^k z^l`. The homomorphism `G -> Z` with `a -> 1`, `b -> 0`, `z -> 0` maps `c_1` and `c_2` to 1. So `v` has at least `k` letters among `a^(±1), c_1^(±1), c_2^(±1)`. If a letter `b` or `b^(-1)` occurs in `v`, then both occur, since the homomorphism with `b -> 1`, `a, z -> 0` maps `v` to 0. Then `v` has length at least `k + 2`. Now suppose that neither occurs.

- *If `b` and `z` commute:* then `c_1 = a' z` and `c_2 = a' z^(-1)` with `a' = b^(-1) a b`. The elements `a, a'` generate a free group of rank 2 with basis `a, a'`. In the group generated by `a, a', z`, which is the direct product of this free group and `<z>`, the exponent sum of `a` in `v` is `k`. So `v` contains at least `k` letters `a^(±1)`. The exponent of `z` is `l`, and each letter `z^(±1)`, `c_1^(±1)`, `c_2^(±1)` changes it by one. So there are at least `|l|` such letters. The length of `v` is at least `k + |l|`.
- *If `b` and `z` do not commute:* then `<a,z>` and `b^(-1)<a,z>b` generate their free product in `G = <a,z> * <b>`. Map this free product onto its first factor `<a,z>` by killing the second one. Then `c_1, c_2` are mapped to 1, and `a^k z^l` is the product of the letters `a^(±1), z^(±1)` of `v`. There are at least `k + |l|` of them.

This proves the claim. The word `b c_1^n c_2^m b^(-1)` has length `n + m + 2` and the value `a^(n+m) z^(n-m)`. By the claim it is geodesic if and only if `|n - m| >= 2`. If an automaton recognized `Geo(G,S)`, it would be in the same state after `b c_1^n` and `b c_1^(n')` for some `n < n'`. We may assume `n' - n >= 2`, since there are infinitely many `n` and finitely many states. For `m = n` the word with `n` is not geodesic, and the word with `n'` is. This is a contradiction. QED

## 5. Theorem 3

By a theorem of Moussong, `G` is hyperbolic if and only if the graph has no induced square (M. Davis, *The geometry and topology of Coxeter groups*, Section 12.6). If `G` is hyperbolic, it is always good by Cannon's theorem.

Suppose the vertices `v_1, v_2, v_3, v_4` form an induced square, in this cyclic order. Killing all other vertices is a homomorphism onto the subgroup generated by these four that is the identity there. This subgroup is `D_1 x D_2`, where `D_1` is generated by `v_1, v_3` and `D_2` by `v_2, v_4`, and both are infinite dihedral. Its subgroup `A` generated by `v_1 v_3` and `v_2 v_4` is free abelian of rank 2, normal and of finite index. Conjugation with `v_1` inverts `v_1 v_3` and fixes `v_2 v_4`. So (b) of Theorem 1 fails, and `D_1 x D_2` is not always good. By Section 3, `G` is not always good. QED

## 6. Examples

A wallpaper group acts on its translations by its point group. This is `1` or `±1` only for `p1` and `p2`. In the fundamental group of the Klein bottle, `<s, a | s a s^(-1) = a^(-1)>`, the subgroup generated by `a` and `s^2` is free abelian of rank 2, normal and of finite index, and `s` inverts `a` and fixes `s^2`. The example `F x <z>` is the first case of Section 4.

*Products `H x Z`.* Let `H` be finitely generated with a homomorphism `f` onto a free group `F` of rank two. As `F` is free, there is a homomorphism `i : F -> H` such that `f i` is the identity of `F`. Then `i f x 1` is a homomorphism of `H x Z` onto the subgroup `i(F) x Z` that is the identity there. By Section 3 and Section 4, `H x Z` is not always good. The fundamental group of a closed orientable surface of genus `g >= 2` maps onto a free group of rank `g`, by killing one generator of each handle, and so onto one of rank two.

*The Heisenberg group.* That it is good for no generating set is stated by Duchin and Shapiro, arXiv:1411.4201, Section 11.2. For the standard generators, which they credit to M. Shapiro, *A geometric approach to the almost convexity and growth of some nilpotent groups*, Math. Ann. 285 (1989), here is a short argument. Let `z = a b a^(-1) b^(-1)` be central in `G = <a, b>`, and `S = {a, b, a^(-1), b^(-1)}`. For a word with value `z^k`, let `alpha` be the number of its letters `a^(±1)` and `beta` that of its letters `b^(±1)`. Then `k` is the sum over the letters `b^(±1)` of their sign times the exponent sum of `a` before them. The signs add up to 0, and the exponent sums of `a` lie in an interval of length at most `alpha/2`. So `|k| <= (alpha/2)(beta/2) <= ((alpha+beta)/4)^2`. Hence the word `a^n b^n a^(-n) b^(-n)` with value `z^(n^2)` and length `4n` is geodesic. Suppose an automaton recognizes `Geo(G,S)`, and let `n` be larger than its number of states. While it reads the last `n` letters `b^(-1)`, it visits a state twice. So there is `d >= 1` such that it accepts `a^n b^n a^(-n) b^(-n-cd)` for all `c >= 0`. Let `M = cd >= n^2`. This word has length `4n + M` and the value `z^(n^2) b^(-M)`. But `a^(-1) b^(-j) a = z^j b^(-j)`, so the word `a^(-1) b^(-n^2) a b^(-(M-n^2))` of length `M + 2` has the same value. This is a contradiction.

Property (b) does not depend on the choice of `A`: if `B` is another free abelian normal subgroup of finite index, then `A ∩ B` has finite index in both, and a linear map of `A (x) R` is determined on `(A ∩ B) (x) R`.

*Numerical check.* With breadth-first search in the Cayley graph we compared the claims of Sections 2 and 4 with the true lengths: for `Z^2 x| Z/2` with the swap (`n, m <= 7`) and with a reflection (`n, m <= 6`), and for both cases of Section 4 (words of length at most 7 and 6). There was no difference.
