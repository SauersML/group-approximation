---
rg: 2
id: bad-draws-of-a-ring-with-random-bridges-are-nests-proof
kind: route
title: "Among all small patterns of a given order the nest has the largest eigenvalue, by rearrangement on a line; the rest is counting and the polynomial method"
target: bad-draws-of-a-ring-with-random-bridges-are-nests
requires: []
---

For `2 sqrt 2 < t < 3` let `y = y(t)` be the number in `(1/2, 1/sqrt 2)` with `t = 1/y + 2y`. It decreases when `t` grows. In the tree with three edges at each point the function `y^(distance from a point)` is square summable, and the sum over the three neighbours is `t` times the function, except at the point itself.

## 1. One line

For a finite set `E` of integers and `0 < y < 1` let `J(E, y)` be the operator `(Jg)(i) = g(i-1) + g(i+1) + V(i) g(i)` on `l^2(Z)`, with `V = 1` on `E` and `V = y` elsewhere. Let `top` be the largest point of the spectrum.

**(a)** *If `E` has `k` elements, then `top J(E, y) <= top J({1..k}, y)`.* Proof. It is enough to use functions `g >= 0` with finite support. Let `g*` have the same values in the order `g*(0) >= g*(1) >= g*(-1) >= g*(2) >= ...`. Then the sum of `g(i) g(i+1)` does not become smaller (Hardy, Littlewood and Polya, *Inequalities*, Theorem 371), and the sum of `g^2` over `E` is at most the sum of the `k` largest values of `g^2`, which `g*` takes on `k` places in a row.

**(b)** *Let `t` be in `(2 sqrt 2, 3)`, `y = y(t)`, `t = 1 + 2 cos f` with `0 < f < pi/2`, and `k >= 2`. If `(k+1) f < pi`, then `top J({1..k}, y) - t` has the same sign (positive, zero or negative) as `D = y cos((k-1) f/2) - cos((k+1) f/2)`. If `(k+1) f >= pi`, it is positive.*

*Proof.* Let first `(k+1) f < pi`. Let `g(i) = cos((i - (k+1)/2) f)` for `1 <= i <= k`, and `g(1-j) = g(k+j) = y^j g(1)` for `j >= 1`. This `g` is positive and square summable. `Jg = t g` holds at all places except perhaps 1 and `k`; outside this is `1/y + y + y = t`. At 1 and `k` we have `Jg - t g = D`. If `D > 0`, then `<Jg, g> > t <g, g>`, so `top > t`. If `D <= 0`, then `Jg <= t g` with `g > 0`, so `top <= t`. If `D = 0`, then `t` is an eigenvalue, so `top = t`. Let `D < 0` and suppose `top = t`. Far out `J` is `2 + y` at most, and `t = 1/y + 2y > 2 + y`. So `top` is an eigenvalue with an eigenfunction `h > 0`. Then `0 = <(J - t) g, h> = D (h(1) + h(k)) < 0`, a contradiction. Let now `(k+1) f >= pi`. Let `g(i) = cos((i - (k+1)/2) f)` where `|i - (k+1)/2| f < pi/2`, and 0 elsewhere. These places lie in `{1..k}`, and `Jg >= t g` on them. So `<Jg, g> >= t <g, g>`. As `g` has finite support it is not an eigenfunction, so `top > t`. QED

**(c)** *The numbers `L_k`.* `top J({1..k}, y(t)) - t` is strictly decreasing in `t`. So for each `k` there is at most one zero in `(2 sqrt 2, 3)`; by (b) it is `L_k`. For `k = 2` there is none, and the difference is negative for all these `t`: `cos(3f/2)/cos(f/2) = 2 cos f - 1 = t - 2 = 1/y + 2y - 2 > y`, so `D < 0`. For `k = 4` and `t` near `2 sqrt 2`, where `cos f` is near `sqrt 2 - 1/2`, the ratio `cos(5f/2)/cos(3f/2)` is less than `1/sqrt 2` (0.621 against 0.707), and near `t = 3` it is near 1, so there is a zero. As `V` grows with `k`, so does the difference, strictly. So `L_k` exists for all even `k >= 4` and increases. For fixed `t < 3` we have `(k+1) f >= pi` for large `k`, so `L_k -> 3`. For `k -> infinity` this means `f -> 0` and `y -> 1/2`, and the equation gives `(k + 3) f -> pi` with `(k+3) f - pi = o(f)`; as `t = 3 - f^2 + O(f^4)`, the number of steps is `4/f^2 + O(1)`.

## 2. Patterns

A *pattern* is a finite connected graph `S` that is made of steps of the ring and bridges, in which each place has at least two edges of `S`, and which does not contain the whole ring. Its *order* is the number of edges minus the number of places. Let `U_S` be the infinite graph that one gets from `S` by adding trees, such that each place has two ring steps and one bridge. Let `N(S)` be the norm of `A` on `l^2(U_S)`. It is at least `2 sqrt 2`.

**Lemma 1.** *If `S` has order `p >= 0`, then `N(S) <= L_(2p+2)`.*

*Proof.* Remove the bridges from `S`. There remain `j` pieces of the ring (arcs). Let `a_i` be the number of places of the arc `i`, and `E_i` the set of those of its places whose bridge belongs to `S`, with `e_i` elements. The two ends of an arc have at most one ring step in `S`, so they lie in `E_i`, and they are different. So `e_i >= 2`. The number of edges is the sum of `a_i - 1 + e_i/2`. So `p` is the sum of `(e_i - 2)/2`, and each `e_i` is at most `2p + 2`.

Let `t > L_(2p+2)`, `t < 3`, and `y = y(t)`. We show `<Af, f> <= t <f, f>` for each `f >= 0` with finite support on `U_S`. In `U_S` the ring line through the arc `i` is an infinite line. It leaves `S` at both ends of the arc and does not return, since outside `S` there are only trees. So different arcs lie on different lines. All other places of `U_S` lie in trees that hang by a bridge at a place `x` of one of these lines, where `x` is not in `E_i`. For such a tree `T` with its first place `r`, and for `g(z) = y^(distance from x)`, we have

    t |f|^2_T - <Af, f>_T - 2 f(x) f(r) + y f(x)^2  =  sum over the edges {u, v} of T and {x, r}:  g(u) g(v) (f(u)/g(u) - f(v)/g(v))^2  >=  0.

So we may leave out the tree, if we put the number `y` on the diagonal at `x`. For a bridge of `S` between `u` and `v` we use `2 f(u) f(v) <= f(u)^2 + f(v)^2`. This puts 1 on the diagonal at the places of `E_i`. Hence `<Af, f> - t <f, f>` is at most the sum over `i` of `<(J(E_i, y) - t) f, f>` on the line `i`. By (a), and since `V` grows with `k`, this is at most 0. QED

**Lemma 2.** *For the nest `S` of length `k >= 4`, `A` on `U_S` has a positive square summable eigenfunction with eigenvalue `L_k`.* *Proof.* The function `g` in (b) for `t = L_k` is symmetric, so it has the same value at both ends of each bridge. Continue it by powers of `y` into the trees. QED The order of the nest is `(k - 1) + k/2 - k = k/2 - 1`.

**Lemma 3.** *Let `m(S)` be the largest eigenvalue of the non-backtracking matrix of `S`. If `m(S) > sqrt 2`, then `N(S) >= m(S) + 2/m(S)`.* *Proof (known).* As `m = m(S) > 1`, `S` is not a cycle, and the matrix is irreducible. So there are numbers `u(x, z) > 0` for the directed edges of `S` such that `m u(x, z)` is the sum of `u(z, z')` over the edges from `z` other than the way back. Let `f(x)` be the sum of `u(x, z)` over the edges from `x`. Then `f(z) = m u(x, z) + u(z, x)` for each edge, and also `f(x) = m u(z, x) + u(x, z)`. The sum of the first equation over the `d(x)` edges at `x`, with `u(z, x)` taken from the second one, gives `(A_S f)(x) = (m + (d(x) - 1)/m) f(x)`. Continue `f` into the trees by powers of `1/m`. Each place `x` has `3 - d(x)` trees, and `m + (d(x) - 1)/m + (3 - d(x))/m = m + 2/m`. So this is an eigenfunction for `m + 2/m`. It is square summable, as `2/m^2 < 1`. QED

## 3. The lower bound

**One nest is enough.** Let `X` be a network with `n` places that contains the nest `S` of length `k >= 4`. There is a covering map from `U_S` to `X` that is the identity on `S`. So for `x` in `S` and `l >= 1` the number `((A + 3)^l)(x, x)` is at least as large on `X` as on `U_S`, since each closed way in `U_S` gives one in `X`, and different ones give different ones. On both graphs `A + 3 >= 0`. By Lemma 2 the number on `U_S` is at least `b (L_k + 3)^l` with some `b > 0` that depends only on `k`. On `X` it is at most `6^l/n + (w(X) + 3)^l`. Take the largest `l` with `6^l/n <= (b/2) (L_k + 3)^l`. It is at least a constant times `log n`, for large `n`; small `n` are covered by a larger `C'`. This gives `w(X) + 3 >= (b/2)^(1/l) (L_k + 3)`, so `w(X) >= L_k - C'/log n`.

**The chance of a nest.** Let `k = 2q + 2`. The chance that `k` given places in a row form a nest is `1/((n-1)(n-3)...(n-2q-1))`, with `q + 1` factors. So the expected number of nests of length `k` is `(1 + o(1)) n^(-q)`. Let `n > 2k`. If two different rows of `k` places have a common place, they cannot both be nests, since the partner of this place would be two different places. For two rows without a common place the chance is `O(n^(-2q-2))`. So the expected number of pairs is `O(n^(-2q))`, and the chance that there is a nest is `(1 + o(1)) n^(-q)`. This proves the lower bound for all `t < L_(2q+2)`, with each `c < 1`.

## 4. The upper bound

The plan is the one of C.-F. Chen, J. Garza-Vargas, J. Tropp and R. van Handel (arXiv:2405.16026), after J. Friedman: the mean of `Tr h(A)` has an expansion in powers of `1/n`, and the coefficient of `n^(-k)` sees only patterns of order at most `k`. `C` stands for numbers that do not depend on `n`, `D`, `h`.

**Closed walks.** For `p >= 1` let `T_p` be the polynomial with `T_p(z + 2/z) = z^p + (2/z)^p`, and `T_0 = 1`. By the formula of Ihara and Bass, for a network `X` with `n` places and three edges at each place

    Tr T_p(A) = W_p(X) - (n/2)(1 + (-1)^p),

where `W_p(X)` is the number of closed walks of `p` steps with a marked start that never go back over the edge that they have just used, also not from the last step to the first one. Let `n > p`. The edges used by such a walk `w` form a pattern `S`: it is connected, each place has at least two edges, and it does not contain the whole ring. Let `S` have `V` places, `j` arcs, `b` bridges and the order `s = b - j`. In `X_n` the expected number of copies of `S` (with given names of its places, and with the direction of the ring) is

    n (n-V+1)(n-V+2)...(n-V+j-1) / ((n-1)(n-3)...(n-2b+1)).                         (1)

The numerator is the number of ways to put `j` disjoint named arcs on the ring. With `x = 1/n` this is `x^s` times the product of the `1 - (V-i)x`, `0 < i < j`, divided by the product of the `1 - (2i-1)x`, `1 <= i <= b`. So the coefficient of `x^(s+i)` in its power series is a polynomial `c_i(V, b, j)`.

**Expansion.** *For each smooth function `h` on `[-3, 3]` and each `K >= 0` there are numbers `u_k(h)` with*

    E Tr h(A) = sum over -1 <= k < K of u_k(h) n^(-k)  +  O(n^(-K)),

*and each `u_k` is a distribution with support in `[-3, 3]`. For `p >= 1` the number `u_k(T_p)` is the sum of `c_(k-s)(V, b, j)` over all pairs `(S, w)`, up to isomorphism, with `p` steps and order `s <= k`; for `k = -1` it is `-(1 + (-1)^p)/2`.*

*Proof.* Let `h` be a polynomial of degree at most `D`, `D >= 1`, and `|h|` its largest absolute value on `[-3, 3]`. By (1) there is a polynomial `Q` of degree at most `D` such that for even `n > D` and `x = 1/n`

    x E Tr h(A) = Q(x)/g(x),     g(x) = (1-x)(1-3x)...(1-(2D-1)x).

The left side is at most `|h|`. Let `n_0` be the smallest even number with `n_0 >= 8 D^2`, and `d = 1/n_0`. On `[0, d]` we have `7/8 <= g <= 1`. Let `q` be the largest value of `|Q|` on `[0, d]`. Each point of this interval has distance at most `2 d^2` from a number `1/n` with even `n >= n_0`. By Markov's inequality `|Q'| <= (2D^2/d) q` there. So `q <= |h| + 4 d D^2 q <= |h| + q/2`, and `q <= 2 |h|`. By Markov's inequality again, the derivative of order `i` of `Q/g` is at most `C_i D^(4i) |h|` on `[0, d]`. Taylor's formula gives the expansion with an error of at most `C_K D^(4K+4) |h| n^(-K)` for `n >= n_0`, and with `|u_k(h)| <= C_k D^(4k+4) |h|`. For `D < n < n_0` and `n <= D` the same bound for the error is trivial, as `n <= C D^2`. For a smooth `h` write `h` as the sum of `a_p cos(p arccos(x/3))`. The numbers `a_p` decrease faster than each power of `p`. So we may add up. QED

**The coefficients.** Let `m_k = sqrt 2` for `k <= 0`, and for `k >= 1` let `m_k` be the number in `(sqrt 2, 2)` with `m_k + 2/m_k = L_(2k+2)`. By Lemmas 1 and 3 each pattern `S` of order at most `k` has `m(S) <= m_k`.

**Lemma 4.** *For each `k` the function `U_k(z) = sum over p >= 1 of u_k(T_p) z^p` continues to a function in the disc `|z| < 1/m_k` that is analytic there except for at most a pole at `z = 1/2`.*

*Proof.* For `k = -1` this is clear. Let `H(y)` be the matrix for the letters `r`, `r^(-1)`, `e` (step forward, step back, bridge) whose entry for `(a, a')` is 1 if `a'` may follow `a`, that is, if `a'` is not the inverse of `a`, and is multiplied by `y` if `a' = e`. `H(1)` has the eigenvalues 2, 1 and -1. So for each polynomial `c` the sum over all allowed words from one given letter to another one, of `c(number of letters, number of letters e) x^(number of letters)`, is a rational function of `x`. It has poles only at `1/2`, `1` and `-1`. (The factor for the letters `e` comes from derivatives in `y` at `y = 1`.) The same holds for closed words. For words without `e` there are poles only at 1.

*Order 0.* `S` is a cycle, and `w` runs around it `i >= 1` times. The cycle contains a bridge, since it is not the ring; so `b = j`, `V` is its length, and it is given by a closed word with a letter `e`. So the contribution is the sum over `i >= 1` of `R(z^i)` with a rational function `R` with `R(0) = 0` and poles only at `1/2`, `1`, `-1`. For `|z| < 1/sqrt 2` the terms with `i >= 2` have no poles, and the sum converges.

*Order `s >= 1`.* `S` has `2s` places with three edges; the other places have two. So `S` is a graph `Y` with `2s` points and `3s` edges, three at each point, where each edge is replaced by a path, given by a word. At each point of `Y` the three edges begin with the letters `r`, `r^(-1)`, `e`. There are finitely many graphs `Y` with such letters. The walk `w` gives a closed walk `o` on `Y` that never goes back and uses each edge `E` of `Y` some number `m_E >= 1` of times, in both directions together. `S` and `w` have no symmetries together, since `w` uses all of `S`. So, with named points and edges of `Y`, each pair `(S, w)` is counted exactly as often as `Y` with its letters has symmetries, and we divide by this number. If the path of `E` has `l_E` letters, then `w` has `p = sum m_E l_E` steps; `V` is `2s + sum (l_E - 1)`, `b` is the sum of the numbers of letters `e`, and `j = b - s`. The start can be marked in `l_E` ways inside a given step `E` of `o`.

We sort the words of the paths into classes: each word with at most 3 letters is a class for itself; the words with at least 4 letters and without `e` form a class, and those with at least 4 letters and with a letter `e` form a class (always with given first and last letters). Whether `S` contains a closed way of ring steps only depends on the classes. Such choices are forbidden, as `S` does not contain the ring. For each allowed choice let `S_*` be the pattern where each path has the shortest length in its class (4 for the long classes; there is such a word for each pair of end letters that occurs). It has order `s`, so `m(S_*) <= m_k`.

Fix `Y` and the classes. The contribution is a finite sum of terms `sum over all o with a given first step of product over E of R_E(z^(m_E))`. Here `R_E(x)` is `x^(l*)` times a rational function with poles only at `1/2`, `1`, `-1`, where `l*` is the length of the path of `E` in `S_*`. (Expand the polynomials in `l_E` and in the numbers of letters `e` into monomials.) Let `z` be in a compact subset `M` of `|z| < 1/m_k` without the point `1/2`. If `m_E = 1`, then `|R_E(z)| <= C |z|^(l*)`. If `m_E >= 2`, then `|z^(m_E)| <= |z|^2 < 1/2`, and `|R_E(z^(m_E))| <= C |z|^(m_E l*)`. So the product is at most `C` times `|z|` to the number of steps of the walk `o` on `S_*`. The number of closed walks of `p` steps on `S_*` that never go back is at most `C m(S_*)^p`. (The largest eigenvalue of the non-backtracking matrix is `m(S_*)`, and all entries are at least 0; the matrix is irreducible.) So the sum over `o` converges uniformly on `M`. Near `z = 1/2` the same holds after multiplication by a power of `1 - 2z`. QED

**Lemma 5.** *Let `k >= -1`. If the smooth function `h` is 0 on `[-3, L_(2k+2)]` (on `[-3, 2 sqrt 2]` for `k <= 0`) and near 3, then `u_k(h) = 0`.*

*Proof.* We may assume that `h = 0` also on a neighbourhood of the end point of this interval, as `u_k` is continuous. By Lemma 4 `u_k(T_p)` is `2^p` times a polynomial in `p` plus `O(m^p)`, for each `m > m_k`. The derivative of order `a` of `T_p` at the point 3 is `2^p` times a polynomial in `p` of degree exactly `a`, plus a polynomial in `p`; for the larger solution `z` of `z + 2/z = x` is 2 at `x = 3`, with derivative 2, and the smaller one is 1. So there is a linear combination `D_k` of the derivatives at 3 such that `v = u_k - D_k` has `v(T_p) = O(m^p)`. For small `y`

    sum over p >= 1 of v(T_p) y^p = v( (1 - 2y^2)/(1 - xy + 2y^2) - 1 ) = ((1 - 2y^2)/y) G(1/y + 2y) - v(1),    G(c) = v( 1/(c - x) ),

where `v` acts on functions of `x`. The left side is analytic for `|y| < 1/m`. The map from `y` to `1/y + 2y` is one-to-one for `|y| < 1/sqrt 2`, and the image of `|y| < 1/m` contains the real numbers `c` with `|c| > m + 2/m` and a neighbourhood of them. The image of `0 < |y| < 1/m` is the outside of an ellipse. It stays connected without the real points of `[-3, 3]`, so the continuation agrees with `G` on both sides of the real line. So the Cauchy transform `G` of `v` is analytic across this part of the real line. Hence `v = 0` there. As `m + 2/m` is as near to `L_(2k+2)` (or `2 sqrt 2`) as we like, `u_k(h) = D_k(h) = 0`. QED

**Eigenvalues near 3.** *For each `q` there is an `a > 0` such that the chance of `w(X_n) > 3 - a` is `O(n^(-q))`.* Proof. By Cheeger's inequality, if `w(X_n) > 3 - a`, then there is a set `U` of `u <= n/2` places such that at most `c u` edges leave it, where `c = sqrt(6 a)`. `U` consists of `j` arcs, so `1 <= j <= c u/2`, and `u >= 2/c`. There are at most `binom(n, j) binom(u, j)` such sets with `j` arcs. At most `c u` places of `U` have a bridge that leaves `U`. If these are given, the chance that the other `u' >= (1-c) u` ones are joined among themselves is at most `(u/n)^(u'/2)`. So for given `u` the chance is at most

    u^2 (C n/(c u))^(c u/2) 2^(2 e(c) u) (u/n)^((1-c) u/2)  <=  u^2 ( C(c) (u/n)^((1-2c)/2) )^u,

where `e(c) -> 0` and `C(c) -> 1` for `c -> 0`. Let `c` be so small that `C(c) 2^(-(1-2c)/2) < 0.8`, `(1-2c)/4 > 1/5` and `2/(5c) > q`. The sum over `u >= sqrt n` is at most `n^3 0.8^(sqrt n)`. For `2/c <= u <= sqrt n` the terms are at most `u^2 (2 n^(-(1-2c)/4))^u`, and their sum is `O(n^(-q))`. QED

**The end.** Let `L_(2q) < t < L_(2q+2)`. Take `a` as in the last statement, with `3 - a > t`. Choose a smooth `h >= 0` with `h = 1` on `[t, 3-a]` that is 0 below some number between `L_(2q)` and `t`, and 0 near 3. By the expansion with `K = q`, and by Lemma 5 for `k = -1, ..., q-1`, `E Tr h(A) = O(n^(-q))`. The chance that `t < w(X_n) <= 3 - a` is at most this number. QED

**An attempt that failed.** We first took the upper bound from Theorem 3.3 in Article VI of Friedman and Kohler (arXiv:1911.05775). As we read its printed form, it is about networks without tangles of order less than a fixed `r`, and gives either all powers of `1/n` or eigenvalues near those of the model. Our reader noticed that this cannot be used for fixed `r`: a long row of places whose bridges stay inside the row, without short cycles, contains no such tangle, has an eigenvalue near 3 but not at 3, and occurs with a chance of the order of a fixed power of `n`. The proof above does not need their theorem.
