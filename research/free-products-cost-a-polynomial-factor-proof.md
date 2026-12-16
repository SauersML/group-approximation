---
rg: 2
id: free-products-cost-a-polynomial-factor-proof
kind: route
title: One Haar unitary between the two factors, a loop equation for words with trace zero, and concentration for all words at once
target: free-products-cost-little-in-the-hyperlinear-profile
requires: []
---
`tr` is the normalized trace on `M_N`, `|x|_2 = tr(x* x)^{1/2}`, `|x|` the operator norm. We use `|tr(xy)| <= |x|_2 |y|_2`, `|tr x| <= |x|_2` and `|xyz|_2 <= |x| |y|_2 |z|`. `C, C_0, C_1, ...` are absolute constants, except where they depend on the generating sets.

## 1. Good maps for the factors

**Lemma 1.** Let `p = P_G(m)`, `m >= 2`. There is a map `a : G -> U(p)` with `a(1) = 1`, `a(g^{-1}) = a(g)*` for all `g`, and for all `g, h, gh` in `B(m)`

    |a(g)a(h) - a(gh)|_2 <= 10/m,      |tr a(g)| <= 10/m if g != 1.

*Proof.* Let `s` be a map as in the definition of `P_G(m)`. From `|s(1)^2 - s(1)|_2 < 1/m` we get `|s(1) - 1|_2 < 1/m`, and so `|s(g^{-1}) - s(g)*|_2 < 2/m` for `g` in `B(m)`. The minimum over `z` of `|s(g) - z s(1)|_2^2` is `2 - 2|tr s(g)s(1)*|`, and it is `> (sqrt 2 - 1/m)^2 > 2 - 3/m`. So `|tr s(g)s(1)*| < 3/(2m)` and `|tr s(g)| < 5/(2m)` for `g != 1` in `B(m)`. Now change `s`. Put `a(1) = 1`. From each pair `g != g^{-1}` choose one element `g`, keep it, and put `a(g^{-1}) = s(g)*`. If `g^2 = 1 != g`, let `f(z) = 1` for `Re z >= 0` and `f(z) = -1` otherwise, and `a(g) = f(s(g))`. On the unit circle `|z + f(z)| >= sqrt 2`, so `|z - f(z)| <= |z^2 - 1|`, and `|s(g) - a(g)|_2 <= |s(g)^2 - 1|_2 < 2/m`. So `|a(g) - s(g)|_2 <= 2/m` on `B(m)`. The first error is at most `1/m + 6/m`, the trace at most `9/(2m)`. QED

Let `a : G -> U(p)` and `b : H -> U(q)` be such maps for the same `m`. Let `N >= m max(p, q)`. Write `N = c p + r` with `0 <= r < p` and let `a'` be the direct sum of `c` copies of `a` and `r` trivial maps. Let `b'` be made from `b` in the same way. They have the same properties with values in `U(N)`, with `|tr a'(g)| <= 10/m + p/N <= 11/m`. Put `d = 11/m`. So all errors and all traces of letters are at most `d`.

For `U` in `SU(N)` let `t(g) = a'(g)` for `g` in `G` and `t(h) = U b'(h) U*` for `h` in `H`. For `x` in `G * H` with normal form `l_1 l_2 ... l_r` let `t(x) = t(l_1) ... t(l_r)`. Then `t(x^{-1}) = t(x)*`.

## 2. The loop equation

Let `U` be random in `SU(N)` with Haar measure, `E` the mean. For `B` in `M_N` write `B~ = U B U*`.

Let `u_k` be the largest value of `|E tr(A_1 B_1~ A_2 B_2~ ... A_k B_k~)|`, where all `A_j` and `B_j` have trace `0` and operator norm at most `1`. Let `v_k` be the largest value of `|E tr(B_0~ A_1 B_1~ ... A_k B_k~)|` for such matrices. Exchanging `U` with `U*` and conjugating, one gets the same numbers with the roles of `A` and `B` exchanged. Clearly `v_0 = 0`, and `u_1 = 0`, since `E B~ = tr(B) 1`.

**Fact 1 (concentration).** Let `N >= 3` and let `F(U)` be the trace of a product of matrices of operator norm at most `1`, in which `U` and `U*` occur `s` times together. Then `P(|F - EF| >= e) <= 4 exp(-c_0 e^2 N^2 / s^2)`, and `E|F - EF|^2 <= C_0 s^2/N^2`. For `|F(U) - F(U')| <= s |U - U'|_2 = s N^{-1/2} |U - U'|_HS`, and `SU(N)` has concentration for functions with Lipschitz constant `L` in the metric `|.|_HS`, with `exp(-c N e^2/L^2)` (see E. Meckes, *The random matrix theory of the classical compact groups*, Theorem 5.17; it follows from Ricci curvature of order `N`).

**Fact 2 (loop equation).** Let `M = B_1~ A_2 B_2~ A_3 ... A_k B_k~ A_1` and write `M = M_{<j} B_j~ M_{>j}`. Then

    sum over j of  E[ tr(M_{<j}) tr(B_j~ M_{>j}) - tr(M_{<j} B_j~) tr(M_{>j}) ] = 0.

*Proof.* Let `X` be skew-hermitian with trace `0`. The mean of `tr(Y M)` does not change if `U` is replaced by `e^{sX} U`. The derivative of `B~` at `s = 0` is `XB~ - B~X`. So the sum over `j` of `E tr(Y M_{<j}(X B_j~ - B_j~ X) M_{>j})` is `0`; by linearity this holds for all `X` with trace `0`, and for `X = 1` it is trivial. Take `X = E_{ab}`, `Y = E_{ba}` and sum over `a, b`, with `sum Tr(E_{ba} P E_{ab} Q) = Tr(P) Tr(Q)`. QED

**Lemma 2.** There are `K` and `C_1` such that `u_k <= K k^3/N^2` whenever `N >= C_1 k^3`.

*Proof.* The term `j = 1` of Fact 2 is `E tr M - E tr(B_1~) tr(M_{>1}) = E tr M`, because `tr B_1 = 0`. For `j >= 2` there are two products of traces. Replace the mean of each product by the product of the means; by Fact 1 the error is at most `4 C_0 k^2/N^2` for each. The first product then gives at most `u_{j-1} u_{k-j+1}`: its factors are `tr(B_1~ A_2 ... B_{j-1}~ A_j)` and `tr(B_j~ A_{j+1} ... B_k~ A_1)`. The second gives at most `v_{j-1} v_{k-j}`: its factors are `tr(B_1~ A_2 ... A_j B_j~)` and `tr(A_{j+1} B_{j+1}~ ... B_k~ A_1)`. So

    u_k <= sum_{j=2}^{k} (u_{j-1} u_{k-j+1} + v_{j-1} v_{k-j}) + 8 C_0 k^3/N^2.

In a word for `v_i` with `i >= 1` the first and the last letter are neighbours on the circle: `B_i~ B_0~ = D~ + z`, where `z = tr(B_i B_0)`, `|z| <= 1`, and `D` has trace `0` and `|D| <= 2`. So `v_i <= 2 u_i + v_{i-1}`, and `v_i <= 2(u_1 + ... + u_i)`.

Let `K = 16 C_0` and suppose `u_i <= K i^3/N^2` for all `i < k`. Then `v_i <= 2 K k^4/N^2` for `i < k`, and the sum over `j` is at most `k K^2 k^6/N^4 + 4 k K^2 k^8/N^4 <= 5 K^2 k^9/N^4`. This is at most `K k^3/(2N^2)` if `N^2 >= 10 K k^6`. The last term is `K k^3/(2N^2)`. QED

## 3. Words in the two groups

Let `n >= 1`, `m >= 4n`, and `n d <= 1/16`. Let `S_G u S_H` be the generating set of `G * H`; the length of an element is the sum of the lengths of the letters of its normal form.

A *letter* is `t(l)` or `t(l) - tr t(l)`, with `l != 1` in `G` or in `H`; the first kind is called plain, the second centred. Its trace is at most `d` or `0`. Products of at most `2n` letters have operator norm at most `(1 + d)^{2n} <= e^{1/8} < 2`. Let `T` be the largest value of `|E tr W|` over all words `W` of letters such that

- the factors `G`, `H` alternate also around the circle, so the number of letters is even and at least 2;
- the sum of the lengths of the elements `l` is at most `2n`.

Let `O` be the same for words with an odd number of letters in which the factors alternate along the word (so the first and the last letter are in the same factor), with one letter allowed. The number of letters is at most `2n`, and all elements that occur are in balls of radius `2n`, also after products. Put `h = 4 K n^3/N^2`, and let `N >= C_1 n^3`.

**Step 1: `O <= 3T + 10 d`.** Let `W` be odd. One letter has a trace of at most `d`. Let there be at least three letters, `P` the last and `Q` the first, `P = t(l) - y`, `Q = t(l') - y'`, where `y` and `y'` are `0` or the traces of `t(l)`, `t(l')`, and let `R` be the rest. Then

    tr W = tr(PQR) = tr(t(l)t(l')R) - y tr(t(l')R) - y' tr(t(l)R) + y y' tr R.

The words `t(l')R` and `t(l)R` are of the kind for `T`. If `l l' != 1`, then `t(l)t(l') = t(ll') + e` with `|e|_2 <= d`, so the first term is at most `T + 2d`. If `l l' = 1`, then `t(l)t(l') = 1` exactly, and the first term is `tr R`. The word `R` is odd and has two letters less. Let `O_i` be the largest value for odd words with at most `2i + 1` letters. Then `O_0 <= d` and

    O_i <= 2 d T + max( T + 2d + d^2 O_{i-1}, (1 + d^2) O_{i-1} ).

By induction `O_i <= (1 + d^2)^i (T + 3d + 2 i d T)`. With `i <= n` and `n d <= 1/16` this is at most `(1.01)(1.125 T + 3 d) <= 3T + 10 d`.

**Step 2: `T <= 2d + 2h`.** Let `W = L_1 ... L_{2k}` be a word for `T`, `k <= n`. Going from left to right, replace each plain letter `L_i` by its centred form plus its trace `z_i`, `|z_i| <= d`. This gives

    E tr W = E tr(W centred) + sum over plain i of  z_i E tr(W_i),

where in `W_i` the letters before `i` are centred, `L_i` is left out, and the letters after `i` are as in `W`. After a rotation `W_i` is an odd word, so its mean is at most `O`. The centred word is at most `2 u_k <= 2 K n^3/N^2 <= h` by Lemma 2 (the product of all norms is at most 2). So `T <= h + 2 n d (3T + 10 d)`. With `n d <= 1/16`: `T <= h + (3/8) T + (5/4) d`, so `T <= (8/5) h + 2 d`. Since `T` is finite, this is allowed.

**Step 3.** *For each `x != 1` in `G * H` of length at most `2n`: `|E tr t(x)| <= 16 d + 6 h`.* The normal form of `x` has only plain letters. If the number of letters is even, it is a word for `T`; if it is odd, for `O`. And `3T + 10 d <= 16 d + 6 h`.

## 4. The end of the proof

**The error.** Let `x, y` be in `B(n)`. In the product of the normal forms of `x` and `y`, letters at the seam cancel as long as they are inverse to each other; `t` is exact for this. Then at most two letters `l, l'` of the same factor with `l l' != 1` are replaced by their product, and the word is reduced. So `|t(x)t(y) - t(xy)|_2 <= d`, since `l`, `l'`, `ll'` are in `B(2n)` and `2n <= m`.

**The trace.** Let `x != y` be in `B(n)`. Then `|tr t(x)t(y)*| = |tr t(x)t(y^{-1})| <= |tr t(xy^{-1})| + d`, and `xy^{-1}` has length at most `2n`.

**The choice.** By definition `P_G` and `P_H` do not decrease with `n`. Let `m = C_2 n` and `N` the least integer that is at least `C_2 n^3 max(p, q)`, with `C_2` large. Then `N >= m max(p,q)`, `N >= C_1 n^3`, `d = 11/(C_2 n)` and `h = 4K n^3/N^2 <= 4K/(C_2^2 n^3)`. So `17 d + 6 h <= 1/(4n)` for large `C_2`. By Fact 1 with `s <= 4n` and `e = 1/(4n)`, a given `x` of length at most `2n` has `|tr t(x) - E tr t(x)| >= 1/(4n)` with probability at most `4 exp(-c_0 N^2/(256 n^4)) <= 4 exp(-c_0 C_2^2 n^2/256)`. There are at most `e^{c_1 n}` elements of length at most `2n`, with `c_1` depending on the generating sets. So for large `C_2` some `U` is good for all of them at once. For this `U` and all `x != y` in `B(n)` we have `|tr t(x)t(y)*| <= 1/(2n)`, so

    |t(x) - z t(y)|_2^2 >= 2 - 1/n  >  (sqrt 2 - 1/n)^2     for all |z| = 1,

because `(sqrt 2 - 1/n)^2 = 2 - 2 sqrt 2/n + 1/n^2 <= 2 - 1.8/n` for `n >= 1`. The error is `d < 1/n`. So `P_{G*H}(n) <= N <= 2 C_2 n^3 max(P_G(C_2 n), P_H(C_2 n))`. QED

## 5. The consequences

**The profile `D`.** Clearly `D_{G*H} <= P_{G*H}`.

**Lemma 3.** *`P_G(n) <= (2 D_G(6nl))^l` with `l = ceil(log(2n)/log(5/4))`.* Proof: let `m = 6nl` and let `s : G -> U(k)` be a map as in the definition of `D_G(m)`. Let `w(g)` be the `l`-th tensor power of the direct sum of `s(g)` and the identity of size `k`. The error of the direct sum is less than `1/m`, so by telescoping the error of `w` is less than `l/m < 1/n`. For `g != h` in `B(n)` let `t = tr s(g)s(h)*`. Then `Re t < sqrt 2/m` and `|t| <= 1`, so `|(1 + t)/2|^2 <= (2 + 2 sqrt 2/m)/4 <= (4/5)^2`, since `m >= 6`. So `|tr w(g)w(h)*| <= (4/5)^l <= 1/(2n)`, and `|w(g) - z w(h)|_2^2 >= 2 - 1/n > (sqrt 2 - 1/n)^2` for `|z| = 1`. QED

The Theorem and Lemma 3 give the bound in part 2. If `log D_G(n) <= c n/(log n)^2` for large `n`, then `log D_G(C n log(n+1)) = O(n/log n)`, and its product with `l` is `O(n)`; so if this holds for `G` and `H`, the bound is `e^{O(n)}`. If a normal subgroup of the free group meets `B(n)` only in `1`, then the ball of radius `floor(n/2)` injects into the quotient. So `F(n) >= 3^{floor(n/2)}`, and `e^{O(n)} <= C F(Cn)`. This is part 3.

**The free group.** `P_Z(n) <= 2n + 1` and `D^sof_Z(n) <= 2n + 1` by the cyclic group with `2n + 1` elements. These maps of `Z` are exact homomorphisms, so the maps `t` are exact homomorphisms of `F_2`. So the Theorem gives `P_{F_2}(n) <= C n^4`, and Section 6 gives `D^sof_{F_2}(n) <= C n^7`.

**Direct products.** For the tensor product of `a` and `b` as in Lemma 1, `tr (a(g) (x) b(h)) = tr a(g) tr b(h)`, which is at most `10/m` in absolute value if `(g, h) != 1`, and the errors add. So `P_{G x H}(n) <= P_G(Cn) P_H(Cn)`. A disjoint union of graphs gives the free product of the graph products, a join gives the direct product. This gives the bound for the graphs without an induced path on four vertices, by induction; `r` vertices need `r - 1` steps, and each step costs at most `C n^3`.

**Virtually abelian groups.** The regular representation of `(Z/(2n+1))^e`, seen as a representation of `Z^e`, is an exact homomorphism of dimension `(2n+1)^e`, and its trace is `0` at each difference of two different elements of `B(n)`. If `G` has a normal subgroup `Z^e` of finite index `i`, induce this representation, with a multiple of `n` in place of `n`: the trace is `0` outside `Z^e`, and at `g != 1` in `Z^e` it is a mean of traces at `i` conjugates of `g`, whose lengths are at most a constant times that of `g`. So `P_G(n) <= C n^e`.

## 6. The sofic version

Let `Fix` denote the share of fixed points. As in Lemma 1, from `p = D^sof_G(m)` one gets a map `a : G -> Sym(p)` with `a(1) = 1`, `a(g^{-1}) = a(g)^{-1}`, error at most `10/m` and `Fix(a(g)) <= 10/m` for `1 != g` in `B(m)`. (If `g^2 = 1`, let `a(g)` be the identity at the points that `s(g)^2` moves; this set is invariant under `s(g)`.) Add copies and fixed points to get `N >= m max(p, q)` points; put `d = 11/m`, and `t(h) = U b'(h) U^{-1}` with a uniform random permutation `U`.

*Claim: `E Fix(t(x)) <= 4n(5d + 20 n/N)` for `x != 1` of length at most `2n`, if `N >= 8n` and `m >= 4n`.* Cyclic rotation is an exact conjugation, and letters that are inverse to each other cancel exactly. So `t(x)` is conjugate, up to at most `2n` replacements `t(l)t(l') -> t(ll')` with an error of `d` each, to a single letter or to `t(x')` for a word `x'` whose letters alternate around the circle, with `2k <= 2n` letters. A single letter has `Fix <= d`. For `x'` start at a uniform random point `y` and apply the letters one after the other. The values of `U` and `U^{-1}` are asked one at a time. Call a step bad if a letter fixes the point it is applied to, or if a new value of `U` or `U^{-1}` is a point `z` such that `z` or its image under the next letter is a point that occurred before on the same side of `U`. As long as there is no bad step, each question is new, and the answer is uniform among at least `N - 2n` points. So a step is bad with probability at most `(d N + 4n + 2)/(N - 2n) <= 2d + 12 n/N`. If the path ends in `y`, there was a bad step. There are at most `2n + 1` steps.

If one value `U(z)`, `U(z')` is exchanged, `Fix(t(x))` changes by at most `16 n/N`. So by concentration on the symmetric group (Maurey) it is larger than its mean by `1/(4n)` with probability at most `exp(-c N/n^4)`. With `m = C n^2` and `N` about `C n^5 max(p, q)` the mean is at most `1/(4n)`, and one `U` is good for all `e^{c_1 n}` elements at once. The errors are as in Section 4. QED
