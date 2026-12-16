---
rg: 2
id: first-bounded-degree-of-thin-groups-not-hausdorff-proof
kind: route
title: "A product formula in the first degree that is left, the diagonal at the level of cocycles, and the closed graph theorem for uniform constants"
target: first-bounded-degree-of-thin-groups-not-hausdorff
requires:
  - thin-self-wreathing-groups-have-no-bounded-h2
  - contracting-group-that-is-not-amenable
  - multispinal-groups-need-not-be-amenable
---

Coefficients are the real numbers. The three pages under `requires` are used only for the examples in Section 5.

`C^m` is the Banach space of bounded functions on `G^m` that are *normalized*: they are 0 if one of the arguments is 1. `d : C^m -> C^(m+1)` is the usual coboundary,

    (df)(g_1,...,g_(m+1))  =  f(g_2,...)  +  sum over i of (-1)^i f(..., g_i g_(i+1), ...)  +  (-1)^(m+1) f(g_1,...,g_m) .

The normalized bounded functions give the same bounded cohomology as all bounded functions. `Z^m` is the space of cocycles in `C^m`. For a word `v` and `g_1, ..., g_m in G` put

    (g_1,...,g_m)|v  =  ( g_1|g_2...g_m(v),  g_2|g_3...g_m(v),  ...,  g_m|v ) .

## 1. A product formula

**(1.1)** *Let `A` and `B` be groups with `H_b^j(B) = 0` for `0 < j < n`, `n >= 1`. Then every `c in H_b^n(A x B)` is `pi_A^*(c|A) + pi_B^*(c|B)`.*

*Proof.* `H_b(A x B)` is the cohomology of the total complex of `K^(p,q) = l^infinity(A^p x B^q)` with the coboundaries `d_A` and `d_B`. (The maps of Eilenberg and Zilber between the chains of `A x B` and the products of chains of `A` and `B`, and the homotopies, are sums of a number of terms that depends only on the degree. So they are bounded for the `l^1` norms, and their duals act on bounded functions.) We use the dual of the shuffle map, which goes from the products of chains to the chains of `A x B`. Then `c|B` is the component in `K^(0,n)`, the pullback of a cocycle of `B` is a cocycle with only this component, and the pullback of a cocycle of `A` is one with only a component in `K^(n,0)`. On `K^(0,q)` the coboundary `d_A` is 0.

*For fixed `p` the complex `K^(p,*)` has no cohomology in the degrees `0 < q < n`.* For `H_b^q(B) = 0` says that the coboundary maps the bounded functions on `B^(q-1)` onto the bounded cocycles on `B^q`. Both are Banach spaces, so by the open mapping theorem there is a constant such that every cocycle `b` has a primitive of norm at most this constant times `|b|`. Choose such a primitive for each point of `A^p` separately.

Let `w` be a cocycle for `c - pi_B^*(c|B)` with components `w^(p,n-p)`. We may assume `w^(0,n) = 0`. Then `d_B w^(1,n-1) = 0`, up to sign, so if `n - 1 > 0` it is `d_B t` with `t in K^(1,n-2)`. Subtract the total coboundary of `t`, up to sign. Now `w^(1,n-1) = 0`. Go on in this way until only `w^(n,0)` is left. It is a cocycle on `A`. So `c - pi_B^*(c|B) = pi_A^*(a)` for some `a in H_b^n(A)`. Restrict to `A`: the pullback from `B` becomes 0, so `a = c|A`. QED

From now on let `G` and `n` be as in the theorem. By induction on the number of factors, with `B = G` in each step, every `c in H_b^n(G^X)` is the sum of the pullbacks of its restrictions to the factors.

## 2. One level

Define linear maps on `C^m`, for all `m >= 1`:

    (S f)(g_1,...,g_m)  =  sum over x in X of  f( (g_1,...,g_m)|x ) ,
    (T f)(g_1,...,g_m)  =  |X|^(-1)  f( D(g_1), ..., D(g_m) ) ,

where `D(g) in G^X` is the element with all sections equal to `g`. Both commute with `d`: for `T` because `D` is a homomorphism, for `S` because of `(gh)|x = g|h(x) . h|x` and because `h` permutes `X` (as in Section 3 of the proof for degree 2). And

    |S f| <= |X| |f| ,        |T f| <= |X|^(-1) |f| .

**(2.1)** *For `z in Z^n` the cocycles `z` and `S T z` represent the same class.*

*Proof.* Let `c` be the class of `z`. All restrictions of `c` to the factors of `G^X`, seen as classes on `G`, are equal, because an element of `G` with trivial sections takes one factor to the other and conjugation acts trivially. Call this class `c_1`. By Section 1 the restriction of `c` to `G^X` is the sum of the `pi_x^*(c_1)`. Compose with `D`: the class of `|X| T z` is `|X| c_1`. So `T z` represents `c_1`. The restriction of `S T z` to `G^X` is the sum of the pullbacks of `T z`, so it represents the restriction of `c`. Restriction to a subgroup of finite index is injective. QED

**(2.2)** *There is `C` such that for every `z in Z^n` there is `y in C^(n-1)` with `z - S T z = d y` and `|y| <= C |z|`.*

*Proof.* Let `E` be the Banach space `C^(n-1)` modulo the kernel of `d`. `d` induces an injective continuous map `E -> Z^n`. By (2.1) the continuous linear map `1 - S T` on `Z^n` has its values in the image of `E`. So it defines a linear map `P : Z^n -> E`. Its graph is closed: if `z_i -> z` and `P z_i -> e`, then `d e` is the limit of `z_i - S T z_i`, which is `z - S T z = d P z`, and `d` is injective on `E`. By the closed graph theorem `P` is continuous. QED

(For `n = 1` read `C^0` as the constants, with `d = 0`; then `Z^1 = 0`, and there is nothing to prove.)

## 3. All levels

Let `z in Z^n`, and `z_k = T^k z`, so `|z_k| <= |X|^(-k) |z|`. Choose `y_k` for `z_k` by (2.2): `z_k - S z_(k+1) = d y_k` and `|y_k| <= C |X|^(-k) |z|`. Put `b_k = S^k z_k` and `Y_k = S^k y_k`. Then `b_0 = z` and

    (3.1)   b_k - b_(k+1)  =  d Y_k .

`S^k f` is the sum of `f( (g_1,...)|v )` over all words `v` of length `k`. As `f` is normalized, only the words with `g_m|v != 1` contribute, where `g_m` is the last argument. So

    (3.2)   |b_k(g_1,...,g_n)|  <=  |z| share_k(g_n) ,      |Y_k(g_1,...,g_(n-1))|  <=  C |z| min share_k(g_i) .

The minimum is over all `i`: the `i`-th entry of `(g_1,...)|v` is the section of `g_i` at the word `g_(i+1)...g_(n-1)(v)`, which runs through all words of length `k` when `v` does.

In particular `|b_k| <= |z|`, and `b_k` tends to 0 at every place, since `G` is thin.

## 4. Proof of the theorem

*Item 1.* An `l^1`-cycle is a sum `q = sum of a_i s_i` with `s_i in G^n`, `sum of |a_i|` finite, and boundary 0. By (3.1) `z` and `b_k` differ by the coboundary of a bounded function, so they have the same value on `q`. The value of `b_k` on `q` is the sum of the `a_i b_k(s_i)`. It tends to 0 by dominated convergence. So `z` is 0 on `q`. In particular `z` is 0 on all finite cycles, and so it is the coboundary of some function, bounded or not: its class in `H^n(G; R)`, the dual space of `H_n(G; R)`, is 0.

*Item 2.* Let `H_b^n(G)` be Hausdorff. Then `d(C^(n-1))` is closed in `Z^n`, and by the open mapping theorem there is `C''` such that `z - b_k = d u_k` with `|u_k| <= C'' |z - b_k| <= 2 C'' |z|`. The functions with this bound form a compact space for pointwise convergence. Let `u` be a cluster point of the `u_k`. At every place `b_k` tends to 0, so `z = d u`, and `u` is bounded. So the class of `z` is 0.

*Item 3.* By (3.2) the sum `u = Y_0 + Y_1 + Y_2 + ...` converges at every place, and by (3.1) `z - b_k = d(Y_0 + ... + Y_(k-1))`. Let `k` go to infinity: `z = d u`. Let `L` be the smallest of the `l(g_i)`. The minimum in (3.2) is at most `min(1, A L rho^k)`. The number of `k` with `A L rho^k >= 1` is at most `1 + log(1 + A L)/log(1/rho)`, and the sum over the other `k` is at most `1/(1 - rho)`. So `|u|` is at most `C |z|` times the sum of these two numbers. This is the bound, with a constant `C'` that does not depend on `z`.

*Item 4.* Matsumoto and Morita proved for every group (Proc. AMS 94 (1985), 539-544; quoted from Frigerio's book, [arXiv:1610.08339](https://arxiv.org/abs/1610.08339), Corollary 6.9): the map `H_b^n(G) -> H^n(G)` is injective if and only if there is `K` as in item 4. By item 1 this map is 0. So it is injective if and only if `H_b^n(G) = 0`. QED

## 5. The examples

In both groups `share_k(q) = 0` for `q in Q` and `k >= 1`, and `share_k(m(q)) <= 2 (N/|X|)^(k-1)` with `N = |Y| < |X|` (Section 4 of the proof for degree 2). `share_k(gh) <= share_k(g) + share_k(h)`, since `h` permutes the words of length `k`. So `share_k(g) <= A l(g) rho^k` with `rho = N/|X|` and a suitable `A`. `H_b^1(G) = 0` for every group, and `H_b^2(G) = 0` by the degree 2 theorem. So the theorem applies with `n = 3`.

## 6. An invariant mean, used only in "What we tried"

**(6.1)** *Let `G` be thin, `x_1 x_2 ...` an infinite word, `v_k` its beginning of length `k`, and `D` the group of all `g` that fix some `v_k` and have trivial section there. Then there is a `G`-invariant mean on `G/D`.*

*Proof.* Fix `k`. For every word `w` of length `k` there is `h_w in G` with `h_w(v_k) = w` and `h_w|v_k = 1`, since `Q` is transitive and `G` is isomorphic to `G wr_X Q`. The cosets `h_w D` are different for different `w`: if `h_w = h_w' d` with `d in D`, then `d` fixes the infinite word, so `w = w'`. If `g|w = 1`, then `g h_w` takes `v_k` to `g(w)` and has trivial section at `v_k`, so `g h_w D = h_(g(w)) D`. So `g` moves the uniform measure on the `|X|^k` cosets `h_w D` by at most `2 share_k(g)` in the `l^1` norm. This tends to 0. Every cluster point of these measures in the space of means is invariant. QED

An element `d in D` permutes, for every `j`, the words `x_1...x_(j-1) x` with `x != x_j`. So `D_0`, the direct sum of the copies of `G` behind all these words, is normal in `D`. If `d` has trivial section at `v_k`, it fixes these words for all `j > k`. So `D/D_0` embeds in a direct sum of finite groups. It is locally finite, hence amenable, and there is also an invariant mean on `G/D_0`. By Monod's theorem on co-amenable subgroups (used in the same form in [arXiv:2112.13741](https://arxiv.org/abs/2112.13741), proof of Theorem 4) the restriction `H_b^n(G) -> H_b^n(D_0)` is injective.
