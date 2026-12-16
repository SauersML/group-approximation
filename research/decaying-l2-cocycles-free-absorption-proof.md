---
rg: 2
id: decaying-l2-cocycles-free-absorption-proof
kind: route
title: A free pair on which the cocycles do not vanish gives one long word with cocycle value near delta_e, and the flow of that cocycle moves L(G) onto L(G * Z)
target: decaying-l2-cocycles-give-free-absorption
requires:
  - weighted-l2-cocycles-integrate-to-automorphisms
---

`U(G)` is the *-algebra of operators affiliated with `L(G)`, with the topology of
convergence in measure. Vectors of `l^2(G)` are elements of `U(G)`, and `l^2(G)` is a
right `L(G)`-module. "Real" means fixed by the conjugation `J` of coefficients;
sums, products, adjoints, inverses and real functional calculus of real elements
are real. For `g` in `G` write `g` for `u_g`. Two outside inputs beyond the prerequisite:
Linnell's theorem that for torsion-free `G` the strong Atiyah conjecture over `Q`
makes the division closure `K` of `QG` in `U(G)` a skew field, and the free central
limit theorem.

## Step 1. A free pair and a derivation that sees it

*Claim.* There are `a, b` in `G` that freely generate a free group and a derivation
`d : G -> K`, `d(gh) = d(g) + g d(h)`, with `d(b) = 0` and `d(a) != 0`.

Let `s_1, ..., s_n` generate `G`. Derivations `G -> K` form a right `K`-space, the solutions
`(d(s_i))` in `K^n` of the linear system given by the Fox derivatives of all relators.
The rank of this system is at most `n`, so finitely many relators attain it, and
ranks over `K` are von Neumann ranks. So this space has the dimension of the space
`Z^1(G; U(G))`, which is `beta_1^(2)(G) + 1 > 1` as `G` is infinite and finitely generated. The inner ones
`g -> (g-1) z` have dimension 1. So some derivation `d'` is not inner. Fix `b != e`
in `G`; it has infinite order and `b - 1` is invertible in `K`. Subtract from `d'` the
inner derivation with `z = (b-1)^{-1} d'(b)`. The result `d` is not inner and
`d(b) = 0`. So `d(a) != 0` for some `a`.

Suppose `a, b` are not free generators. Take a nonempty reduced word `r` in `a, b` of
minimal length that is trivial in `G`. Then `r` is cyclically reduced and its proper
prefixes are distinct in `G`. The Fox derivative `r_a` of `r` in `ZG` is the sum of the
prefixes that end just before a letter `a`, minus the sum of the prefixes that end just
after a letter `a^{-1}`. A prefix of the first kind and one of the second kind are
different elements, since `a^{-1} a` does not occur in `r` cyclically. So `r_a != 0`,
unless `r` is a power of `b`, which is impossible. But
`0 = d(r) = r_a d(a) + r_b d(b) = r_a d(a)` in the skew field `K`, so `d(a) = 0`, a
contradiction.

## Step 2. Decaying cocycles see the pair

For a cocycle `c` with values in `U(G)` put

```text
zeta(c) = (b-1)^{-1} c(b),     y(c) = (1-a)^{-1} ( c(a) - (a-1) zeta(c) )     in U(G).
```

(`a-1` and `b-1` are injective, so invertible in `U(G)`.) `y` is right linear, `y(c) = 0`
for inner `c`, and `y` is continuous on complex `l^2`-cocycles.

*Claim.* For every `delta > 0` there are decaying `c_1, ..., c_r` and real
`B_1, ..., B_r` in `L(G)` such that `q = sum y(c_i) B_i` satisfies `||q|| <= 1` and
`||1 - q||_2 < delta`, and `Z = sum zeta(c_i) B_i` is bounded.

Let `e` be a projection in `L(G)` with `e y(c) = 0` for all decaying `c`. By continuity
and assumption 2, `e y(c) = 0` for all `l^2`-cocycles. Let `p_n` in `L(G)` be the spectral
projection of `sum d(s_i)^* d(s_i)` for `[0,n]`. Then `g -> d(g) p_n` is an `l^2`-cocycle
and `y(d p_n) = (1-a)^{-1} d(a) p_n`. So `e (1-a)^{-1} d(a) p_n = 0`, and `n -> infinity`
gives `e (1-a)^{-1} d(a) = 0`. As `(1-a)^{-1} d(a)` is invertible, `e = 0`.

So the left supports of the `y(c)`, `c` decaying, have supremum 1. By normality of the
trace there are finitely many `c_i` such that the support `l` of
`P = sum y(c_i) y(c_i)^*` satisfies `||1 - l||_2 < delta/3`. Let
`f_n(s) = 1/s` on `[1/n, n]` and 0 elsewhere, and `B_i' = y(c_i)^* f_n(P)`, which is
bounded. Then `sum y(c_i) B_i' = 1_{[1/n,n]}(P)`, which tends to `l`. Fix `n` with
`||1 - 1_{[1/n,n]}(P)||_2 < 2 delta/3`. Let `p` be a spectral projection of
`|sum zeta(c_i) B_i'|` for a bounded interval with `||1-p||_2 < delta/3`, and
`B_i = B_i' p`.

## Step 3. A long word

For `m >= 1` put `M = m+2`, `r_j = M^j - M^{j-1}`, and

```text
v_m = a^{r_1} b^{r_1} a^{r_2} b^{r_2} ... a^{r_m} b^{r_m},
g_j = a^{r_1} b^{r_1} ... a^{r_{j-1}} b^{r_{j-1}},    h_j = g_j a^{r_j},
R_m = sum_{j=1}^m (g_j - h_j)     in ZG.
```

(These words are from version 1 of Shlyakhtenko, arXiv:2610.19590.) For every cocycle `c`,

```text
(1)    c(v_m) = (v_m - 1) zeta(c) + R_m y(c).
```

Indeed `c(g) = (g-1) zeta(c) + z(g)` with `z(b) = 0` and `z(a) = (1-a) y(c)`, so
`z(a^k) = (1 - a^k) y(c)` and `z(v_m) = sum_j g_j (1 - a^{r_j}) y(c)`.

*Claim.* The spectral measures `nu_m` of `R_m R_m^* / 2m` converge in moments to
`(1/2pi) sqrt((4-s)/s) ds` on `(0,4)`.

Leave out `g_1 = e`, which changes `R_m/(2m)^{1/2}` by `O(m^{-1/2})` in operator norm,
hence in every `L^{2p}` norm. The other `2m-1`
elements are called letters. Consider a word in at most `2p` letters and inverses that
is trivial in `G`, let `t_k` (`k >= 2`) and `s_k` (`k >= 1`) be the total degrees of `g_k` and `h_k` in it, and
`M > 4p + 1`. The degree in `b` gives `sum (t_k + s_k)(M^{k-1} - 1) = 0`, the degree in `a`
gives `sum t_k (M^{k-1}-1) + s_k (M^k - 1) = 0`. Subtracting, `sum s_k M^{k-1} = 0`, so all
`s_k = 0` as `|s_k| <= 2p < M/2`. Then `sum t_k M^{k-1} = sum t_k`; the left side is
divisible by `M` and the right side is smaller than `M`, so both are 0 and all
`t_k = 0`. Hence in the `p`-th moment of `R_m R_m^*/2m` only terms contribute in which
each letter occurs equally often with exponent `1` and `-1`, so with at most `p` different
letters. Terms with fewer than `p` letters contribute `O(1/m)` in total. So do the
sets of `p` letters that are not of the following kind: indices `3 <= j_1 < ... < j_p`
with `j_{i+1} - j_i >= 2`, and one of `g_{j_i}`, `h_{j_i}` for each `i`. A set of this kind
is free: with `x_i` its elements and `x_0 = e`, each `d_i = x_{i-1}^{-1} x_i` is a
positive alternating word with at least 3 syllables, and all syllables of the same
generator in `v_m` have different exponents. So in a reduced word in the `d_i` two
neighbouring factors can merge at most one syllable and never cancel it completely,
and the word is not trivial. So the moments have the same limits as those of
`(2m)^{-1/2}` times a signed sum of free Haar unitaries, which by the free central
limit theorem tends to a circular element. This proves the claim. In
particular `sup_m ||R_m||_4 / (2m)^{1/2} < infinity`, and the limit has no atom at 0.

## Step 4. A small decaying cocycle with value near delta_e

*Claim.* For every finite `E` in `G` and `eta > 0` there are a decaying cocycle `c` and `v`
in `G` with `||c(g)||_2 < eta` for `g` in `E` and `||c(v) - delta_e||_2 < eta`.

Let `lambda > 0` and `X_m = R_m^* (R_m R_m^* + 2 m lambda)^{-1}`, a real element of `L(G)`
with `||X_m|| <= (8 m lambda)^{-1/2}`. With `c_i`, `B_i`, `q`, `Z` from Step 2 put
`k_i = B_i X_m`. By (1),

```text
sum_i c_i(v_m) k_i  =  (v_m - 1) Z X_m + R_m q X_m
                    =  1 - (1 - R_m X_m) - R_m (1-q) X_m + (v_m - 1) Z X_m.
```

- `||1 - R_m X_m||_2^2 = int (lambda/(s+lambda))^2 d nu_m(s)`. Its limit for
  `m -> infinity` tends to 0 for `lambda -> 0`, since the limit law has no atom at 0.
- `||R_m (1-q) X_m||_2 <= ||R_m||_4 ||1-q||_4 ||X_m|| <= C lambda^{-1/2} ||1-q||_4`, and
  `||1-q||_4^4 <= 4 ||1-q||_2^2 <= 4 delta^2`.
- `||(v_m - 1) Z X_m||_2 <= 2 ||Z|| ||X_m|| -> 0` for `m -> infinity`.

Choose first `lambda`, then `delta` (and with it the `c_i`, `B_i`), then `m`. So
`sum c_i(v_m) k_i` is as close to `1 = delta_e` as we like, and
`||sum c_i(g) k_i||_2 <= sum ||c_i(g)||_2 ||B_i|| ||X_m||` is small for `g` in `E`.
Finally, by Kaplansky density there are `k_i'` in `RG` (finite support, real) with
`||k_i'|| <= ||k_i||` that converge strongly to `k_i`, and so do their adjoints (bounded
sets in a finite von Neumann algebra). Then `c_i(g) k_i' -> c_i(g) k_i` in
`l^2` for each of the finitely many `g` in question. So `c = sum c_i k_i'` has the wanted
properties, and it is decaying: right convolution by a finitely supported function
preserves exponential decay.

## Step 5. An automorphism that carries a word close to the new generator

Let `S` be a semicircular element free from `L(G)` and `M = L(G) * W*(S)`. Let
`theta : [-2,2] -> [-pi, pi]` be the continuous increasing function for which
`C = e^{i theta(S)}` is a Haar unitary. It generates `W*(S)`, so `M = L(G * <C>)`.

*Claim.* For every finite `E` in `G` and `eta > 0` there are a trace-preserving
automorphism `alpha` of `M` and `v` in `G` with `||alpha(u_g) - u_g|| < eta` for `g` in `E` and
`||alpha(u_v) - C|| < eta`.

Choose a real polynomial `p` with `tau(p(S)) = 0` and `|p - theta| < eta/2` on `[-2,2]`,
and `T = p(S)`, so `||T|| <= 5` for small `eta`. Take `c`, `v` from Step 4 with bound
`eta/30`. The cocycle `c` satisfies (W) of the prerequisite, because it is decaying.
So there is an automorphism `beta = beta_1` of `M` with `||beta(u_g) - u_g|| < eta` on `E`
and

```text
||beta(u_v) - C u_v|| <= 15 ||c(v) - delta_e||_2 + ||e^{ip(S)} - e^{i theta(S)}|| < eta.
```

The automorphism of `G * <C>` that fixes `G` and sends `C` to `C v` extends to an
automorphism `gamma` of `M`. Put `alpha = gamma^{-1} beta`. Then
`alpha(u_g) - u_g = gamma^{-1}(beta(u_g) - u_g)` and
`alpha(u_v) - C = gamma^{-1}(beta(u_v) - C u_v)`.

## Step 6. The isomorphism

Let `1 <= n <= infinity` and let `M_n = L(G * F_n)`, where `F_n` is freely generated by
`C_1, C_2, ...`. Put `N = L(G)`.

*Claim.* For `z` in `M_n`, a finite `E` in `G` and `eps > 0` there are a trace-preserving
automorphism `alpha` of `M_n` and `y` in `N` with `||alpha(u_g) - u_g||_2 < eps` for `g` in `E` and
`||alpha(y) - z||_2 < eps`.

We may assume that `z = Q(u_{g_1}, ..., u_{g_l}, C_1, ..., C_k)` for a noncommutative
*-polynomial `Q` and a finite `k`, since such elements are `||.||_2`-dense. Step 5, applied
to `L(G * <C_i>)` and extended by the identity on the other `C_j`, gives automorphisms
`alpha_i` of `M_n` and `v_i` in `G` such that `alpha_i(u_{v_i})` is close to `C_i`,
`alpha_i(u_g)` is close to `u_g` on a prescribed finite set `E_i`, and `alpha_i(C_j) = C_j`
for `j != i`. Choose them in the order `i = k, k-1, ..., 1`, and put

```text
y_i = Q(u_{g_1}, ..., u_{g_l}, C_1, ..., C_i, u_{v_{i+1}}, ..., u_{v_k}),     y_k = z,  y_0 in N.
```

When `alpha_i` is chosen, `v_{i+1}, ..., v_k` are known. Let `E_i` contain them, `E`, and
`g_1, ..., g_l`. The unitary `u_{v_i}` occupies one variable of `Q`, so the required
precision depends only on `Q`, not on the length of `v_i`. So we can get
`||alpha_i(y_{i-1}) - y_i|| < eps/k` and `||alpha_i(u_g) - u_g|| < eps/k` on `E`. Then
`alpha = alpha_k alpha_{k-1} ... alpha_1` and `y = y_0` satisfy the claim.

*Baire argument* (as in Shlyakhtenko, arXiv:2610.19590, Proposition 1.1). Let `X` be the
closure, for pointwise convergence in `||.||_2`, of the set of restrictions to `N` of
trace-preserving automorphisms of `M_n`. It consists of normal trace-preserving
embeddings `N -> M_n` and it is a complete metric space. For `z` in `M_n` and `eps > 0` the
set `O(z, eps)` of `phi` in `X` with `||phi(y) - z||_2 < eps` for some `y` in `N` is open. It is
dense: for an automorphism `alpha_0` apply the claim to `alpha_0^{-1}(z)`. Then
`alpha_0 alpha` restricted to `N` is in `O(z, eps)` and close to `alpha_0` on any given
finite subset of `N`.

So there is `Phi` in `X`, as close to the inclusion as we like on a finite set, that lies
in `O(z_j, 1/m)` for all `m` and a dense sequence `z_j` of `M_n`. Then `Phi(N)` is
`||.||_2`-dense in `M_n`, and `Phi(N) = M_n`.

## Step 7. A spectral gap gives assumption 2

Let `G = <s_1, ..., s_n | r_1, ..., r_m>` and `J` be the `m x n` matrix of Fox derivatives,
acting by left convolution. Real cocycles correspond to the real part of `ker J` by
`c -> (c(s_i))`. If `J` has closed range, 0 is isolated in the spectrum of `J^* J` (or not in
it), so the projection `P` onto `ker J` is `(1/2 pi i)` times the integral of
`(z - J^* J)^{-1}` over a small circle around 0. Let `W_eps` be multiplication by
`e^{eps |x|}`. Since `| |g^{-1} x| - |x| | <= |g|`, the operators
`W_eps J^* J W_eps^{-1}` are bounded and tend to `J^* J` in norm for `eps -> 0`. So for small
`eps` the resolvents exist and are bounded on the weighted space for all `z` on the
circle, and `P` maps finitely supported vectors into `l^2(e^{2 eps |x|})^n`. The vectors
`P k`, `k` in `(RG)^n`, are decaying cocycles and dense in the real part of `ker J`. The
range of `J` is closed exactly if `H^2(G; l^2(G))`, the quotient of a closed subspace of
`l^2(G)^m` by this range, is Hausdorff.
