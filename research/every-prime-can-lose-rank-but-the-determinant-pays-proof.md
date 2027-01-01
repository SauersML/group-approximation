---
rg: 2
id: every-prime-can-lose-rank-but-the-determinant-pays-proof
kind: route
title: "Minors against singular values on finite approximations, and Fibonacci segments in the lamplighter group"
target: every-prime-can-lose-rank-but-the-determinant-pays
---

## 0. One finite matrix

Let `M` be an integer matrix of rank `r`, with invariant factors `e_1 | ... | e_r` (Smith normal form).

**Lemma.** `sum_(p,k) #{j : p^k | e_j} log p = sum_j log e_j = log g`, and `log g` is at most `log det'(M)` and at most
the sum over the nonzero rows of `log |row|`,
where `g` is the gcd of the `r x r` minors, `det'` is the product of the nonzero singular values and `|.|` is the
Euclidean norm.

*Proof.* The first equality is unique factorisation, and `g = e_1 ... e_r`. By Cauchy-Binet the sum of the squares of
all `r x r` minors is the `r`-th elementary symmetric function of the eigenvalues of `M^t M`, that is `det'(M)^2`.
Some minor is nonzero, and `g` divides it. So `g^2 <= det'(M)^2`. Also `g <= |minor|`, and by Hadamard a nonzero
`r x r` minor is at most the product of the norms of its `r` rows. A nonzero integer row has norm at least 1. []

The number of `j` with `p` not dividing `e_j` is the rank of `M` mod `p`.

*The exact identity.* The matrix of `r x r` minors of `M` has rank 1, so it is `g u v^t` with `u, v` primitive Plücker
vectors of the column space and the row space. Hence `det'(M) = g |u| |v|`, and `log |u|`, `log |v|` are the heights of
these spaces.

## 1. Theorem 1

Take any finite set `F` of pairs `(p,k)`. By the lemma
`sum_F #{j : p^k | e_j(A_i)} log p <= log det'(A_i)`. Divide by `|V_i|` and take `lim_w`. This gives
`sum_F d_(p,k) log p <= lim_w log det'(A_i) / |V_i|`.

*The bound by `H`.* Let `A` be `m x n`. A row of `A_i` belongs to a row `j` of `A` and a point `v` of `V_i`. For all but
`o(|V_i|)` points `v` the elements of the support of `A` move `v` to different points, and the row then has the norm of
row `j` of `A`. The other rows have bounded norm. So the product of the norms of the nonzero rows is at most
`H(A)^|V_i| C^(o(|V_i|))`, and `lim_w log det'(A_i)/|V_i| <= log H(A)`. With Section 0 this already proves
`sum d_(p,k) log p <= log H(A)`, using nothing about spectral measures.

*The bound by `Delta`.* Let `mu_i` be the spectral distribution of `A_i^* A_i`, normalised by `|V_i|`, and `mu` that of
`A^* A`. Then `mu_i -> mu` weakly, all supported in `[0,K]`, and `mu_i({0}) -> mu({0})` (Lück approximation for integer
matrices over sofic groups: Elek-Szabo; Thom, *Sofic groups and diophantine approximation*). For `0 < e < 1`,

    int_(t>0) log t dmu_i <= int log max(t,e) dmu_i - mu_i({0}) log e.

Let `i` go along `w`, then `e -> 0` (monotone convergence):
`limsup int_(t>0) log t dmu_i <= int_(t>0) log t dmu`. So `lim_w log det'(A_i)/|V_i| <= log Delta(A)`.

So `sum d_(p,k) log p` is at most both `log Delta(A)` and `log H(A)`. (For matrices that are not injective
`Delta(A)` can exceed `H(A)`.) []

## 1b. The parameter version

Let `M(t)` be a finite matrix over `F[t]` of rank `r` over `F(t)`, and `g` the gcd of its `r x r` minors. The number of
invariant factors of `M` divisible by `t - lambda` is `r - rank M(lambda)`, so
`sum_lambda (r - rank M(lambda)) <= deg g <= sum over the rows of their degree`. Apply this over the algebraic closure
to `M = A_i`, whose rows have the degrees of the rows of `A`, for a finite set of `lambda`; divide by `|V_i|` and take
`lim_w`. Here `rk(A) = lim_w rank_(F(t))(A_i)/|V_i|`. Over a finite field the `[F(lambda):F]` conjugates of `lambda`
give the same rank. []

## 2. Theorem 2

Let `Q` be amenable and locally indicable and `F` a field. Then `F Q` is an Ore domain, and for its Ore division ring
`D`, which is the Hughes-free one, the rank of a matrix `B` over `D` is `lim rank_F(B_T)/|T|` along a Følner sequence
`T` (Linnell, Lück and Sauer, *The limit of F_p-Betti numbers of a tower of finite covers with amenable fundamental
groups*). Here `B_T` is the finite matrix of `x -> x B` restricted to rows supported on `T`. Its rows are translates of
rows of `B`, so they have exactly the norms of the rows of `B`. For `F = Q` this limit is the `L^2` rank.

Apply the lemma to `M = B_T` for an integer matrix `B`, with `k = 1` and a finite set of primes, divide by `|T|` and
take the limit:

    sum_p (rk_Q(B) - rk_p(B)) log p <= log H(B).                                    (1)

Now let `G` be residually (amenable and locally indicable). The finitely many entries of `A` lie in a finitely
generated subgroup, so `G` may be taken countable. There is a descending chain of normal subgroups with trivial
intersection and amenable locally indicable quotients `G/G_i`, and for every field `F` the rank of `A` over the
Hughes-free division ring of `F G` equals the rank of its image over that of `F[G/G_i]` for all large `i`
(Avramidi-Lück, Remark 4.30). Take `i` so large that this holds for `Q` and for a given finite set of primes. The image
`B` of `A` has `H(B) <= ` the value `H(A)` when `G_i` separates the support of `A`, which holds for large `i`. So (1)
gives `sum over the set of (rk(A) - rk_p(A)) log p <= log H(A)`. The differences are nonnegative integers. Hence the
product formula, and `rk_p = rk` if `p > H(A)`.

For a chain complex, `b_n = (number of n-cells) - rk(d_n) - rk(d_(n+1))` in each characteristic. []

## 2b. Theorem 2b

We may take `G` finitely generated, by a subgroup that contains the support of `A` and representatives of all cosets
of `E`, so the index stays `M`. For every field `F` the rank of `B` over `F G` is `lim rank_F(B[T])/|T|` along a
Følner sequence `T`, where `B[T]` is the finite matrix with both rows and columns cut down to `T` (Linnell, Lück and
Sauer, arXiv:1003.0434, Theorem 2.2). Cutting down does not increase row norms, so (1) holds for `G`. Restricting to
`E`, which has index `M`, multiplies the number of rows and columns by `M` and gives `rk_E = M rk_G` in every
characteristic. `F E` has no zero divisors and is an Ore domain, and the rank over its division ring is the Følner
limit (same paper, Sections 3 and 5, with Remark 1.1). So `M rk_G` is an integer. Hence `rk(A) - rk_p(A)` is 0 or at
least `1/M`, and (1) gives `p^(1/M) <= H(A)` for every bad prime. []

## 3. Theorem 3

`G = (sum over j in Z of Z/2) x| Z`. Write `a_j = t^j a t^(-j)`.

*Invertible over C.* `A = 6 + u` with `|u|_1 = 4`, so `A` is invertible in `l^1(G)`. In particular `A x = 0` has no
solution `x != 0` in `l^2(G)`, and `rk(A) = 1`.

*p = 2.* Mod 2, `A = t(1+a) + (1+a) t^(-1)`, and `x = (1+a_0)(1+a_1)` is not 0. As `(1+a_j)^2 = 0`, both
`(1+a_0) x = 0` and `(1+a_0) t^(-1) x = (1+a_0)(1+a_(-1))(1+a_0) t^(-1) = 0`. So `A x = 0`.

*p odd.* In `F_p[G]` let `f_j = (1+a_j)/2` and `f'_j = 1 - f_j`. These are commuting idempotents, and
`A = 6 + 2 f_1 t + 2 f_0 t^(-1)`. Let `n >= 1` and

    q = f'_0 f_(-1) f_(-2) ... f_(-(n-1)) f'_(-n),      x = sum_(k=1..n) c_k t^k q,   c_k in F_p.

Then `q != 0`, and the elements `t^k q` are linearly independent. From `f_1 t^(k+1) = t^(k+1) f_(-k)` and
`f_0 t^(k-1) = t^(k-1) f_(1-k)`,

    2 f_1 t (t^k q) = 2 t^(k+1) f_(-k) q,       2 f_0 t^(-1) (t^k q) = 2 t^(k-1) f_(1-k) q.

Now `f_(-k) q = q` for `k < n` and `= 0` for `k = n`; and `f_(1-k) q = q` for `1 < k <= n` and `= 0` for `k = 1`.
So `A x = sum_m (M c)_m t^m q`, where `M` is the `n x n` tridiagonal matrix with 6 on the diagonal and 2 next to it.
Its determinant `d_n` is `2^n e_n` with `e_n = 3 e_(n-1) - e_(n-2)`, `e_0 = 1`, `e_1 = 3`. So `e_n = F_(2n+2)`.

The Fibonacci sequence mod `p` is periodic and starts at 0, so `p | F_m` for some `m >= 1`, and then `p | F_(2m)`.
Here `m >= 4`, since `F_1, F_2, F_3 = 1, 1, 2`. With `n = m - 1` we get `p | det M`. So some `c != 0` has `M c = 0`,
and then `x != 0` and `A x = 0`.

*Rank.* Let `x != 0` with finite support `S` and `A x = 0`. In a sofic approximation the vectors
`x_v = sum_g x(g) delta_(g v)` satisfy `A_i x_v = 0` for all good points `v`. One can choose at least
`|V_i| (1 - o(1)) / |S|^2` good points with disjoint `S v`. So `rank_(F_p)(A_i)/|V_i| <= 1 - (1 - o(1))/|S|^2`, and
`rk_p(A) < 1`. By Theorem 1, `sum_p (1 - rk_p(A)) log p <= log H(A) = log sqrt(40)`. []
