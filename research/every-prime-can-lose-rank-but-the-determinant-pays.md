---
rg: 2
id: every-prime-can-lose-rank-but-the-determinant-pays
kind: claim
title: "Over a sofic group the rank lost by an integer matrix mod p, summed over all p with weight log p, is at most the logarithm of its Fuglede-Kadison determinant; an element of the lamplighter group ring that is invertible over C is a zero divisor mod every prime"
---

**The question.** Take a matrix `A` over the group ring `Z[G]`. It has a rank over `Q` and a rank over each `F_p`,
measured per group element. How different can they be, and for how many primes?

**Answer.** Every prime can lose rank. But the total loss is bounded by the size of `A`.

**Setting.** `G` is sofic, `V_i` is a sofic approximation, `A_i` is the integer matrix that `A` gives on `V_i`, and
`w` is a nonprincipal ultrafilter. Put `rk(A) = lim_w rank_Q(A_i)/|V_i|`, which is the usual `L^2` rank,
`rk_p(A) = lim_w rank_{F_p}(A_i)/|V_i|`, and `d_(p,k)(A) = lim_w #{invariant factors of A_i divisible by p^k}/|V_i|`.
So `d_(p,1) = rk - rk_p`. Let `Delta(A)` be the Fuglede-Kadison determinant of `|A|` (on the complement of the kernel),
and `H(A)` the product over the rows of `A` of `max(1, l^2 norm of the row)`.

**Theorem 1 (the determinant pays for all primes at once).**

    sum over primes p, sum over k >= 1:   d_(p,k)(A) log p   <=   min( log Delta(A), log H(A) ).

In particular `Delta(A) >= product over p of p^(rk(A) - rk_p(A))`, and `0 <= rk(A) - rk_p(A) <= log H(A) / log p`.

So the ranks mod `p` tend to the rank over `Q` as `p -> infinity`, at a speed that depends only on the row norms of
`A`, not on `G` or on the approximation. If `Delta(A) = 1`, the rank is the same in every characteristic. The first
inequality sharpens the determinant conjecture `Delta(A) >= 1`, which Elek and Szabo proved for sofic groups.

**The same with a parameter in place of the prime.** Let `F` be any field, `A` a matrix over `F[t][G]`, and `D` the sum
over the rows of `A` of the largest degree in `t`. Let `rk(A)` be its rank at the generic point, over `F(t)`. Then

    sum over all lambda in the algebraic closure of F of ( rk(A) - rk(A(lambda)) )   <=   D.

So a sofic group ring pencil loses rank at only countably many parameters, with total loss at most `D`. In particular,
over a finite field `F` with `q` elements, `rk(A) - rk(A(lambda)) <= D / [F(lambda) : F]`: ranks at points of large
degree converge to the generic rank.

**Theorem 2 (an explicit set of bad primes).** Let `G` be residually (amenable and locally indicable), and let
`rk_p` be the rank over the Hughes-free division ring of `F_p G`, which is an integer for each matrix. Then

    product over p of p^(rk(A) - rk_p(A))   <=   H(A).

So `rk_p(A) = rk(A)` for **every prime `p > H(A)`**. For a free finite `G`-CW complex `X`,

    sum over p of (b_n(X; F_p) - b_n(X; Q)) log p   <=   log H(d_n) + log H(d_(n+1)),

where `b_n` are the `L^2`-Betti numbers in that characteristic and `d_n` are the boundary matrices. Avramidi and Lück
(arXiv:2602.04655, Theorem 4.26) proved that `b_n(X; F_p) = b_n(X; Q)` for all primes outside some finite set. Here
the set is bounded explicitly. The bound is attained: for `G` trivial and `A = (p)` one has `H(A) = p`.

**Theorem 2b (virtually torsion-free amenable groups).** Let `G` have a subgroup `E` of finite index `M` that is
torsion-free elementary amenable, for example `G` virtually polycyclic. Let `rk_p` be the rank along Følner sets. Then again
`product over p of p^(rk(A) - rk_p(A)) <= H(A)`, the ranks lie in `(1/M) Z`, and so **every prime with
`rk_p(A) != rk(A)` is at most `H(A)^M`**.

**Theorem 3 (with unbounded torsion every prime can be bad).** Let `G = Z/2 wr Z`, with lamp generator `a` and shift
`t`, and let

    A = 6 + t (1 + a) + (1 + a) t^(-1)   in Z[G].

`A` is invertible in `l^1(G)`, since `6 > 4`. So it has rank 1 over `Q`. But **for every prime `p` the element `A` is a
zero divisor in `F_p[G]`**, so `rk_p(A) < 1` for every `p`.

`G` is amenable and residually finite. So for such groups "equal ranks for all but finitely many primes" is false, even
for an element that is invertible in `l^1(G)`. The lamplighter group has no torsion-free subgroup of finite index. Theorem 1 is what remains true: the losses are positive at every prime, but
`sum_p (1 - rk_p(A)) log p <= log H(A) = log sqrt(40)`.

**Why.** Theorem 1: on a finite approximation the product of the invariant factors is the greatest common divisor of the
largest nonzero minors. That is at most the product of the nonzero singular values, and at most the product of the norms
of the rows. Theorem 3: inside `F_p[G]`
there are idempotents that cut out a segment of length `n` of the lamps. On that segment `A` is a tridiagonal matrix
with determinant `2^n F_(2n+2)`, a Fibonacci number. Every prime divides some Fibonacci number.

**What this says about the product formula.** The formula with equality, `sum_(p,k) d_(p,k) log p = log Delta(A)`, is
false: for `A = t - 2` over `Z` every `d_(p,k)` is 0, but `Delta = 2`. On the quotient `Z/n` the cokernel is
`Z/(2^n - 1)`: the torsion is there, at ever larger primes. So two things separate the two sides. In the limit, torsion
can escape to large `p^k`, because the limit of a sum is not the sum of the limits. And already on one finite model
there are heights: `log det'(A_i) = sum_(p,k) (number of invariant factors divisible by p^k) log p + h(row space of
A_i) + h(column space of A_i)`, where `h(W)` is the log covolume of the lattice `W cap Z^n`. This identity is
classical.

**What was known.** For amenable `G`, and for sofic approximations, the determinant bounds the growth of torsion
(Lück, and Elek-Szabo). For one space and one prime it is standard that `log |torsion| / log p` bounds the difference
between mod `p` and rational Betti numbers (see Avramidi-Okun-Schreve, arXiv:2003.01020, and the survey of Lück,
arXiv:1709.00769). So the finite step of Theorem 1 is folklore. We did not find the sum over all primes stated for
sofic groups, the explicit bound `p > H(A)` of Theorem 2, or the example of Theorem 3. The lamplighter computation by
segments is the method of Grigorchuk, Linnell, Schick and Zuk, and of Dicks and Schick, for `L^2`-Betti numbers over
`C`. Literature checked 2027-01-01 by three web searches and one read of arXiv:2602.04655.

**Status.** Written proofs by one AI agent. No person has checked them. Not in Lean. Theorem 2 uses results of
Avramidi-Lück and of Linnell-Lück-Sauer.

**Open.** Is `rk_p` independent of the sofic approximation? For square matrices with `rk = n`, does
`sum_(p,k) #{invariant factors of A_i divisible by p^k} log p / |V_i|`, with the sum taken before the limit, tend to
`log Delta(A)` (Lück's approximation problem for the determinant and torsion)? Do torsion-free groups satisfy
`rk_p = rk` for `p > H(A)` in general?
