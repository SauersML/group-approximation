---
rg: 2
id: sheets-needed-to-see-a-twist-or-torus-knot-proof
kind: route
title: One room change on the projective line over F_p, and the prime number theorem
target: sheets-needed-to-see-a-twist-or-torus-knot
requires: []
artifacts:
  - research/artifacts/op-knots/twist_sheets.py
  - research/artifacts/op-knots/twist_sheets.log
---

Permutations act on the left, so `(fg)(x) = f(g(x))`.

**Step 0: coverings and permutations.** A connected `n`-sheeted covering is a transitive action of the group `G` on
`n` points. A transitive abelian group acts regularly, and an abelian quotient of `G` is cyclic. So the covering is
cyclic exactly if the image of `G` in `S_n` is abelian. If some homomorphism to `S_n` has non-abelian image, then
its image on one of the orbits is non-abelian, and this orbit has at most `n` points. So the two definitions of
`σ` agree.

**Step 1: torus knots.** The group is `<x, y | x^p = y^q>`. Let `p'` and `q'` be the least prime factors. They are
different; let `p' < q'`, the other case is the same.
- *`σ <= q'`.* In `S_q'` let `y` be a `q'`-cycle and `x` a `p'`-cycle. Then `x^p = 1 = y^q`. The centralizer of `y` is
  `<y>`, of order `q'`, so `x` and `y` do not commute.
- *`σ >= q'`.* Let `n < q'` and let `x, y` in `S_n` satisfy `x^p = y^q`. All prime factors of `q` are larger than `n`, so
  `q` is prime to the order of `y`. So `y` is a power of `y^q = x^p`, and commutes with `x`.

**Step 2: the group of a twist knot.** By (4) and (5) in Section 2.3 of arXiv:0902.2195v1 (from Hoste and
Shanahan), the group of `J(2, 2n)` is `<a, b | a v^n = v^n b>` with `v = a b^-1 a^-1 b`. Replace `a, b` by `a^-1, b^-1`.
Then `v` becomes `w^-1` with `w = b a^-1 b^-1 a`, and the relation becomes `a^-1 w^-n = w^-n b^-1`. Taking
inverses gives `w^n a = b w^n`, that is `a w^-n = w^-n b`. With `m = -n`, the group of `K_m = J(2, -2m)` is

`G_m = <a, b | a w^m = w^m b>`, `w = b a^-1 b^-1 a`.

If a homomorphism from `G_m` has non-abelian image, then the image of `w` is not `1`, and conversely: `w` is a
commutator, and if it is `1`, then the relation gives `a = b`.

**Step 3: hiding.** Let `e(A_n)` divide `m`, and take a homomorphism `G_m -> S_n`. The image of the commutator `w` lies
in `A_n`, so `w^m` maps to `1`, and `a, b` have the same image. The image is cyclic. So `σ(K_m) > n`.

The number `e(A_n)` is the least common multiple of `1, ..., n` or half of it, for `n >= 2`. For an odd prime power
`p^k <= n` a cycle of length `p^k` lies in `A_n`. An element of order `2^k > 1` in `A_n` needs a cycle of length `2^k` and
a second cycle of even length, so it exists exactly if `2^k + 2 <= n`. If `2^k` is the largest power of 2 up to `n`,
then this holds for `2^k` or at least for `2^(k-1)`, or `k = 1` and the power of 2 in `e(A_n)` is `1`.

**Step 4: a hotel with `p + 1` rooms.** Let `p` be an odd prime that does not divide `m(2m+1)`. On the projective line
over `F_p` put `C = m(2m+1)/4`, which is not zero, and

`a(x) = 1/2 + C/x`, `h(x) = x + m`, `b = h^-1 a h`, so `b(x) = 1/2 - m + C/(x+m)`.

We show that `w = b a^-1 b^-1 a` is `x -> x + 1`. Then `w^m = h`, and `a w^m = w^m b` holds by the definition of `b`.
As `w != 1`, the image is non-abelian, and `σ(K_m) <= p + 1`.

The statement is `b(a^-1(y)) = a^-1(b(y)) + 1` for all `y`. Put `c = C/m = (2m+1)/4`. From `a^-1(y) = C/(y - 1/2)`,

- `b(a^-1(y)) = 1/2 - m + c (y - 1/2)/(y - 1/2 + c) = 1/2 - m + c - c^2/(y - 1/2 + c)`,
- `a^-1(b(y)) = c (y+m)/(c - y - m) = -c - c^2/(y + m - c)`.

Both fractions are the same, because `-1/2 + c = m/2 - 1/4 = m - c`. The difference of the two lines is
`1/2 - m + 2c = 1`. (The same formulas hold over the rational numbers for every `m != 0`.)

**Step 5: the primes that divide `2m+1`.** Let `p` be an odd prime that divides `2m+1`. On `Z/p` let `w(x) = x + 1` and
`h = w^m`, so `h^2(x) = x + 2m = x - 1`, that is `h^-2 = w`. If `p = 3 (mod 4)`, add two more points, which `w` and
`h` fix.

Let `r` be `x -> -x` on `Z/p`, and let it exchange the two extra points if there are any. Then `r` consists of
`(p-1)/2` transpositions, and one more if `p = 3 (mod 4)`. This number is even. Two disjoint transpositions are
the square of a 4-cycle, so `r = g^2` for a permutation `g`. We have `g^2 h g^-2 = h^-1`, hence also
`g^-2 h g^2 = h^-1`. Put `a = h^-1 g` and `b = h^-1 a h = h^-2 g h`. Then

`b a^-1 b^-1 a = h^-2 g h · g^-1 h · h^-1 g^-1 h^2 · h^-1 g = h^-2 g · h g^-2 h g^2 · g^-1 = h^-2 = w`.

So `w^m = h` and `a w^m = w^m b`, and `w != 1`. Hence `σ(K_m) <= p` if `p = 1 (mod 4)` and `σ(K_m) <= p + 2` otherwise.
Steps 4 and 5 for `p = π` prove the three upper bounds of item 2. In all cases `σ(K_m) <= π + 2`. So if `σ(K_m) > n`,
then `π > n - 2`, and every odd prime up to `n - 2` divides `m`.

**Step 6: the law.** The crossing number of `K_m` is `2|m| + 1` for `m < 0` and `2|m| + 2` for `m > 0`: the usual diagrams
with so many crossings are reduced and alternating, and such diagrams have the least number of crossings
(Kauffman, Murasugi, Thistlethwaite, 1987). If `K_m` hides from `n` sheets, then `P(n-2)` divides `m` by Step 5, so there
are at least `2 P(n-2) + 1` crossings. The knot with `m = -e(A_n)` hides from `n` sheets by Step 3 and has
`2 e(A_n) + 1` crossings. These are the two bounds of item 3.

Let `ψ(n)` be the logarithm of the least common multiple of `1, ..., n`, and `θ(n)` the sum of `log p` over the primes
`p <= n`. The prime number theorem says that both are `(1 + o(1)) n` (for example T. M. Apostol, *Introduction to
Analytic Number Theory*, Theorem 4.4). As `log P(n-2) = θ(n-2) - log 2` for `n >= 4`, and `log e(A_n)` is `ψ(n)` or
`ψ(n) - log 2`, both bounds are `e^((1+o(1)) n)`.

For the last sentence of item 3 it is enough to show that the maximum of `σ(K_m)` over `0 < |m| <= M` is
`(1 + o(1)) log M`.
- *From below.* Take the largest `n` with `ψ(n) <= log M`, and let `m` be the least common multiple of `1, ..., n`. Then
  `σ(K_m) > n` and `n = (1 + o(1)) log M`.
- *From above.* All odd primes below `π` divide `m`. So `θ(π - 1) - log 2 <= log |m| <= log M`, and
  `σ(K_m) <= π + 2 <= (1 + o(1)) log M`.

**Step 7: sums.** The group of `K # K'` is the amalgam of the two knot groups over the subgroup generated by a
common meridian `μ`. It maps onto both groups, so `σ(K # K')` is at most the minimum. If a homomorphism is abelian on
both groups, its image on each of them is generated by the image of `μ`. Then the whole image is cyclic. This
gives the other inequality.

**Step 8: quandles.** Let a diagram of `K` have a colouring by a quandle `Q` with `k` elements. The knot group acts on
`Q`: the meridian of an arc of colour `q` acts by `x -> x * q`. Suppose the image is abelian. All meridians are
conjugate, so they act by the same permutation `s`. As `q * q = q`, `s` fixes every colour `q` that is used. So at
each crossing the two lower arcs have the same colour, and the colouring is trivial. Hence a nontrivial
colouring gives `σ(K) <= k`. QED

**Evidence only.** `twist_sheets.py` checks the permutations of Steps 4 and 5 for all odd primes below 40 and
`|m| <= 60`, and finds the least `n <= 6` by trying all pairs of conjugate elements in `S_n`, up to simultaneous
conjugation, for the same `m` (`a` and `b` are conjugate by the relation). Among these 120 knots `σ` is `3`, `4`, `5`
for `40`, `40`, `36` of them, and larger than `6` exactly for `m = ±30, ±60`. The referee's own program gave the same
numbers.

**Changes after the review.** The review is about the first version of this page. Added since then, without a second
reading: the description of `e(A_n)` in Step 3, the last two sentences of Step 5, the first two paragraphs of Step 6 (exact
bounds for the crossings, and sources), and the wording of this last part. The claim page was repaired as the
review asks, and item 3 there now also states the exact bounds.
