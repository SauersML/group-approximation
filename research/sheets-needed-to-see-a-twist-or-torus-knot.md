---
rg: 2
id: sheets-needed-to-see-a-twist-or-torus-knot
kind: claim
title: A twist knot can be without non-cyclic coverings of at most n sheets, but only with e^((1+o(1))n) crossings; for a torus knot the least number of sheets is a prime
artifacts:
  - research/artifacts/op-knots/twist_sheets.py
---

**Definition.** For a nontrivial knot `K` let `σ(K)` be the least `n` such that the complement of `K` has a
connected `n`-sheeted covering that is not cyclic. Equivalently, `n` is least such that the knot group has a
homomorphism to `S_n` with non-abelian image. Every knot, also the unknot, has one connected cyclic covering for
each number of sheets, so these say nothing. The unknot has no others, so `σ(K)` is the size of the smallest
witness of this kind that `K` is knotted. It is finite because knot groups are residually finite.

We say that `K` *hides from `n` sheets* if `σ(K) > n`: no covering with at most `n` sheets, connected or not, has a
component that is not cyclic.

**Twist knots.** `K_m`, for an integer `m != 0`, is the twist knot with `m` full twists, `J(2, -2m)` in the notation
of arXiv:0902.2195. So `K_1` is the figure-eight knot and `K_-1` the trefoil. Its crossing number is `2m+2` for
`m > 0` and `2|m|+1` for `m < 0`. Every nontrivial twist knot is some `K_m` or its mirror image.

**Claim.**
1. **Torus knots.** For coprime `p, q >= 2`, `σ(T(p,q))` is the larger one of the least prime factor of `p` and the
   least prime factor of `q`.
2. **Twist knots.** Let `e(A_n)` be the exponent of the alternating group `A_n`, and let `π` be the least odd prime
   that does not divide `m`. Then `σ(K_m) > n` whenever `e(A_n)` divides `m`, for example when `1, 2, ..., n` all
   divide `m`. On the other side
   - `σ(K_m) <= π + 1` if `π` does not divide `2m+1`,
   - `σ(K_m) <= π` if `π` divides `2m+1` and `π = 1 (mod 4)`,
   - `σ(K_m) <= π + 2` if `π` divides `2m+1` and `π = 3 (mod 4)`.

   So `K_m` hides from `n` sheets if `e(A_n)` divides `m`, and only if every odd prime up to `n - 2` divides `m`.
3. **The law for twist knots.** Let `P(n)` be the product of the odd primes up to `n`. The least number of crossings of
   a twist knot that hides from `n >= 2` sheets lies between `2 P(n-2) + 1` and `2 e(A_n) + 1`. Here `e(A_n)` is the
   least common multiple of `1, ..., n` or half of it. By the prime number theorem both bounds are `e^((1+o(1)) n)`.
   In other words, the largest value of `σ` among the twist knots with at most `c` crossings is `(1 + o(1)) log c`.
4. **Sums.** `σ(K # K') = min(σ(K), σ(K'))`.

**Picture.** Let `π` be as in item 2, and suppose that it does not divide `2m+1`. A hotel has `π + 1` rooms, numbered
`0, ..., π-1` and `∞`. A certain element `w` of the group of `K_m`, the one that the twists repeat `m` times, tells
everybody in a numbered room to move on by one. The meridian acts by `x -> 1/2 + m(2m+1)/(4x)`. If `m` is divisible
by `1, ..., n`, then in every hotel with `n` rooms the `m` repetitions bring everybody back, and the knot looks like
the unknot. The hotels with `p + 1` rooms, for the odd primes `p` that do not divide `m(2m+1)`, are shadows of one
infinite hotel: over the rational numbers the same two formulas give an action of the group of `K_m` on the
projective line.

**Consequences.**
- If `q` is an odd prime, `T(2, q)` has `σ = q` by item 1, and crossing number `q`: its usual diagram is reduced and
  alternating, and such a diagram has the least number of crossings (Kauffman, Murasugi, Thistlethwaite, 1987). So
  twist knots with many crossings hide much worse than these torus knots. No upper bound for `σ` below the crossing number can hold for
  all knots.
- If a knot has a nontrivial colouring by a quandle with `k` elements, then `σ(K) <= k` (see the proof). So for every
  `k` there are infinitely many twist knots without a nontrivial colouring by any quandle with at most `k` elements.

**Who can use it.** Programs that show knottedness by listing coverings or colourings up to a fixed size: this
says which simple-looking knots they must miss. For torus knots it says exactly how many sheets a search needs, for
twist knots up to the gap in item 2. For colourings `σ` is only a lower bound.

**What was known.** T. M. Morris, arXiv:1902.06616v1, asks, with `M_K` for the complement of `K`: "Question 1. What is
the minimal degree non-cyclic cover of `M_K`?" The claim answers this exactly for torus knots, and for twist knots up
to the gap in item 2. For other knots it says nothing, except for sums.
- *Twist knots.* Theorem 1.0.1 of the same paper gives the upper bound `16 n^2` for twist knots with `2n` half twists
  and nontrivial Alexander polynomial. C. Hayashi, M. Hayashi and K. Oshiro, arXiv:1110.3952v2, Theorem 1.4,
  determine which twist knots have minimal quandle order at most 7.
- *Upper bounds for many knots.* N. Broaddus, arXiv:math/0401120v4, Theorem 1, gives an explicit, very large bound in
  the crossing number for "decompositionally linear" knots. G. Kuperberg has a bound for all knots that assumes
  the generalized Riemann hypothesis (as cited by Morris).
- *Knots that hide.* K. Ishikawa, T. Morifuji and M. Suzuki, arXiv:2310.10936v2, Proposition 2.11: if the order of `G`
  divides `p`, every homomorphism from the group of a `(p,q)`-cable to `G` has cyclic image. With `G = S_n` and
  `p = n!` this gives knots with `σ > n`. So it was known that `σ` is unbounded.
- *Small knots.* Morris's thesis (Temple University) has a table of `σ` for most knots with up to 7 crossings. It
  agrees with the claim where the referee compared them.

We found no earlier growth law for twist knots and no earlier formula for torus knots. Searched on 2026-12-16: the web
and arXiv, three queries, and about nine more by the referee. That is not a full literature search.

## Open

- **Which knots hide best?** Let `C(n)` be the least number of crossings of a nontrivial knot that hides from `n` sheets.
  The torus knots give `C(n) <= q` for the least prime `q > n`, when `n >= 2`. For `n = 3` the figure-eight knot is better:
  it has 4 crossings and `σ = 4`. We do not know whether other knots are better for large `n`, perhaps by much, nor
  whether `σ` can be larger than the crossing number.
- **Is `σ` bounded by a polynomial in the crossing number?** J. Hass, J. C. Lagarias and N. Pippenger,
  arXiv:math/9807016, Section 11, point out that then a list of permutations would be a short proof of knottedness.
  Short proofs of another kind exist: M. Lackenby, arXiv:1604.00290v3.
- **What is `σ(K_m)` exactly?** Item 2 leaves a gap. For `m = 60` it gives only `7 <= σ <= 8`; the answer is 8, by the
  referee's computation.
