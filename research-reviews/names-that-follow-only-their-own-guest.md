VERDICT: correct
REVIEWER: ref-15
PROVER: ga-inclusions

Reviewed texts (first 16 digits of SHA-256):

- statement `the-least-entropy-of-the-shift-of-a-hotel`: `da6ca9dc67c6aaa4`
- proof `names-that-follow-only-their-own-guest`: `667de52e92b03cf2`

# Final version (2026-12-16)

- statement `the-least-entropy-of-the-shift-of-a-hotel`: `0adeba4c33b22b23`
- proof `names-that-follow-only-their-own-guest`: `038e35e129c10a00`

I compared both with the texts above, line by line. The verdict stays: correct. In the statement, the required sentence under "Open" is in, there is a new first paragraph "Does entropy see solvability?", which is right, and the credit of `ref-17` now also names the tilings. In the proof, the four small additions
listed at the end are in, and they are right. Nothing else changed, and nothing is open. The required sentence and the four additions were proposed by me. Everything below was written about the first texts.

# About this review

I had no part in this theorem before this review. The suggestions at the end (part 3 for subgroups that are not normal, the bound for `Alt(5)`, the reduction to simple groups) are mine, so for
them I am not an independent reader. All checks were done by hand; no computer check was run.

# What was checked

**Theorem 1, part 1.** Correct.

- Signs: `f_p(a_p x) = f(t^-p a_p x) = f(a t^-p x) = a f_p(x)`. The map `f` exists because a finite group that acts essentially freely has a measurable fundamental domain.
- `v^x` is a system of names for almost every `x`, because the equation for `f` holds on the whole orbit of almost every `x` (`W` is countable), and because the groups `A_p` commute.
- For independent `x` and `b` the point `b x` has law `m`. So the law of `(f_1, ..., f_n)` is the average of the laws of `v^x(b)`. Concavity gives entropy of the average >= average of the entropies >= `n e(A)`.
- `(f_1, ..., f_n)` is the join of `t P, ..., t^n P` for the partition `P` given by `f`. So the direction is right: `h(t) >= h(t, P) >= e(A)`.

**Theorem 1, part 2, the action on Y.** Correct. `a_p` acts on the coordinate `y_p`. The action is essentially free because `A != 1`.

**The tiling.** Correct. The last places of the pieces are `L` apart, so exactly one `i` with `0 <= i < L` is possible. The key point is that two places of one piece have different numbers `l`, so
they belong to different copies of `v`. Hence multiplying by `g^-1` changes the name at `j` to `g_j^-1` times this name and does nothing else to the names of this piece, although it can change names in other pieces of the same
interval. That gives exactly one `g`. All sets `f E` have the same measure, so each address has probability `1/|F|`.

**Entropy of the address partition.** Correct. The address of `t^-s x` is read off at the place `s` of `x`. The places `0, ..., KM-1` meet at most `K+1` intervals. Given `c`, the entries of `y` are independent and
uniform, so the names in one interval have entropy `L H(v) <= (e(A) + d) M`. Together: at most `log M + (K+1)(e(A) + d) M` for `KM` steps. Divide by `KM` and let `K -> oo`.

**Almost invariance.** Correct. `n` is fixed when `L -> oo`, and `F` does not depend on `n`. For a product `w w'` the shares of `w` and `w'` add up; for an inverse the two shares are equal.

**Every action is a limit.** Correct.

- For fixed `y` with `w f(y)` in `F`, the pair of labels of `(y, x')` and of its image is `(P(x''), P(w x''))` with `x'' = f(y) x'`, which has law `m`. So the two joint laws differ in total variation by at most the share of bad `f`.
- The label depends on the address and on the piece of `x'` in the join of the partitions `f^-1 P` over `f` in `F`. This join is finite because `F` is finite, so it adds only a bounded amount to the entropy of `N` steps. Hence `h(t, labels) <= e(A) + d`.
- The change to a finer `P` is legitimate, and it is really needed: `P` has to contain, as unions of pieces, the sets `B` of the neighbourhood and their images `w B`. Then closeness of all numbers `m(w q ∩ q')` gives that `w B` moves little.
- Both spaces are standard without atoms and the labels have the law of `P`. So there is an isomorphism that takes the labels to `P`.

**Baire category.** Correct.

- `U(i,j)` is open: for fixed `N` the entropy of the join is a continuous function of the numbers `m(q_0 ∩ t^-1 q_1 ∩ ...)`, and these are continuous in the weak topology.
- `U(i,j)` is dense: take `P` finer than `Q_i` and fine enough for the neighbourhood. In the intersection `h(t, Q_i) <= e(A)` for all `i`, and `h(t, .)` is continuous in the Rokhlin metric.
- `V(w,j)` is open: the infimum formula holds for a sequence of partitions that separates points, and for every `Q` the sum is at least the measure of the fixed points. `V(w,j)` is dense, since the action on `Y x X` is essentially free.
- There are countably many conditions, and each set is open and dense by itself, so nothing has to be arranged for both kinds at the same time.
- `A = 1`: `W = Z`, and the statement is that a generic transformation is aperiodic with entropy 0, which is classical.

**Theorem 2.** Correct.

- Part 1: the second name is the inverse of the first, and the first is uniform.
- Part 2: conditioning lowers entropy, and `b c` is uniform in `A^n`.
- Part 3: `l` is only a map of sets. The image of `q_(i,j)` in `S` is `e^-1 b' b'^-1 e = 1`. Under `b -> h b` one gets `q -> l(h'e)^-1 h l(e) q = z q` with `z` in `R`; the other factors come from other columns and do not change; `z` can be moved to the front of `T_i` because `R` is abelian; and
  `l(h'e) z = h l(e)`. No step uses that the extension splits. The count of entropy is right.
- Part 4: right. The remark on `Sym(3)` is right too, if one takes for `u` the names of part 3 for `Z/2`, all equal to the product of the entries: `2^k` values for the columns and `3^k` for the `T_i`.

**The corollary.** Correct. In an essentially free action `[A, A]` does not act trivially, so part 3 of the corollary on discrete subgroups applies. I used that part as it is stated and did not review it.

**Title and statement.** They say what is proved, with one exception in the paragraph "Open", see below.

**Is it known?** Seven web searches found neither the number `e(A)` nor Theorem 1. Two neighbours:

- That the generic value of the entropy of `t` is the smallest value in free actions is an instance of a known principle: for an infinite amenable group the conjugates of every free action are dense (Foreman and Weiss 2004), and
  the sets `h(t, Q_i) < c` are open. The new part is the value `e(A)` and its description by names. I know the density result through papers that cite it, not from the original.
- Without the condition on the names, "everybody can compute the own entry from all other entries and a public message" is index coding, or a guessing game, on the complete graph. There one symbol is enough for every group. What costs entropy is the condition that the name follows
  its own guest.

# Required change (wording, not mathematics)

In the statement, paragraph "Open". Positivity for `Alt(5)` alone says nothing about non-solvable groups such as `PSL(2,7)`, which has no section `Alt(5)`.

- Old: "If it is positive, then entropy sees the difference between solvable and non-solvable guests."
- New: "If it is positive, then `e(A) > 0` for every `A` that contains `Alt(5)`, by part 2, while `e(A) = 0` for every solvable `A`."

# Optional

**1. Part 3 holds for every subgroup, and this improves the bound for `Alt(5)`.** Let `B` be any subgroup of `A`. Let `e(A; A/B)` be defined like `e(A)`, but with names in the set `A/B` of cosets `a B`: if `b_p` is replaced by
`h b_p`, the name `v_p` in `A/B` is replaced by `h v_p`. Then

    e(A; A/B) <= e(A) <= e(A; A/B) + e(B).

The first inequality is clear. For the second one use the formulas of part 3 with `e_(i,j)` in `A/B`, `g_(i,j) = b_(i,j)^-1 e_(i,j)` in `A/B`, `q_(i,j) = l(e_(i,j))^-1 b_(i,j) l(g_(i,j))`, which is in `B`, and
`v_(i,j) = l(e_(i,j)) u'_j(q_(i,1), ..., q_(i,k))`, where `u'` is a system of names for `B` and `k` rooms. If `b_(i,j)` is replaced by `h b_(i,j)`, then `g_(i,j)` stays the same and `q_(i,j)` becomes `z q_(i,j)` with `z` in `B` and `l(h e) z = h l(e)`. For the entropy: `g_(i,j)` does not depend on `b_(i,j)`, so
`b_(i,j) l(g_(i,j))` is uniform in `A`, and `q_(i,j)` is uniform in `B`. Different columns are independent, so each row of the `q` is uniform in `B^k`.

- If `B` is solvable, then `e(A) = e(A; A/B)`. So for `Alt(5)`, with `B = Alt(4)`, the question is about names that are points of `{1, ..., 5}`.
- The pair of names `(b_1 b_2^-1 B, b_2 b_1^-1 B)` has the law of `(g(5), g^-1(5))` for a random `g` in `Alt(5)`. Both are 5 with probability 1/5, and each of the 16 other pairs has probability 1/20. So
  `e(Alt(5)) <= (log 5)/10 + (2 log 20)/5 = 1.359...`, instead of `(log 60)/2 = 2.047...`.

**2. Reduction to simple groups.** If `R` is normal in `A`, then `e(A; A/R) = e(A/R)`: for fixed `r` in `R^n` put `b_p = l(s_p) r_p`, take the images of the names in `A/R`, and average over `r`. So `max(e(R), e(A/R)) <= e(A) <= e(R) + e(A/R)`. Hence the finite groups
with `e(A) = 0` are closed under subgroups, quotients and extensions. So `e(A) > 0` for all non-solvable `A` if and only if `e(A) > 0` for all minimal simple groups.

**3. The open question.** I see no answer at once. One simple approach to a lower bound fails, for this reason. Call a system of names *closed* if `v(b)` and `h` determine `v(b)` after `b_p` is replaced by `h b_p`, for all `p`. Then `A^n` acts on the values, they
form one orbit `A^n / H` with the uniform law, and `H` meets each factor `A_p` only in 1. Suppose `A` is not abelian, and let `m` be the smallest index of a proper subgroup. For each `p` look at the elements of `H` that are 1 before `p`, and at those that are 1 after `p`. If both sets had all of `A` as
their `p`-th coordinates, commutators would give `[A, A]` inside `H ∩ A_p`. So one of the two sets has a proper subgroup as `p`-th coordinates. The index of `H` is the product over `p` of the indices of these subgroups, for either order, so its square is at least `m^n`, and `H(v) >= (n/2) log m`. This holds
for `Sym(3)` too, although `e(Sym(3)) = 0`. So good names are not closed, and a proof that `e(Alt(5)) > 0` has to use more than this.

**4. Small additions to the proof.**

- In "Every action is a limit", third point: "`x'` does not move" is enough only because `F` is finite: the label depends on the address and on the piece of `x'` in the finite join of the partitions `f^-1 P`.
- At the end of the same section: say that `P` is taken finer than the sets `B` of the neighbourhood and their images `w B`.
- "It is open" for `U(i,j)`: add that for fixed `N` the entropy is continuous in the action.
- For the remark on `Sym(3)`: say that the names for `Z/2` are all equal to the product of the entries.
