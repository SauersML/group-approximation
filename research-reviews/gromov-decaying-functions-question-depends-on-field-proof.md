VERDICT: correct
REVIEWER: fresh-reader-gromov
PROVER: found-invariant

This review is about `gromov-decaying-functions-question-depends-on-field.md` (sha256 `e4398a441054`) and `gromov-decaying-functions-question-depends-on-field-proof.md` (sha256 `c1d2dfce8bba`): I read the first version (`d66fd55e5414` and `1776ab4f6dcc`) completely, line by line, redoing every step by hand, then every passage that was changed for the second version (`bfccfcf9e84e` and `a5effb8ee61a`), and then, with a line-by-line comparison of the files, everything that is new in the present one; nothing was computed by machine and no literature was looked up.

## In short

Theorem A, Theorem B with its three bullets, the Corollary, the Remark on fast decay and the closure properties in Question 1 are proved. I found no wrong step in any of the three versions. The six things I had asked for in the first version are repaired, and nothing is open. I judged the mathematics only, not the status line, the search note or the items under "What was known".

Three theorems are used as cited and were not checked against their sources: linear isoperimetry in `k[Γ]` for non-amenable `Γ` (first bullet of Theorem B), the `l^p` theorem (first half of the Corollary, and through it the part of the Remark about a fixed `q < 1`), and the equality of the profiles of `k[Γ]` and of finite subsets for left-orderable groups (third bullet). The last one I could also confirm directly: the smallest elements of the supports of the functions in `D` form a set `A` with `|A| = dim D`, and `SA` lies in the corresponding set of `SD`. Theorem A uses no cited theorem.

## Where I pressed

**Theorem A, Step 1, the reduction to a dimension count.** In finite dimension `‖T_w‖ = 1` is attained by a unit vector, and each factor has norm at most 1, so no step shortens it. For a letter `a` or `b` this says `x_(i-1)` is in `W`; for an inverse letter it says `x_i` is in `W`. This agrees with the "source" in the text. The set `Z` is given by polynomial equations, so its projection is semialgebraic of no larger dimension, and lower dimension gives measure 0.

**The known part `K`.** `X_(s_i)` is known on `x_(j-1)` if `s_j = s_i`, and on `x_j` if `s_j = s_i^-1`, for `j <= i-1`. The second case with `j = i-1` is excluded because `w` is reduced. So only indices up to `i-2` occur, `q <= i-1`, and `x_(i-1)` is outside `K` by independence. Hence `r > 0`, and the orbit map from a copy of `O(k-q)` to the sphere `Q` of dimension `k-q-1` has fibres of constant dimension.

**Do the codimensions add?** Yes. Up to and including the first coincidence, each step enlarges the known domain of one matrix by exactly one dimension, also the step with the coincidence, because `x_(i-1)` is not in `K`. So over a given path the remaining freedom is a copy of `O(k-q_a) x O(k-q_b)` with `q_a, q_b` depending only on `w` and `i`. With `dim O(n) = dim O(n-1) + n - 1` the sum comes out as claimed. Conditions after the first coincidence are dropped, which only enlarges the set.

**Affine sections of the sphere.** The `u` in `U` with `c + ru` in `W` form an empty set or an affine space with direction `U ∩ W`, of dimension at most `k-d`. Its section with `Q` is empty, a point, or a sphere of dimension at most `k-d-1`. The case of a point does no harm because `k-d-1 >= 0`. So the codimension is at least `(k-q-1) - (k-d-1) = d-q`, as stated.

**Coincidence.** All `x_i` are unit vectors, so the bound is `(k-q-1) - (i-1) >= k-2i+1 >= k-2m`.

**Are all cases covered?** The cases are "no coincidence", "first one at step 1" and "first one at a step `i >= 2`".

- None: `x_j` can be the source only of steps `j` and `j+1`, so at least `m/2` different vectors are sources, at least `m/2 - 1` without `x_0`. With `m/2 - 1 = 3N/2` and `d - m = 2m = 2d/3` the product is exactly `Nd = k`, against `k-1` for `x_0`. Odd `m` is no problem.
- `i = 1`: here `x_1 = ±x_0`, so `x_0` is in `W` whichever vector is the source; `k-d-1 < k-1`.
- `i >= 2`, source `x_0`: `k-2m > k-d-1` because `d = 3m`. Source `x_1`: `d + k - 2m = k + m > k-1`; the two conditions belong to different steps, because `i >= 2`.

**`N = 2`.** Then `m = 8`, `d = 24`, `k = 48`. The counts are `3 · 16 = 48 > 47`; `23 < 47`; `32 > 23`; `24 + 32 = 56 > 47`. It works.

**Step 2.** There are finitely many reduced words of length `m`, so `κ < 1`; subwords of a reduced word are reduced, and all factors have norm at most 1.

**Step 3.** `A_s` maps `D_s` isometrically onto `D_(s^-1)`. The letter `s` permutes the orthogonal summands as follows: `D_s` to `D_(s^-1)`; `N_s` to the copy `s`; the copy `s^-1` to `N_(s^-1)`; a copy `w` with `sw` reduced to the copy `sw`; a copy `s^-1 w'` with `w' ≠ 1` to the copy `w'`. The targets are all summands, each once. The space `N` attached to a word depends only on its right-most letter, which does not change. Applying the same rules to `s^-1` gives the inverse in each of the five cases. So this is an orthogonal representation of the free group.

**Formula (2).** The part of a vector that leaves `D` at step `j` lies in the copy `s_j`; the later letters only make the word longer, since `w` is reduced. The part in `D` after all steps is `T_w x`.

**Step 4.** The vectors that stay in `D` along `g` form a subspace `V` of codimension at most `|g| d`, and `gV` lies in `D`. So each `g` adds at most `|g| d`, and `Cd/k = C/N`.

**Step 5.** The equivariance has the right side for left translation; the value at `g = 1` gives injectivity on `D`; `J_i(x)(g) = <T_(g^-1) x, y_i>` decays exponentially; `S J(D) = J(SD)`.

**Step 6.** `E_1` is the kernel of the projection of `E` to `L_2`; `SE ∩ L_1` contains `SE_1` because `L_1` is invariant; `SE` maps onto `SE_2`. If both quotients were larger than `dim SE / dim E`, adding would give a contradiction; a zero summand contributes nothing. Splitting off one copy of `L` at a time, `k-1` times, is fine, and the bound does not get worse.

**Theorem B, the good basis.** The scaling is by the inverse of a value of the function itself, so it works for dense value groups too; neither discreteness nor completeness is used. The equality `|x f_1 + h| = max(|x|, |h|)` holds in both directions, and induction gives (1).

**Theorem B, the reduction.** A value has non-zero reduction only if its absolute value is 1, which happens finitely often. Spanning and independence follow from (1). `D'` does not depend on `S`. `gD' = (gD)'` lies in `(SD)'`, and `dim (SD)' = dim SD` because `SD` is again a finite-dimensional space of decaying functions.

**Direction of the profile inequalities.** Write `I[V]` for the profile of `V`. Extension of scalars gives `I[k[Γ]] >= I[F[Γ]]`; the larger space gives `I[F[Γ]] >= I[c_0]`; the theorem gives `I[c_0] >= I[k[Γ]]`. All three are right, and they close the circle. In the third bullet only the last two are needed, together with the cited equality at both ends.

**Definitions.** "I_∗-linear" is `I_∗(n) >= cn` for some `S`. Its negation is "for every `S` and every `c > 0` there is a `D` with `dim SD < (1+c) dim D`", which is Theorem A with `ε < c`. Allowing elements of the group algebra changes nothing in either direction: they map `D` into `S'D`, and group elements are a special case.

**The Remark on fast decay (new in the present version).**

- *Convergence.* The bound for the coefficients counts the ways to cut a monomial of degree `n` into `L` consecutive pieces, some of them empty; each way contributes 0, 1 or -1. For fixed `n` it is a polynomial in `L`, so `3q < 1` is enough. `J(af) = (1 + x) J(f)` has the right side for left translation.
- *`J(f) = 0` implies `f = 0`.* The series for `f(A, B)` converges uniformly on an open set of pairs of complex matrices around `U(N)^2`, because `3q(1 + δ) < 1`. So it may be expanded term by term at `(1, 1)`, and its part of degree `n` is that of `J(f)`. If `J(f) = 0`, the function vanishes near `(1, 1)`, and then on the connected real-analytic manifold `U(N)^2`. Free groups are residually finite, so the finite quotient exists; its regular representation is unitary, and the matrix coefficient is `f(g_0)` plus values of `f` outside the ball, so it is not 0.
- *The inequality.* `(a-1)f = af - f` is in `SD`, and `J` sends it to `x J(f)`. Since `J` and multiplication by `x` are injective, `x J(D)` has dimension `dim D`; the same holds for `y`. The two spaces meet only in 0, so `J(SD)` has dimension at least `2 dim D`.
- *Fixed `q < 1`.* The exponent `p` depends only on `q`. `dim (D + a^-1 D) = dim (aD + D) <= dim SD`, so `a^-1` and `b^-1` add at most `ε dim D` each, and `dim S_1 D <= (1 + 3ε) dim D`. For `q -> 1`: a space `E` from Theorem A for `S = {1, a, b}` and `ε` has some rate `q_0 < 1`, so every constant that is valid for a `q >= q_0` is at most `1 + ε`.

**Corollary, first half (second version).** `S` contains 1 and the inverses of its elements and generates `F_2`, so its powers increase and exhaust the group, and `S'` lies in some `S^j`. With `SD = D + V` and `dim V = ε dim D` one gets `S^(i+1) D = S^i (SD) = S^i D + S^i V`, and `dim S^i V <= |S^i| dim V`. The sum over `i = 0, ..., j-1` starts with `S^0 = {1}` and gives the stated bound. The lower bound for `ε` depends on `S'`, `c` and `j`, so possibly on `p`, but not on `D`; this is what `c_p > 1` needs.

**Corollary, second half (second version).** Finitely many functions with exponential decay have a common bound `C q^|g|` for their absolute values, with one `q < 1`. The sum of the `p`-th powers is at most a constant times the sum of `(3 q^p)^n`, which is finite for `3 q^p < 1`, so for all large `p`. The count `4 · 3^(n-1)` is exact for `n >= 1` and an upper bound for `n = 0`. Hence `c_p <= 1 + ε` for these `p`, and `c_p >= 1` because `S` contains 1.

**The class in Question 1.** The question and the proof now both speak of `c_0(Γ, R)`. *Amenable groups (second version):* the functions that vanish outside `A` form a space `E` of dimension `|A|`, and `SE` is the space of the functions that vanish outside `SA`; the side is right for left translation. *Subgroups:* restriction to finitely many cosets `Λt` keeps `dim E`, does not increase `dim SE`, and keeps decay; then Step 6 applies, and each `Λt` is isomorphic to `Λ` for left translation. *Products:* `(S x S')(E ⊗ E') = SE ⊗ S'E'`, products of decaying functions decay, and every finite subset of the product lies in some `S x S'`. *Unions:* correct as written.

## What was repaired after the first version

1. Question 1 asked about the conclusion of Theorem A, which contains exponential decay, while the closure properties are proved for functions that tend to 0. The question now says `c_0(Γ, R)`, without a rate of decay.
2. The Corollary fixes `S`, while the cited `l^p` theorem gives some finite set. The passage between them, and the second half, are now written out on the proof page.
3. That amenable groups belong to the class now has its line of proof.
4. In Step 1 the section of the sphere may be a single point; this is now said, with the reason why it does no harm.
5. In Step 1 the reason why the codimensions add up is now given.
6. In Step 2 the integer part is now named.
