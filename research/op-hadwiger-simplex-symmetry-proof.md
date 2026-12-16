---
rg: 2
id: op-hadwiger-simplex-symmetry-proof
kind: route
title: Directions positive on all even subsets up to a level k chosen from the body, with tiny coordinates absorbing the remaining subsets
target: op-hadwiger-simplex-symmetry
requires: []
---
Notation: `[N] = {1,...,N}`, `[d] = {1,...,N-1}`, `N >= 4`; complements are taken in `[N]`. `1` is the all-ones vector. The centroid of `K` is `0`, so `0 in int K`.

## 1. Serving

For `x in ∂K` let `N(x)` be the set of nonzero `n in V` with `n·z <= n·x` for all `z in K`.

**(1.1)** `u in V` illuminates `x` iff `u·n < 0` for all `n in N(x)`. *Proof.* If `x+tu in int K` then `n·(x+tu) < n·x`. If no `t > 0` has `x+tu in int K`, separate the open ray from `int K`: there is a nonzero `n in V` with `n·z <= n·(x+tu)` for all `z in int K`, hence for all `z in K = cl(int K)`, and all `t > 0`; `t -> 0` gives `n in N(x)`, and `z = x` gives `n·u >= 0`. ∎

Say that `y in V` **serves** `x` if `y·n > 0` for all `n in N(x)`; then `-y` illuminates `x`. We look for few vectors `y` that together serve all of `∂K`.

For `x in ∂K` (so `x != 0`) let `A` and `B` be the sets of indices where `x` is maximal and minimal, and `M` the rest. `A, B` are nonempty and disjoint. If `x_i > x_j`, comparing `x` with the point obtained by exchanging coordinates `i, j` gives `(x_i-x_j)(n_i-n_j) >= 0`, so

**(1.2)** `x_i > x_j` implies `n_i >= n_j` for all `n in N(x)`.

A vector `y in V` is *normalised* if its positive entries have sum 1; then its negative entries have sum `-1`. For normalised `y` and `S ⊆ [N]` put `|y|(S) = Σ_{i in S} |y_i|`.

**(1.3)** *Let `y` be normalised, `y > 0` on `A`, `y < 0` on `B`, and `|y|(A) + |y|(B) > 1`. Then `y` serves `x`.*
*Proof.* Let `n in N(x)`, `h = min_A n`, `l = max_B n`. By (1.2) `l <= n_i <= h` for `i in M`, and `l <= h`. So
`y·n >= |y|(A) h - |y|(B) l + (1-|y|(A)) l - (1-|y|(B)) h = (|y|(A)+|y|(B)-1)(h-l) >= 0`.
If `y·n = 0` then `h = l`, so `n = h` on `M`, and then also `n = h` on `A` and `B`; a constant vector in `V` is `0`, impossible. ∎

In particular a normalised `y` without zero entries serves `x` if its set of positive entries is exactly `A`, or its set of negative entries is exactly `B`.

## 2. Numbers attached to K

Let `α = max_K z_1 > 0`, `β = max_K(-z_1) > 0`, `R = max(α,β)`. Let `a` (resp. `b`) be the largest number of coordinates equal to `α` (resp. `-β`) in one point of `K`.

**(2.1)** *`a+b <= N`. If `a+b = N` then `K` is the convex hull of the orbit of the point with `a` coordinates `α` and `N-a` coordinates `-β`.*
*Proof.* A point with `a` coordinates `α` has all others `>= -β` and sum `0`; so `1 <= a <= N-1` and `aα <= (N-a)β`. Similarly `1 <= b <= N-1` and `bβ <= (N-b)α`. Multiplying, `ab <= (N-a)(N-b)`, i.e. `a+b <= N`. If `a+b = N` both are equalities, so `K` contains the orbit of `z* = (α^a,(-β)^{N-a})`, and `K ⊆ Π := {v in V : -β <= v_i <= α}`. A vertex of `Π` has at most one coordinate strictly between `-β` and `α`. If it has none and `r` coordinates are `α`, then `rα = (N-r)β`, which with `aα = (N-a)β` gives `r = a`. If it has one, equal to `v`, and `r` coordinates are `α`, then `v = -rα+(N-1-r)β`; inserting `β = aα/(N-a)` gives `v = α(N(a-r)-a)/(N-a)`. As `v > -β = -aα/(N-a)`, we get `a - r > 0`, so `a-r >= 1` and `v >= α`, a contradiction. So all vertices of `Π` lie in the orbit of `z*`, and `K = Π`. ∎

**(2.2) If `a+b = N`**, `K` is a polytope with `C(N,a)` vertices, and `-v` illuminates the vertex `v` because `0 in int K`. A point in the relative interior of a face has no normals that are not normals at each vertex of the face; so by (1.1) these directions illuminate `∂K`. Hence `I(K) <= C(N,a) = C(N-1,a)+C(N-1,a-1) <= 2^{N-1}-1`, since at least one further binomial coefficient `C(N-1,·)` is left out.

**From now on `a+b <= N-1`.** Everything below can be applied to `-K` in place of `K` (this exchanges `a` and `b`, and `I(-K) = I(K)`). After such a replacement all quantities `α, β, a, b, H, G, ...` refer to the new body.

**(2.3) Choice of `k`.** *After possibly replacing `K` by `-K` there is an even `k` with `a <= k <= N-b` and `2 <= k <= (N+1)/2`.*
*Proof.* The interval `[a,N-b]` contains two consecutive integers, one even, `p`, and one odd, `q`. For `-K` the interval is `[b,N-a]`, which contains `N-p` and `N-q`. If `N` is even, take `k = p` or `k = N-p`, whichever is `<= N/2`. If `N` is odd and `p <= (N+1)/2`, take `k = p`. If `N` is odd and `p >= (N+3)/2`, then `q >= (N+1)/2` and `k = N-q <= (N-1)/2` is even. As `k >= 1` is even, `k >= 2`. ∎

Since `N >= 4`, also `k <= N-2`.

**(2.4)** Let `H = max_K(z_1+z_2) > 0`, `G = max_K(-z_1-z_2) > 0`. Consider the properties
(P) some point of `K` has `k+1` coordinates equal to `H/2`;
(Q) some point of `K` has `N-k+1` coordinates equal to `-G/2`.
*If (P) and (Q) both hold, then `N = 4` and `K` is a parallelepiped.*
*Proof.* Write `h = H/2`, `γ = G/2`; every sum of two coordinates of a point of `K` lies in `[-2γ,2h]`. Let `u in K` be as in (P): its other `N-k-1 >= 1` coordinates have sum `-(k+1)h`. Let `v in K` be as in (Q): its other `k-1 >= 1` coordinates have sum `(N-k+1)γ`. If `r >= 2` coordinates have all pair sums `>= -2γ` (resp. `<= 2h`), averaging over pairs shows that their sum is `>= -rγ` (resp. `<= rh`).
If `k >= 4`, then `N >= 2k-1 >= k+3`, so both groups have at least two members, and `(k+1)h <= (N-k-1)γ`, `(N-k+1)γ <= (k-1)h`. Multiplying gives `(k+1)(N-k+1) <= (N-k-1)(k-1)`, false.
If `k = 2`, then `v` has one coordinate `(N-1)γ` and the others `-γ`, so `(N-2)γ <= 2h`. If `N >= 5`, `u` has `N-3 >= 2` other coordinates, so `3h <= (N-3)γ <= 2h(N-3)/(N-2)`, false. If `N = 4`, `u` is a permutation of `(h,h,h,-3h)`, so `-2h >= -2γ`; together with `2γ <= 2h` this gives `γ = h`. So `K` contains the orbits of `(h,h,h,-3h)` and `(3h,-h,-h,-h)`, and is contained in `Π' = {z in V : |z_1+z_2|, |z_1+z_3|, |z_1+z_4| <= 2h}`. The map `z -> (z_1+z_2, z_1+z_3, z_1+z_4)` is a linear isomorphism `V -> R^3` (its inverse has `z_1` equal to half the sum), so `Π'` is a parallelepiped with 8 vertices, and these are exactly the 8 points just listed. So `K = Π'`. ∎

If `K` is a parallelepiped in dimension 3, then `I(K) = 8`: in coordinates in which it is `[-1,1]^3`, `u` illuminates the vertex `v` iff `u_iv_i < 0` for all `i`, so the 8 vertices need 8 different directions, and the directions `-v` suffice. There is nothing more to prove in this case. **From now on (P) and (Q) do not both hold.** If `N = 4`, then `k = 2 = N-k`, the interval `[b,N-a]` of `-K` also contains 2, and passing to `-K` exchanges (P) and (Q); so **for `N = 4` we may assume that (Q) fails.**

**(2.5) Gaps.** Coordinates are counted with multiplicity. Let `α'` be the maximum over `z in K` of the `(a+1)`-st largest coordinate of `z`, `β'` the maximum of the `(b+1)`-st largest coordinate of `-z`, `H'` the maximum of the `(k+1)`-st largest coordinate of `z`, `G'` the maximum of the `(N-k+1)`-st largest coordinate of `-z`. By compactness these are attained, so `α' < α` and `β' < β`. If (P) fails then `H' < H/2`: if the `(k+1)`-st largest coordinate of `z in K` were `>= H/2`, the two largest ones would have sum `>= H`, hence `= H`, and the `k+1` largest would all equal `H/2`. In the same way, if (Q) fails then `G' < G/2`.

## 3. The family of sets and the absorbing map

Let `𝓔 = {C ⊆ [N] : |C| even, 2 <= |C| <= k} ∪ {P ⊆ [d] : |P| >= k+1}`.

**(3.1)** `|𝓔| = 2^{N-1} - 1 = 2^d - 1`. Indeed `C(N,s) = C(d,s)+C(d,s-1)`; summing over even `s` from 2 to `k` gives `Σ_{s=1}^{k} C(d,s)`, and the second part has `Σ_{s=k+1}^{d} C(d,s)` members.

All members are nonempty and different from `[N]`, and `[d] in 𝓔`. We shall attach to each `C in 𝓔` one vector `y_C` that is positive on `C` and negative off `C`, with no zero entry; some entries will be tiny.

**(3.2) The map `μ`.** For every `O ⊆ [N]` with `|O|` odd and `|O| <= k-1` we define `μ(O) in [N]\O` and put `g(O) = O ∪ {μ(O)}`, such that `g` is injective. As `|g(O)| = |O|+1`, sets `O` of different sizes cannot give the same `g(O)`.

*(a) `|O| >= 3` (only if `k >= 4`).* Write the word of length `N` that has `)` at the positions in `O` and `(` at the others, and match brackets in the usual way. Unmatched `)` all stand to the left of unmatched `(`. Since `2|O| <= 2k-2 <= N-1`, there are more `(` than `)`, so there is an unmatched `(`; let `μ(O)` be the leftmost one. In the word of `g(O)` this position holds a `)`, still unmatched because all `(` to its left are matched, and to `)` on its left (a matched pair never encloses an unmatched bracket), and all other unmatched `)` stand to its left. So `μ(O)` is the rightmost unmatched `)` in the word of `g(O)`, and `g` is injective on sets of a given size.

*(b) `|O| = 1`, `k >= 4` (so `N >= 7`).* `μ({N}) = d`; `μ({f}) = f-1` for `2 <= f <= d`; `μ({1}) = d`. The pairs `{N,d}`, `{f-1,f}`, `{1,d}` are different.

*(c) `|O| = 1`, `k = 2`, `N >= 5`.* Choose different `e, c_1, c_2, c_3 in [d]`. `μ({N}) = e`, `μ({c_1}) = c_2`, `μ({c_2}) = c_3`, `μ({c_3}) = c_1`, and `μ({f}) = c_1` for all other `f in [d]` (including `e`). The pairs are different, and `e` is not `μ({f})` for any `f in [d]`.

*(d) `N = 4`, `k = 2`.* Write `[3] = {e,p,q}`. `μ({4}) = e`, `μ({e}) = p`, `μ({p}) = q`, `μ({q}) = e`. The four pairs are different.

In case (b) put `e = d`. So always `μ({N}) = e in [d]` and `μ({f}) != N` for `f in [d]`.

**(3.3)** *If `N not in O` and `μ(O) = N`, then `|O| = k-1 >= 3`, `|O| = d/2` and `d in O`.* By (b)–(d), `|O| >= 3`. Position `N` is the only unmatched `(`. If there are `r` matched pairs and `t` unmatched `)`, then `N = 2r+t+1` and `|O| = r+t <= k-1 <= (N-1)/2 = r+t/2`, so `t = 0` and equality holds: `|O| = k-1 = d/2`. The word on `[d]` is balanced, so its last symbol is `)`. ∎

**(3.4)** *Let `k >= 4`, `O ⊆ [d]`, `|O| = k-1`. If `μ(O) = d` then `d-1 in O`. If `d in O` then `μ(O) != d-1`.* If `μ(O) = d` and `d-1 not in O`, the `(` at `d-1` must be matched to a `)` on its right, but the positions `d` and `N` hold `(`. If `d in O` and `d-1 not in O`, the `(` at `d-1` is matched to the `)` at `d`. ∎

## 4. The vectors y_C

For `C in 𝓔` the *free* indices are:
 - `j_C = μ(O) in C`, if `C = g(O)` for some odd `O` with `|O| <= k-1` (this `O` is unique);
 - `i_C = N`, if `N not in C`, `|C| >= k` and `C != [d]`.

At most one of them exists unless `N not in C`, `|C| = k`. The entry of `y_C` at `j_C` is positive and the entry at `i_C` is negative, so the set of positive entries of `y_C` is exactly `C`. Let `0 < η < 1` be small, to be fixed at the end depending only on `K`. The *regime* is fixed once for `K` and `k`: **regime 1** if (P) fails and `N >= 5`; **regime 2** if (P) holds or `N = 4`. In regime 2 the property (Q) fails. The absolute values of the entries of `y_C` at free indices are:
 - if there is just one free index: `η²`;
 - if there are two, in regime 1: `η²` at `j_C`, `η` at `i_C`;
 - if there are two, in regime 2: `η` at `j_C`, `η²` at `i_C`.

The other indices are *nonfree*. There is always a nonfree index in `C` (as `|C| >= 2`) and one outside `C` (if `i_C` exists then `C != [d]`; otherwise there is no free index outside `C`). The nonfree entries of `y_C` on `C` are positive, those off `C` negative, and they are chosen in the proportions below, scaled so that `y_C` is normalised. Put `κ = 1/(4N)`.
 - (E0) *Default:* equal entries on the nonfree part of `C`; equal entries on the nonfree part of `[N]\C`.
 - (E1) `N in C`, `|C| >= 4`, `N != j_C`: every nonfree index of `C` other than `N` has weight `κ`, and `N` has the rest. Off `C`: equal.
 - (E2) `N in C`, `|C| >= 4`, `N = j_C`: by (3.3), `d in C`. Every nonfree index of `C` other than `d` has weight `κ`, and `d` has the rest. Off `C`: equal.
 - (E3) `C = {f,N}` with `f in [d]\{e}`: no free index (`C != g({N})`, and `μ({f}) != N`). Weights `1/2, 1/2` on `C`; off `C`, weight `3/5` at `e` and the remaining `2/5` equally on the other `N-3 >= 1` indices. *Exception, only in case (3.2)(c):* for `f = c_1` the weight at `e` is `1/5` and the remaining `4/5` is shared equally.
 - (E4) `k >= 4`, `C = {f,d}` with `1 <= f <= d-2`: `f` is nonfree, since `f = μ({d})` is false. If `d` is nonfree it has weight `κ`; `f` has the rest. Off `C`: equal.

All nonfree entries have absolute value at least some `κ_0 > 0` that depends only on `N`, for all `η <= 1/4`.

## 5. Every x in ∂K is served by some y_C

Let `x in ∂K` with `A, B, M`, and write `B^c = A ∪ M`. Constants `c_0, c_1, ...` depend only on `N` and `R`.

**(5.1)** *If `A in 𝓔` or `B^c in 𝓔`, then `x` is served*, by `y_A` or `y_{B^c}`, by the remark after (1.3).

Assume from now on that `A, B^c not in 𝓔`. Then `A` has odd size `<= k-1`, or `N in A` and `|A| >= k+1`; and the same alternative holds for `B^c`.

**(5.2)** *If `N in A` and `|A| >= k+1`, then `x` is served by `y = y_C`, `C = A\{N}`.* Here `C ⊆ [d]`, `|C| >= k`, `C != [d]` since `A != [N]`; so `C in 𝓔` and `i_C = N`. Let `n in N(x)`, `c = min_A n`, `g = n_N - c >= 0`. By (1.2) `n_i <= c` off `A`, so in
`y·n = Σ_i y_i(n_i-c) = Σ_C |y_i|(n_i-c) + Σ_{[N]\A} |y_i|(c-n_i) - |y_N| g`
the sums have nonnegative terms. Suppose `y·n <= 0`. Then `g > 0` (otherwise `n` is constant), and `|n_i-c| <= (|y_N|/|y_i|) g` for all `i != N`.
 *One free index, or regime 2.* Then `|n_i - c| <= c_0 η g` for all `i != N`. So `n = c1 + g e_N + ρ` with `|ρ_i| <= c_0ηg`. Compare `x` with a point `z in K` with `z_N = α`: from `n·z <= n·x` we get `gα <= g x_N + c_1ηg`, so `x_N >= α - c_1η`. But `x_N` is the maximal coordinate of `x` and occurs `|A| >= k+1 >= a+1` times, so `x_N <= α'`. This is false for small `η`.
 *Regime 1.* Then (P) fails, `|C| = k`, and with `j = j_C in A` and `h = n_j - c >= 0` we have `n = c1 + g e_N + h e_j + ρ`, `|ρ_i| <= c_0ηg`. Let `z in K` have `z_N + z_j = H`; averaging `z` with its image under the exchange of `N` and `j` we may assume `z_N = z_j = H/2`. As `x_N = x_j`, `n·z <= n·x` gives `(g+h)H/2 <= (g+h)x_N + c_1ηg`, so `x_N >= H/2 - c_1η`. But `x_N <= H'` as `|A| >= k+1`, false for small `η`. ∎

So assume now that `|A|` is odd and `<= k-1`. Let `m = μ(A)`, `C = g(A) = A ∪ {m}`, so `j_C = m` and all indices in `A` are nonfree for `C`.

**(5.3)** *If `m in M`, then `x` is served by `y_C`.* We use (1.3). `|y_C|(A) = 1-|y_m| >= 1-η`, and `B ⊆ [N]\C`. If `B` contains a nonfree index then `|y_C|(B) >= κ_0 > η`. Otherwise `B = {N}` and `B^c = [d] in 𝓔`, which is excluded. ∎

**(5.4)** *If `m in B` and `x` is not served by `y_C`, then `N in B^c` and `|B^c| >= k+1`.* It is enough to show `|B^c| >= k`: since `B^c not in 𝓔`, then `|B^c| != k`, and `B^c` is not a subset of `[d]`. Let `n in N(x)` with `y_C·n <= 0`, `c = min_A n`, `g = c - n_m`. Then
`y_C·n = Σ_A |y_i|(n_i-c) + Σ_{[N]\C} |y_i|(c-n_i) - |y_m| g`,
where `n_i <= c` off `A`. As before `g > 0` and `|n_i-c| <= (|y_m|/|y_i|) g` for `i != m`.
 *One free index, or regime 1.* Then `n = c1 - g e_m + ρ`, `|ρ_i| <= c_0ηg`. Comparing with `z in K`, `z_m = -β`, gives `-x_m >= β - c_1η`. As `-x_m` is the largest coordinate of `-x`, and `β' < β`, for small `η` this forces `|B| <= b`. So `|B^c| >= N-b >= k`.
 *Regime 2.* Then (Q) fails, `N not in C`, `|C| = k`, `|A| = k-1`. If `N in M`, then `B^c ⊇ A ∪ {N}` has at least `k` elements. If `N in B`, then `n = c1 - g e_m - h e_N + ρ` with `h = c-n_N >= 0`, `|ρ_i| <= c_0ηg`. Taking `z in K` with `z_m = z_N = -G/2` (average as above), and using `x_m = x_N`, we get `-x_m >= G/2 - c_1η`. If `|B| >= N-k+1` then `-x_m <= G'`, false for small `η`. So `|B| <= N-k` and `|B^c| >= k`. (If `m = N`, the conclusion `N in B^c` contradicts `m in B`; so then `x` is served by `y_C`.) ∎

So assume now: `|A|` odd, `|A| <= k-1`, `m = μ(A) in B`, `N in A ∪ M`, `|B^c| >= k+1`. In particular `|M| = |B^c|-|A| >= 2`.

**(5.5)** *If `N in A` and `|A| >= 3`, then `x` is served.* Choose `m' in M`, `m' != d`, and let `C = A ∪ {m'}`. Then `N in C`, `4 <= |C| <= k`, `|C|` is even, so `C in 𝓔`, and no index off `C` is free. Use (1.3): `A ⊆ C`, `B ⊆ [N]\C`, and `|y_C|(A)+|y_C|(B) > 1` iff `|y_C|(m') < |y_C|(B)`. The right side is at least `1/N` (equal weights off `C`). If (E1) applies, `m' != N`, so the entry at `m'` is free or of weight at most `κ`. If (E2) applies, the same holds since `m' != d` and `m' != N`. In all cases it is at most `max(η,κ) < 1/N`. ∎

(Here and below the scaling by the factor `1-η²` or `1-η`, needed for normalisation, only decreases the nonfree entries of `C`; off `C` there is no scaling when no index off `C` is free.)

**(5.6)** *If `A = {N}`, then `x` is served.* Here `m = e in B` and `M ⊆ [d]\{e}`, `|M| >= 2`. Choose `m' in M`, in case (3.2)(c) with `m' != c_1`. Let `C = {N,m'}`. By (E3) `|y_C|(A)+|y_C|(B) >= 1/2+3/5 > 1`; use (1.3). ∎

**(5.7)** *Let `N in M`.* Put `Q = B^c\{N}`. Then `|Q| >= k`, `Q ⊆ [d]`, `Q != [d]`, so `Q in 𝓔`, `i_Q = N`; and `A ⊆ Q`. By (1.3), since `|y_Q|(B) = 1-|y_N|`, `x` is served by `y_Q` if `|y_Q|(A) > |y_N|`. This holds if `A` contains an index that is nonfree for `Q` (as `κ_0 > η`), and also in regime 2 (as `η > η²`). There remains the case

(T) regime 1, `|Q| = k`, `A = {f}` with `f = j_Q = μ(Q\{f})`, `f in [d]`, and `μ({f}) in B = [d]\Q`.

In particular `N >= 5`.

*Case `k >= 4`; `e = d`.*
 - `d in B`: then `f != d`. Let `C = {f,N}`. By (E3) `|y_C|(f) + |y_C|(B) >= 1/2 + 3/5 > 1`, and `B ⊆ [N]\C`; use (1.3).
 - `d in Q`, `f = d`: by (3.4) `d-1 in Q`, so `μ({d}) = d-1 not in B`, contrary to (T).
 - `d in Q`, `f != d`: by (3.4), applied to `Q\{f}`, which contains `d`, `f != d-1`. So `f <= d-2`. Let `C = {f,d} ⊆ Q`. By (E4) the entry at `d` is at most `max(κ,η) < 1/N`, while `|y_C|(B) >= 1/N` (equal weights off `C`, no free index off `C` since `|C| = 2 < k`). So `|y_C|(f) + |y_C|(B) > 1`; use (1.3).

*Case `k = 2`, `N >= 5`; case (3.2)(c).* `Q = {f,q}` with `f = μ({q})`, `q in [d]`. So `f in {c_1,c_2,c_3}`, `f != e`. Let `C = {f,N}`; then `B = [d]\{f,q}` is `[N]\C` without `q`, and by (1.3) it is enough that the weight of `q` in (E3) is less than `1/2`.
 - `q = e`: then `f = c_1`, and the weight of `e` is `1/5` by the exception.
 - `q != e`: the weight of `q` is `(2/5)/(N-3)` if `f != c_1` and `(4/5)/(N-3) <= 2/5` if `f = c_1`. ∎

All cases are covered: (5.1); (5.2); then `m in M` (5.3), or `m in B` with (5.4) leading to (5.5), (5.6) if `N in A` and (5.7) if `N in M`. The smallness conditions on `η` involve only `N`, `R` and the positive gaps `α-α'`, `β-β'`, and `H/2-H'` (regime 1) or `G/2-G'` (regime 2), together with `η <= 1/4`, `η < κ_0` and `η < 1/N`; so one `η` works for all `x`. By (3.1) `∂K` is illuminated by the `2^d - 1` directions `-y_C`, `C in 𝓔`. ∎
