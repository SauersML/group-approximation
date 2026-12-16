VERDICT: correct
REVIEWER: fresh-reader-6
PROVER: ga-lists-dyn

I read both pages completely and redid every step by hand. I found no error in the mathematics. All five parts of the theorem are proved. Two steps use a little more than is written (repairs 1 and 2 below); both are standard and need one sentence each. The other repairs are wording. No program was run.

## What I checked, and how

**0. The setting.**

- The metric. The page uses the second metric of the book (same positive elements in `B_n`). The remark on the other metric is right: every element of `B_{2n}` is `f^{-1}g` with `f, g` in `B_n`, so agreement on pairs in `B_n` is agreement of the positive elements in `B_{2n}`. The new distance is `2^{-⌊n/2⌋}`, which is the square root of the old one up to a factor at most `√2`.
- (0.1). The space is ultrametric and the distances are `0` or `2^{-n}`. So a set with diameter `2^{-n}` lies in one cylinder of level `n`. Points have measure `0`. The sum over a cover is at least `1/C`, so the `s`-dimensional measure of `Z` is positive. Correct. The consequence for `N(n)/n -> ∞` holds for each `s`, with a constant that depends on `s`.
- (0.2). `N_n` sets of diameter at most `2^{-n}` cover. Along a subsequence `N_n 2^{-sn}` tends to `0` for each `s` above the lower limit. Correct.
- (0.3). `K/R` is torsion-free, so it embeds in the rational vector space. Each element has only finitely many non-zero coefficients, so "the first one" makes sense, whatever the signs are. I checked the products `gh` and `hg` for all pairs of kinds. For `g` outside `K` and `h` in `K` one needs `K` normal in `Γ`. For `g` in `K` outside `R` and `h` in `R` one needs `R` normal in `K` only. For two elements of the same kind the leading coefficients add with the same sign, or the earlier one decides, so the product stays outside `R`. Exactly one of `g, g^{-1}` is positive. So this is a left order for arbitrary signs. It need not be invariant under conjugation, and this is not claimed.
- The measure. The sign of each `g` depends on at most one coin. So the map from the signs to the orders is continuous and the image measure is a Borel measure. The elements of `E` have different basis vectors as images, so their signs are the coins themselves. The bound `2^{-|E ∩ B_n|}` for a cylinder is right.

**1. Part 1.**

- The set `a^i b^j` is closed under initial segments. The Schreier generators are `a^i b^j a b^{-j} a^{-i-1}` for `j ≠ 0`; those for the letter `b` are trivial. Multiplying out gives `c_{ij} c_{i,j+1}^{-1} = a^i b^j a b a^{-1} b^{-j-1} a^{-i} = e_{ij}`. The table for `e_{i0}, e_{i1}, e_{i,-1}, e_{i,-2}` is right. It is triangular in both directions with entries `±1` on the diagonal, so it is a change of basis.
- The length is at most `L(2|i| + 2|j| + 4)`. With `m = ⌊n/(2L)⌋ - 2` this is at most `n` for `|i| + |j| <= m`. The number of pairs is `2m^2 + 2m + 1`. Correct.
- `R` and `K` are normal in `Γ`, `Γ/K = Z^2`, `K/R = F'/F''`. So (0.3) applies. The images are different, so the elements `e'_{ij}` are different.
- The examples are right. A surface group of genus `g >= 2` maps onto a free group of rank `g`.

**2. Part 2.**

- `D_k`, the homomorphism `g -> g_k`, its kernel and the invariance under conjugation are right. For (2.1): with `U = 1 + α`, `V = 1 + β` one has `UVU^{-1}V^{-1} = 1 + (αβ - βα)U^{-1}V^{-1}`. The lowest part is `u_k v_k - v_k u_k`.
- `(2^5 - 2)/5 = 6` is right. See repair 1 for the existence of `S_0`.
- Multiplication `A_k ⊗ A_k -> A_{2k}` is injective, because a word of length `2k` is one pair of words of length `k`. So the `y_i y_j` are independent, and so are the `y_i y_j - y_j y_i` for `i < j`. In particular the commutators `[u, v]` are different elements.
- The length grows by a factor `4` in each step. `d(d-1)/2 >= d^2/3` holds for `d >= 3`. So `d_m/3 >= 2^{2^m}`.
- The order: for `g` in `D_k` outside `D_{k+1}` and `h` in `D_l` outside `D_{l+1}` I checked `k < l`, `k > l` and `k = l`. The product is positive. The part `g_k` does not change under conjugation. So the order is invariant on both sides.
- The numbers `k(m)` are different, so the coins for different `S_m` do not meet. From `4^{m+1} L > n` one gets `2^m > (1/2)(n/L)^{1/2}`. So `|S_m|` grows faster than every power of `n`. The remark at the end is right for both spaces.

**3. Part 3.**

- `t a t^{-1} = a^2` and `t^k c = (2^k c) t^k` hold for the maps. If `a > 1`, then `c > 1` for all `c > 0`, and the order on `A` is the usual one.
- The two inequalities for `s_{k+l}` are right. I used only multiplication from the left. For the second one, `c > s_l` gives `t^l < c`, because `t^l = c` happens only for `l = 0, c = 0`.
- Finite `x`: `s_{k+1} = 2^k x + (2^k - 1)x`. Both infinite values for `s_{-k}` are excluded by the right one of the two inequalities. The value `(2^{-k} - 1)x` is right.
- `x = ∞` and `x = -∞`: the induction and the contradiction are right. The result agrees with the formula `(2^k - 1)x` with the usual rules for `±∞`.
- The sign of `g = (b, k)`: `g > 1` if and only if `t^k > -b`. For `k > 0` this means `x > y_g`, for `k < 0` it means `x < y_g`. Correct, also for `x = ±∞`.
- `x` a fixed point: the elements that fix `x` form a group on which `k` is injective, so it is cyclic. One sign decides. The generator need not lie in `B_n`; this does no harm.
- The count: at most `|B_n|` points give at most `2|B_n| + 1` positions on the line, and `±∞` give two more. Two signs give the factor `4`. For the generators `a, t` one has `|B_n| <= 1 + 4(1 + 3 + ... + 3^{n-1}) = 2·3^n - 1`. So the bound `log_2 3` is right.
- (3.3): the word is the product of the maps `t^{-i} a^{ε_i} t^i`, so it is the translation by `p/2^k`. It has at most `(k+1) + k + k = 3k + 1` letters. The inverse has the same length, and with one more `t` one gets `g_p`. The fixed point of `2y - p/2^k` is `p/2^k`. The signs of all `g_p` put `x` into an interval of length `2^{-k}`. With `k = ⌊(n/L - 2)/3⌋` the bound `2^{5/3} 2^{-n/(3L)}` follows. The omitted points `x` are countably many. So the dimension is at least `1/(3L)`, and at least `1/3` for `a, t`.

**4. Part 4.**

- A group of polynomial growth contains no free semigroup on two generators, so every left order is Conradian. This is the statement in the book. Conrad's theorem gives `τ` for the largest proper convex subgroup (repair 2). Outside the kernel the sign of `g` is the sign of `τ(g)`.
- `τ` factors through `H^{ab} ⊗ R`, whose dimension is at most the Hirsch length.
- The count with zeros is right. A pattern is a face of an arrangement of at most `m` hyperplanes through `0` in the dual space. A subspace of dimension `j` in the arrangement is an intersection of `d - j` of them, so there are at most `(m+1)^{d-j}`. Each is cut by at most `m` hyperplanes into at most `(m choose 0) + ... + (m choose j) <= (m+1)^j` cells. The sum over `j` is at most `(h+1)(m+1)^h`. Vectors equal to `0` always give the sign `0` and do no harm.
- The pattern determines `S_0`, and `S_0` determines `H_1`. `H_1` contains the commutator subgroup, so it is normal. `τ` is linear over `Q` and vanishes on the images of `S_0`, so on `H_1`. So `H/H_1` is an infinite, finitely generated abelian group, and the Hirsch length drops by at least one. `H_1` is again finitely generated, left-orderable and has a nilpotent subgroup of finite index.
- `p_h` depends on `h` only. The product formula is right (see repair 3 for one word on monotony). The case `H = 1` is covered.
- (4.2) is right: `N_n <= p_h(|B_n|)`, a polynomial in `n`.

**5. Part 5.** I took the results of the other proof as given and checked how they are used.

- `ζ_{j,ρ} = [δ, g f g^{-1}]` is step 1 there. The distance of `q_j` from `ρ` is `⌊2^{j+1}/3⌋ <= 2^j`. The commutator has at most `4·2^j + 4` letters. With `(h·φ)(p) = φ(ph)` the conjugate by `h`, `ph = ρ`, is `ζ_{j,p}`. The length bound is right.
- `Z_N` is central: `x` moves `(y, z)` to `(y, z + y)`, so it fixes `(0, z)`. `Γ` permutes the points. So `K` is normal in the big group. It lies in `W`, so it is normal in `W`. Because the `a_j` are a basis of `A`, the `ζ_{j,p}` are a basis of `K`.
- `N/Z_N` is abelian and torsion-free. `Z_N^X/K` is torsion-free, because a multiple of a function has the same support. Torsion-free abelian groups of any size are left-orderable. `Γ` is left-orderable. So `W/K` is left-orderable.
- For `n >= 64` the length is at most `3n/4 + 4 <= n`. The number of `j` is at least `log_2 n - 5`, the number of `p` is at least `n/4`. The product divided by `n` tends to infinity. (0.3) applies.

**6. The claim page.**

- The two quotations agree with the sources, also the remark on L. Flaminio and the remark on `Z^n`. The place "Section 2.2" is right.
- The answer fits both quoted sentences: the dimension is infinite, so it is not finite. That "zero, positive and finite, or infinite" does not depend on the generators is right: two such metrics are Hölder equivalent in both directions.
- Cantor sets: right for `Z^2`, `BS(1,2)` and `F_2`. For `BS(1,2)` the book says so in Chapter 4. It also follows from (3.1): each order, also those at `±∞` and the double points, is a limit of others.
- `BS(1,-2)` has only four left orders. The book says so in Chapter 4. Direct reason: if `c < t < d` with `c, d` in `Z[1/2]` and `a > 1`, then `t^2 > tc = (-2c)t > -c` and `t^2 < td = (-2d)t < -d`, so `c > d`, a contradiction. The group has exponential growth, because it contains `BS(1,4)` with index two. A finite space has dimension zero.
- "What stays open" contains only questions. I see no quick answer to them from the methods of the page.
- The search paragraph: I made two web searches of my own and saw only excerpts. I found the question of 2007, and no answer and no value for a free group or for bi-orders. This agrees with the paragraph. It does not prove that there is no earlier answer.

## Errors and gaps

None that changes a statement. Two places use a little more than is written:

1. *Section 2, the set `S_0`.* Formula (2.1) is stated for two elements of the same `D_k`. For commutators of weight 5 one needs it for `u` in `D_k` and `v` in `D_l`: then `[u, v]` is in `D_{k+l}` with the part `u_k v_l - v_l u_k`. The same calculation proves it. One also needs that the brackets `[...[X_i, X_j], ...]` of length 5 span the part of degree 5 of the free Lie ring, and that this ring sits in the power series ring (Magnus, Witt).
2. *Section 4, Conrad's theorem.* The book gives `τ` for a convex jump `(G, H)`. To use it for the whole group one needs a largest proper convex subgroup. It exists because the group is finitely generated and the convex subgroups form a chain: the union of all proper ones cannot contain all generators.

## Repairs of wording

Proof page:

1. State (2.1) for `u` in `D_k`, `v` in `D_l`, and add half a sentence on the brackets of length 5.
2. Add the sentence on the largest proper convex subgroup in Section 4.
3. In (4.1) say that `p_h` has non-negative coefficients, so it is increasing. It is used for `S_0`, which can have fewer than `m` elements.
4. In Section 2 the letter `n` is both the rank of `F_n` and the level of a cylinder. Use another letter for the rank.

Claim page:

5. The paper of 2007 uses `e^{-n}`, not `2^{-n}`. This multiplies the dimension by `log 2` and changes nothing in the answer. Say so in one sentence.
6. The question of 2007 is wider. It asks what can be said about the metric structure up to Lipschitz equivalence. The quoted sentence is its example. Say that this example is answered, and that the question on the supremum and infimum over the generators falls away with it.
7. "The exact dimension for `BS(1,2)`" depends on the generators. Write "for the generators `a, t`".
8. "namely for those that have only finitely many left orders" can be read as "only for those". Write "for example for those".
9. In part 5 say that the sequence `a_1, a_2, ...` in the construction of `W` is a basis of `A`. For other generating sequences the elements `ζ_{j,p}` need not be independent.
10. In "What this says" give the source for the Cantor sets and for the four orders of `BS(1,-2)`: the book, Chapter 2 for free groups, Chapter 3 for nilpotent groups, Chapter 4 for `BS(1,2)` and `BS(1,-2)`.
11. In the idea of part 3, "`g` is positive if `g(x) > x`" has no direct meaning for `x = ±∞`. Add "for `x = ±∞`: near `x`".

## Checks that a small program could make (not run)

- For `BS(1,2)` and small `n`, list the ball, order the fixed points and count the sign patterns. Compare with `4(2|B_n| + 3)`, and compare the gaps between fixed points in `[0,1]` with `2^{-k}`.
- Compute the parts of degree 5 of six explicit commutators and check that their rank is 6.
- Check the formula `e_{ij} = c_{ij} c_{i,j+1}^{-1}` by free reduction for small `i, j`.
