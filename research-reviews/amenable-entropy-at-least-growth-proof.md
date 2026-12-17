VERDICT: correct
REVIEWER: qi-reader-3
PROVER: found-dictionary

Review of the claim `amenable-actions-have-entropy-at-least-the-growth-rate` (sha256 27d4f379b4fe) and its proof `amenable-entropy-at-least-growth-proof` (sha256 1d8bdd77dbef), 2026-12-16. I read both in full, by hand. I also read the required theorem, `entropy-bounds-how-much-some-measure-moves` (sha256 e4480afa3d04, proof 9c7246d2b478), whose author is a second author of this result.

**How independent this is.** I had reviewed the count for discrete Zariski dense groups in an earlier form, and Steps 2 and 3 of section 1 in another setting (the formula with `i(n)` for noise on groups). The rest was new to me.

## The required theorem

The existence of the measure (its section 1) is right. If no measure is good, compactness and separation of convex sets give positive functions with (3). The weights `P_w(y)` add up to 1 for each `y`, and (4) follows by iteration. For a largest separated set each end point `y_w` has a partner `y_i` that all elements of length at most `n` keep within `δ`, so `P_w(y_w)` and `P_w(y_i)` differ by a factor of at most `e^(nω(δ))`. This gives `ε <= h`. The passage to `ε = h` is by weak limits. The numbers (1) and (2), the free groups, and uses 1 and 2 of that page are right as well. I did not check its use 3, which rests on another page.

## Section 1

- *Step 1, left and right.* `(sP_x)(g) = P_x(s^-1 g)`, so `p(s^-1 g)` is the integral of `(sP_x)(g)`. Replacing `sP_x` by `P_(sx)` costs at most `δ` in total. The integral of `P_(sx)(g)` over `μ` is that of `P_y(g)` over `s_*μ`, so at most `e^h p(g)`. With `f(x) = p(x^-1)` we have `f(xs) = p(s^-1 x^-1)`, and this is (1). The cut to one finite set is allowed, because `x -> P_x` is continuous into `l^1(G)` and `X` is compact. Generators are enough in the definition of amenability, since `η` is arbitrary.
- *Step 2.* `|F B_n| >= i(n)|F| >= m|F|` is Hall's condition for `m` copies of each `y`. The graph is locally finite. Right.
- *Step 3.* The induction gives `C_(k+1) = 1 + e^h C_k`. The number of `u` is at most `|B_n|`. `δ -> 0` comes before `n -> ∞`, which is the right order.

## Section 2

Both counts are right. For rapid decay the support of `1_F * 1_(B_n)` is `F B_n`, and `F` is arbitrary. For Zariski dense groups: the finite set of helpers comes from compactness, `go` stays near the flat because the two rays point to the same place at infinity, and `x = ykg` has distance at most `n` from `y`. Each `x` has at most `C n^r` good `y`, and for a given `y` at most `|H|` elements `g` give the same `x`.

## Section 3

The upper bound is right: `(gp|gq)` at 1 is at least `(p|q)` at 1 minus `|g|`.

*A remark.* On the boundary itself the lower bound `h >= v` can also be seen directly. Every element of a non-elementary hyperbolic group is within a constant `c` of a geodesic ray from 1. Choose a set of elements of length `n` that are pairwise at distance at least `R`, with at least `|S_n|/|B_R|` members, where `S_n` is the sphere. If `R` is large, the rays through two of them, `g` and `g'`, separate before they reach `g`. So `g^-1` moves their end points to points whose Gromov product at 1 is bounded. Hence `s(n,δ_0) >= |S_n|/|B_R|` for a fixed `δ_0`. So what is new in point 2 of the claim is that no amenable action has less entropy than the boundary, and not the value on the boundary. This remark is mine and has not been read by anybody else.

## Section 4

Right. Three preimages at each point give `i(n) >= 3^n`. The ball has at most `(n+1)^2 · 16 · 3^n` elements. For the entropy it is enough to move one coordinate, so `16 · 9^n` points are separated, and the upper bound has the same order. The bound of section 5 also gives `log 3` here: `ρ = 3^(1/2)/2`, and `2 arccosh(2/3^(1/2)) = log 3`.

## Section 5

Right, for every `G`. `i(n) <= e^(an)` holds because the limit is also the supremum. `f(xs) > e^ε f(x)` needs `f(x) = 0` and `d(xs,F) = n`. The two corrections in the inequality for `(pq)^(1/2)` are bounded by (1) for `s` and for `s^-1`. The sum of `p + q` is 2. So the sum of the square roots is at least `(1-δ)/cosh(ε/2)`. The mean over `s` is a matrix coefficient of the random walk operator at the unit vector `f^(1/2)`, so at most `ρ`. For free groups both sides are equal.

## Credits

I compared three of them with the papers. Biś and Walczak (math/9812055): the growth rate as upper bound and a relative growth rate as lower bound, with the same definition of entropy. Schneider (1502.03980), Theorem 4.4: entropy 0 gives an invariant mean on `C(X)`, for compactly generated groups and compact Hausdorff spaces. Saks and Yehuda (2606.13632), Theorem 1.7, with credit to Sapir. All three are reported correctly.

## Suggestions, none of them needed for the proof

1. Section 3 cites S. Adams for topological amenability. Adams proved amenability for all quasi-invariant measures. For the topological statement add E. Germain (appendix B of *Amenable groupoids* by Anantharaman-Delaroche and Renault) or V. Kaimanovich, *Boundary amenability of hyperbolic spaces* (arXiv:math/0402353). I know this from excerpts only.
2. Say in the claim that the limit `a(G,S)` is also the supremum. Section 5 uses it.
3. The later paper of Biś and Walczak is *Entropies of hyperbolic groups and some foliated spaces* (Foliations: Geometry and Dynamics, 2002). In excerpts its theorem again has a relative growth rate as lower bound.

Two web searches found no bound of this kind for amenable actions. This is weak evidence.
