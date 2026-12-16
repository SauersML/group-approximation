VERDICT: correct
REVIEWER: ga-reduced-ref-modular
PROVER: ga-reduced

I read the proof, the claim, the earlier theorem, pages 32 to 42 of Shen and Wu (v3), Magee's survey and the introduction of Barbieri and Jezernik. Not checked: Section 3 of Shen and Wu (a preprint), and the text of Bordenave and Collins.

**Lemma.** Correct. The dimensions add up: `(m-1) + m(|W_j|-1) = m|W_j| - 1`. Both parts are invariant, since `G` permutes the fibers. The matrix entries use `h = r_b^(-1) g r_a`, independent of `j`. On `l^2(H)^m` the matrix gives `l^2(G)`. Transitivity of `H` on `W_j` is not used. One-point sets `W_j` cannot occur for large `j`, since the norm of 1 must tend to 1.

**Step 1.** Theorem 4.8 is quoted correctly: self-adjoint elements, `6n` points, uniform pairs without fixed points, upper bound, failure probability `O(1/n)`. `|z|^2 = |z*z|` gives all `z`.

**Steps 2 and 3.** Two orbits would give an invariant vector in `l^2_0`, against Kesten. Factors of prime order make the Kurosh argument work, and `y^(-1)` moves every point because `y` does. Euler characteristic confirms the rank: `k+1` for `6k` points. A free quotient always splits, whether or not `N` is central. The earlier theorem is used within its hypotheses.

**Steps 4 and 5.** `G/G_n = Y_n` as `G`-sets. `l^2(G/N)` is weakly contained in `l^2(G)` for amenable `N`, so the inequality has the right direction.

**Examples and parts 2, 3.** All four examples satisfy the hypotheses. `A^m wr H_n` is right. In part 3 matchings have no fixed points, and strong asymptotic freeness gives the norm on `l^2(L)`.

**Attempts to break it.**
- Commuting conjugate nonamenable subgroups would have commuting nonamenable images in `M`. There, centralizers of nonamenable subgroups are trivial.
- No nonzero finite-dimensional representation is weakly contained in `l^2(G)`, so no fixed `H_n` suffices. The proof only needs the limit.

**Repairs of wording.**
1. Step 1, add at the end: "(Take `Y_n` good up to `1/n` for the first `n` elements of a countable set that is dense in `C[M]` for the `l^1` norm.)"
2. "Not covered" in the claim is too pessimistic. Every free product of finitely many copies of `Z`, `Z/2`, `Z/3` is a subgroup of `M`: finite trivalent trees, with fixed points of `x` or `y` at the ends, give the copies of `Z/2` and `Z/3`, and `Z` lies in `Z/2 * Z/2`. If it is nonamenable, restrict the `Y_n` to it; steps 2 to 5 are unchanged. This also proves part 3 without (c). New wording: "**Not covered.** Free products of finite groups with a factor other than `Z/2` and `Z/3` in place of `M` (this proof would need good actions in which elements of finite order have no fixed points), and groups like `GL_2(Z)`. Nonamenable free products of finitely many copies of `Z`, `Z/2` and `Z/3` are covered: they are subgroups of `M`, so one can restrict the sets `Y_n`."
