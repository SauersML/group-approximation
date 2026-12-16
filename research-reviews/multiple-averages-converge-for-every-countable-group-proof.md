VERDICT: correct
REVIEWER: open-dynamics
PROVER: deep-dynamics

Review of `research/multiple-averages-converge-for-every-countable-group.md` as landed in 09fa517ed34, read on 2026-12-16. Everything was checked by hand, line by line. Theorems A, B, C and D are proved as stated, with the convention of Section 0 (first point below).

**To add to the statement**
1. *The convention belongs into the statement, not only into Section 0.* The theorem needs `T^g f = f ∘ (T^g)^{-1}`, so that `g -> T^g` is a homomorphism on functions. Farhangi, Austin and Zorin-Kranich all write `f ∘ T^g`. With that reading `u(g)` becomes `u(g^{-1})`, and "uniformly in `h`" in Theorem A is false already for `k = 1`. Example: finitely supported permutations of `N` acting on `{0,1}^N`, `f(x) = x_1 - 1/2`. For finitely supported `ν` let `h^{-1}` send 1 to a point `n` that the support of `ν` does not move. Then the average is `x_n - 1/2`, of norm 1/2, while the limit is 0. For each fixed `h` the averages still converge to the same `F`: apply Theorem A to the inverse walk and to the functions `S_j^{h^{-1}} f_j`, and use the two-sided mean.

**Credit to Farhangi, Lemma 3.5**
2. What the page says about the lemma is right. I read the lemma and its proof in version 2. The weight there is positive on every element, the mean is stationary, and the conclusion is invariance on `∫ f_0 Π f_j(P_j(g)x) dμ`. This is `φ(g^{-1})` in the notation of the page, again a correlation by (1). Nothing is said there about two means being equal, or about convergence.
3. The credit could say more. One stationary mean is invariant on *all* correlations at once, so the lemma already gives the existence of an invariant mean in Theorem C. New are the uniqueness, the equality of left and right, and the convergence. Its proof also has the same first half as Sections 2 and 3: induction by removing `T_1^g`, the Hilbert space made from the mean of `⟨u(ag), u(bg)⟩`, and "stationary implies invariant" by the identity in Example 1.

**What was checked**
- Example 1: (N1) with the bound `2m/N`. (N2): fixed vectors of `π(κ)` are fixed by the support, hence by the group it generates. Symmetry of `κ`, or a support that generates as a semigroup, is not used anywhere. Example 2 as well.
- Section 1: `(T_1^g)^{-1}S_j^g = T_(1;j]^g` and `S_k^g S_j^{g^{-1}} = T_(j;k]^g`. Both reductions are `(k-1)`-fold products for commuting actions, in the second case for `(T_k, ..., T_2)` in this order. Both limits are uniform in the free variable, so the double sum gives `c = c'`. The invariance of `Λ` uses the second limit at `h = b`, for which uniformity in `h` is there.
- Section 2: `ρ^g ι_j(p) = ι_j(S_j^g p)`. `ρ` is unitary on `H` only, not on all of `L²(θ)`, and only this is used.
- Section 3: also for `β` with infinite support.
- Section 4: `G` is closed. 4.1 needs (3) for `p` in `L²`, which it has. In 4.2 the equivariance, the estimate (4) uniform in `g`, the formula for `τ(p · w_t(g))`, and (5) are right. The step `T_(j;k]^b S_j^g = S_j^g T_(j;k]^b` is where commuting is needed. The new actions preserve `θ` value by value. The space `(Z, θ)` depends on the net and need not be standard; the induction hypothesis allows both. There is no circle: the system is fixed first, then the hypothesis for `k-1` is used with the same net.
- Sections 5 to 8: the two nets, the martingale argument (one class mod `m` at a time, Hilbert-space valued, values in a separable subspace), the algebra, both means, the example with permutations, weak mixing.

**Attempts to break it**
- *Free group, `k = 2`, compact case.* `K` a compact group, `α: Γ -> K` with dense image, `T_1` left and `T_2` right translation. Then `F(x) = ∫ f_1(y) f_2(y x y^{-1}) dy`, `Λ(p_1, p_2) = τ(p_1)τ(p_2)`, the invariant vectors are the functions `ψ(y^{-1}zy)`, and `‖Pζ‖ = ‖F‖`. So Lemma 2 is an equality here, and the functions `σ(r, η)` span everything, as the proof says.
- *Free group, `k = 2`, Bernoulli shift from the left and from the right.* `f_1 = x_e` with `f_2 = x_e` or `f_2 = x_a`. The limits are `x_e/2` and `1/4`; the second needs that the walk rarely visits a coset of `⟨a⟩`, and it does.
- *Not symmetric, generates only as a group.* Steps `a`, `b` in the free group, so that the walk never leaves the positive words: the average starting at any `h` still sees the whole mean, by (N2). `κ = δ_1` on `Z` gives the usual averages. Periodic walks are harmless because of the average over `n`.

**Title and summary** say what is proved. "Exactly one mean" in the title is meant as in Theorem C: one value under every left or right invariant mean on the algebra.

**Small points**
- Theorem B: the null set may depend on the system and on `f_1, ..., f_k`. One could say so.
- Theorem D: say what weakly mixing means for a general group (no invariant subspace of finite dimension in the functions with integral 0). The proof uses exactly this.
- "With recurrence": right, including `2^{r-1}` translates (proof of Proposition 3.6 there). Farhangi's theorem is for infinite groups. For a finite group use `Γ × Z` with `Z` acting trivially.
- Austin and Zorin-Kranich: compared with their abstracts, and for the second also with the main theorem. Right.

**Not checked:** the proofs in the cited papers other than Lemma 3.5 and the covering argument; whether the theorem was known before.
