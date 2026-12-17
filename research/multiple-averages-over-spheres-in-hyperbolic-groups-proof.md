---
rg: 2
id: multiple-averages-over-spheres-in-hyperbolic-groups-proof
kind: route
title: Cut the geodesic words at their returns to one vertex of the automaton; the loops form a random walk
target: multiple-averages-over-spheres-in-hyperbolic-groups
requires:
  - multiple-averages-converge-for-every-countable-group
---

The method of steps 1 to 5 is that of I. Gekhtman, S. Taylor and G. Tiozzo (arXiv:2209.06776) for one action on a homogeneous space; see the claim page. Notation as in the claim. Put `S_j^g = T_1^g ... T_j^g`. Because different actions commute, each `S_j` is an action, and `u(g) = Π_j S_j^g f_j`. "Theorem A" and "Theorem D" are those of `multiple-averages-converge-for-every-countable-group`. All limits of functions are in `L²(X, μ)`.

**What is used about `Γ`.**
- (M) There is a finite directed graph with a start vertex `v_0` and edges labelled by elements of `S`, such that for every `n` the product of the labels is a bijection from the paths of length `n` that start at `v_0` to `S(n)`. All vertices can be reached from `v_0`.
- (G) `|S(n)| <= Cρ^n` for all `n`, where `ρ = lim |S(n)|^{1/n}`.

For hyperbolic groups (M) is due to Cannon and Gromov, and (G) to Coornaert (if `Γ` has a cyclic subgroup of finite index, `|S(n)|` is bounded and `ρ = 1`). For a path `c` let `|c|` be its length and `c̄ ∈ Γ` the product of its labels. Since `|S(m+n)| <= |S(m)||S(n)|`, also `|S(n)| >= ρ^n`.

**0. Theorem A with a prefix and a suffix.** Let `κ` be a probability measure on `Γ`, let `ℓ_1, ℓ_2, ...` be independent with law `κ`, `Y_i = ℓ_1...ℓ_i`, and let `a, y ∈ Γ`. *Then `(1/K) Σ_{i=1}^K E u(aY_iy)` converges.* For

    u(a g y) = Π_j S_j^{a g a^{-1}} (S_j^{ay} f_j),

and `aY_ia^{-1}` is the random walk with the independent steps `aℓ_ia^{-1}`. Apply Theorem A to the group `Γ_a` that these steps generate, to the restricted actions, and to the functions `S_j^{ay}f_j`. The support of `κ` may be infinite.

**1. Paths.** Call a strongly connected component of the graph *maximal* if its adjacency matrix has spectral radius `ρ`. No component has a larger one, by (G). There is no path from one maximal component to another one: otherwise, by running through loops in the first and then in the second, one would get at least `cnρ^n` paths of length `n` from `v_0`, for infinitely many `n`. So a path from `v_0` either meets no maximal component, or it is in a unique way a product `p c q`, where `c` is a path from `v` to `w` in a maximal component `C`, `p` leads from `v_0` to `v` and is in `C` only at its end, and `q` starts at `w` and leaves `C` with its first edge or is empty. Outside the maximal components all spectral radii are smaller than `ρ`. So for some `σ < ρ` there are `O(σ^n)` paths of length `n` of the first kind, `O(σ^n)` prefixes `p` and `O(σ^n)` suffixes `q`. In particular `Σ_p ρ^{-|p|}` and `Σ_q ρ^{-|q|}` are finite.

**2. A Markov chain.** Let `C` be maximal, `B` its adjacency matrix, and `r > 0` a vector with `Br = ρr`. The Markov chain on `C` that follows an edge from `x` to `y` with probability `r_y/(ρr_x)` gives a path `c` from `v` to `w` the probability `ρ^{-|c|}r_w/r_v`. Let `s_m` be its state at time `m`, and `X_m` the product of the first `m` labels. Then

    ρ^{-n} Σ_{g ∈ S(n)} u(hg) = o(1) + Σ ρ^{-|p|-|q|} (r_v/r_w) E_v[ u(h p̄ X_m q̄); s_m = w ],     m = n - |p| - |q|,     (1)

where the sum is over all maximal `C`, all `v, w ∈ C` and all `p, q` as in 1 with `|p| + |q| <= n`.

**3. Normalisation.** Let `d` be a common multiple of the periods of all maximal components. By (1) for `u = 1`, and dominated convergence, `ρ^{-n}|S(n)|` tends to a limit `α_i` when `n -> ∞` in the residue class `i` mod `d`; and `α_i >= 1`. So in (a) we may replace `|S(n)|^{-1}` by `α_i^{-1}ρ^{-n}` for `n ≡ i`. Hence it is enough to show that, for each `i`, the averages `(1/N) Σ_{n <= N, n ≡ i} ρ^{-n} Σ_{g ∈ S(n)} u(hg)` converge. By (1) and dominated convergence it is enough that for fixed `v, w, p, q` and every residue class, which we call `i` again, the averages

    (1/N) Σ_{m <= N, m ≡ i} E_v[ u(aX_m q̄); s_m = w ],        a = h p̄,                              (2)

converge.

**4. Cutting at the returns to `v`.** Start the chain at `v`, and let `0 = T_0 < T_1 < T_2 < ...` be the times `m` that are divisible by `d` and at which `s_m = v`. The pairs `(s_m, m mod d)` that can be reached from `(v, 0)` form a finite irreducible chain, so `τ = E T_1` is finite. The steps `ℓ_i = X_{T_{i-1}}^{-1}X_{T_i}` are independent with one law `κ`; let `Y_i = ℓ_1...ℓ_i`. Split the event `s_m = w` by the last time `T_i <= m` and by the path `e` that the chain follows from then on. Let `π(e)` be the probability of `e` for the chain that starts at `v`. Here `e` runs through the paths in `C` from `v` to `w` with `|e| ≡ i` mod `d` that are not at `v` at a time `0 < t <= |e|` divisible by `d`. By the Markov property, (2) is

    Σ_e π(e) · (1/N) E Σ_{j >= 0, T_j <= N - |e|} u(aY_j ē q̄).                                       (3)

`Σ_e π(e)` is the expected number of certain times before `T_1`, so it is at most `τ`, and the factor after `π(e)` is bounded. By dominated convergence it is enough to treat one `e`. The number of `j` with `T_j <= N - |e|` is at most `N + 1`, and divided by `N` it tends to `1/τ` almost surely, so also in `L¹`. So up to `o(1)` the factor is `(1/N) Σ_{j <= N/τ} E u(aY_j ē q̄)`, which converges by 0. This proves (a). ∎

**5. The loops generate a subgroup of finite index.** Let `Γ` be hyperbolic. Let `v` and `d` be as in 4, and let `Λ` be the group generated by the elements `c̄` for the loops `c` at `v` in `C` with `d` dividing `|c|`. It is the group generated by the support of `κ`.

*`Λ` has finite index in `Γ`.* First let `Γ` have a cyclic subgroup of finite index. All powers of a loop at `v` are paths of the graph, so their labels are geodesic words. So `Λ` contains an element of infinite order, and has finite index. Now let `Γ` have no such subgroup. By the proof of Lemma 4.6 in arXiv:1501.05082, which rests on a theorem of Arzhantseva and Lysenok, there is a finite set `B ⊂ Γ` such that every `g ∈ Γ` is `b c̄ b'` with `b, b' ∈ B` and a loop `c` at `v` in `C`. The length of `c` is a multiple of the period of `C`, and every large multiple of the period is the length of a loop at `v`. So one of finitely many loops can be added to `c` to make the length divisible by `d`. With a larger finite set `B` we get `Γ = BΛB`. So `Γ` is a finite union of cosets `(bΛb^{-1})bb'`, and by a theorem of B. H. Neumann one of the groups `bΛb^{-1}` has finite index.

**6. The limit.** Fix one automaton as in (M). Let `M` be the intersection of all conjugates of the groups `Λ` of step 5, for all vertices `v` of all maximal components. These are finitely many groups of finite index, so `M` is a normal subgroup of finite index. For `x ∈ Γ` let `F_x` be the limit in step 0 for `a = 1`, `y = x` and a random walk whose steps generate `M`. By Theorem A it does not depend on the law of the steps. We write `mean_G` for the only invariant mean of Theorem C for a group `G`. For `f_0 ∈ L^∞(X, μ)` put `φ(g) = ∫f_0 u(g) dμ`. Then

    ∫f_0 F_x dμ = mean_M(n -> φ(nx)).                                                                  (4)

*`F_x` depends only on `xM`.* Let `m ∈ M`. Then `xm = m'x` with `m' = xmx^{-1} ∈ M`, and `n -> φ(nm'x)` is a right translate of `n -> φ(nx)`. Both have the same mean.

*From `M` to `aΛa^{-1}`.* Let `G = aΛa^{-1}`, for one of the groups `Λ`; it contains `M`. *The limit in step 0 for `a`, `y` and the walk with loops at `v` is `[G:M]^{-1} Σ_{λ ∈ G/M} F_{λay}`.* This walk has steps that generate `G`. So the integral of the limit against `f_0` is `mean_G(ψ)` for `ψ(g) = φ(gay)`. By (4) we have to show, for all `ψ` in the algebra of Theorem C for `G`,

    mean_G(ψ) = [G:M]^{-1} Σ_{λ ∈ G/M} mean_M(n -> ψ(nλ)).

The right side is a mean. As before it does not depend on the choice of the representatives `λ`. It is left invariant: for `γ ∈ G` we have `ψ(γnλ) = ψ((γnγ^{-1})γλ)`; conjugation by `γ` is an automorphism of `M`, so it maps the algebra of Theorem C for `M` to itself, and it preserves `mean_M`, because this is the only invariant mean; and `λ -> γλ` permutes the cosets. By Theorem C it is `mean_G`.

*The coefficients.* By steps 2 to 4 the limit in (a) is a sum of limits as in step 0, with weights that depend only on the automaton. So it is `Σ_{x ∈ Γ/M} C_x(h) F_x` with numbers `C_x(h) >= 0` that do not depend on the actions and functions. To find them, let `k = 1`, let `Γ` act on `X = Γ/M` by translation, and let `f` be the indicator function of the point `M`. Then `u(hg)` is the indicator function of the point `hgM`, and `F_x` is that of `xM`. So `C_x(h)` is the value of the limit at `xM`. This is the asymptotic share of the `g` with `gM = h^{-1}xM`, that is, `c_y` with `y = h^{-1}x`. So the limit is `Σ_y c_y F_{hy}`. This proves (c).

For `k = 1`, `F_x` is the projection of `T^x f` to the `M`-invariant functions, by the mean ergodic theorem, and this is `T^x E(f | M)`, since `M` is normal. ∎

**7. Weak mixing.** A weakly mixing action of `Γ` is weakly mixing for `M`: if `V` is a subspace of finite dimension that is invariant under `M`, the sum of its finitely many translates is invariant under `Γ`. So under the hypothesis of (b), Theorem D for `M` gives `F_x = Π_j ∫S_j^x f_j dμ = Π_j ∫f_j dμ` for all `x`. Since `Σ_y c_y = 1`, (b) follows from (c). ∎
