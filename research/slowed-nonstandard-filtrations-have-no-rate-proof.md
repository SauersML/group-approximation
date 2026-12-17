---
rg: 2
id: slowed-nonstandard-filtrations-have-no-rate-proof
kind: route
title: "Vershik's distance of two classes bounds how far they can agree at points that are good at all scales"
target: slowed-nonstandard-filtrations-have-no-rate
requires: []
---

Notation and definitions are those of the claim. All statements about points hold up to null sets.

## 1. Vershik's criterion and the example

For a dyadic hierarchy `𝓖` on `Y`, a function `g` on `Y` with finitely many values and two `G_n`-classes `W, W'` let `d_n(W,W')` be the least fraction of `{w in W : g(w) != g(τw)}` over all bijections `τ: W -> W'` that carry `G_i`-classes to `G_i`-classes for all `i <= n`.

**(V)** *For every `g` the mean of `d_n([y],[y'])` over independent `y, y'` tends to 0.*

This is Vershik's criterion: an ergodic dyadic hierarchy is standard if and only if (V) holds. So the first part of the Theorem follows from the

**Proposition.** *If `𝓕` has a match of rate `f` with `𝓔`, then `𝓖` satisfies (V).*

For the example we need nothing from the criterion, since there (V) fails by a count.

**Example (Vershik 1970, there for two letters and the roots of unity of order `2^n` in place of `Λ_n`).** Let `Λ_n` be the elements of `Λ` supported in `[0,n)`, `Y = A^Λ`, and `G_n` the orbit relation of `Λ_n` under the shift. This is a dyadic hierarchy, and it is ergodic. Let `g(ω) = ω(0)`. The `g`-names of the classes of independent `ω, ω'` are independent uniform words of length `N = 2^n`. There are `2^(N-1)` bijections `τ`. For each of them the fraction of errors is at most `1/10` with probability at most `2^(H(1/10) N) 3^(N/10) 4^(-N)`, where `H` is the binary entropy. Since `1 + 0.47 + 0.16 - 2 < 0`, the probability of `d_n <= 1/10` tends to 0. The same holds for the diagonal action of `Λ` on `{0,1}^ℕ × A^Λ`, with `g(x,ω) = ω(0)`. This action is ergodic too, since the translation on `{0,1}^ℕ` is ergodic and the shift on `A^Λ` is mixing.

*`𝓕` is dyadic and ergodic.* From `u_k` to `u_k + 1` the first factor goes from `G_k` to `G_(k+1)`, and in all other steps the second factor goes up by one. Since `u_k - k -> ∞`, the union is `G_∞ × E_∞`, which is ergodic.

## 2. Proof of the Proposition

Let `θ` be the match, `E'_n = θ^(-1)(E_n)` and `v_k = f(u_k + 1)`. Then `v_k <= f(v_k) <= u_(k+1) < v_(k+1)`. For almost every `x` and all large `k`

    [x]_(F_(u_k + 1))  ⊂  [x]_(E'_(v_k))  ⊂  [x]_(F_(u_(k+1))).                              (1)

Let `g` and `δ > 0` be given. Let `Q` be the set of all `x` with (1) **for all** `k >= k_0`; choose `k_0` with `μ(Q) >= 1 - δ`. The *colour* `c(y)` is the isomorphism type of the class `[y]_(G_(k_0+1))` with the function `g` and with the relations `G_i`, `i <= k_0 + 1`, on it. There are finitely many colours. Put `c(y,e) = c(y)`.

*Distance.* For two `G_(k+1)`-classes `W, W'`, `k >= k_0`, we define `D_k(W,W')`. For `k = k_0` it is 0 if the colours are equal, and 1 otherwise. For `k > k_0` let `W_0, W_1` and `W'_0, W'_1` be the `G_k`-classes in them; `D_k(W,W')` is the smaller one of the means of `D_(k-1)` over the pairs `(W_0,W'_0), (W_1,W'_1)` and over the pairs `(W_0,W'_1), (W_1,W'_0)`. Clearly `d_(k+1) <= D_k`.

*Agreement.* The place of `z` in its `E'_v`-class is the word `θ(z)|v`, and `V(p)` is the point of the class `V` with the place `p`. For `E'_v`-classes `V, V'` let `a(V,V')` be the fraction of the places `p` for which `V(p)` and `V'(p)` are both in `Q` and have the same colour. If `V` is an `E'_(v_k)`-class that meets `Q`, `k >= k_0`, then by (1) it lies in one class of `F_(u_(k+1))`. So the `Y`-parts of its points lie in one `G_(k+1)`-class; call it `W(V)`.

**Claim.** *Let `k >= k_0`, and let `V, V'` be `E'_(v_k)`-classes that meet `Q`. Then `a(V,V') <= 1 - D_k(W(V), W(V'))`.*

For `k = k_0` the colour is constant on `V` and on `V'`. Let `k > k_0`. For each word `q` on `[v_(k-1), v_k)` let `V_q, V'_q` be the `E'_(v_(k-1))`-classes in `V, V'` that belong to `q`. Then `a(V,V')` is the mean of the `a(V_q,V'_q)`, and such a term is 0 unless both classes meet `Q`. If both do, `W(V_q)` is one of the halves `W_i` of `W = W(V)`, and `W(V'_q)` is one of the halves `W'_j` of `W' = W(V')`. Let `ρ(i,j)` be the fraction of these `q`. By induction

    a(V,V')  <=  Σ_(i,j) ρ(i,j) (1 - D_(k-1)(W_i, W'_j)).                                    (2)

*The rows and columns of `ρ` have sums at most `1/2`.* If `z` is in `V_q ∩ Q`, then by (1) for `k-1` and for `k`

    V_q  ⊂  [z]_(F_(u_k))  ⊂  [z]_(F_(u_k + 1))  ⊂  V.

So all these `V_q` lie in the union of those `F_(u_k + 1)`-classes that are contained in `V`. Each of these is `W` times a finite set, so exactly half of its points have their `Y`-part in `W_i`. Hence the `V_q` with `W(V_q) = W_i` have together at most half of the points of `V`. The same holds for `V'`.

So `ρ` is dominated by a nonnegative `2 × 2` matrix with all row and column sums `1/2`. This is a convex combination of the two matrices with `1/2` on one diagonal and 0 elsewhere. So the right side of (2) is at most `1 - D_k(W,W')`. This proves the Claim.

*The end.* Let `x, x'` be independent, `V, V'` their `E'_(v_k)`-classes and `y, y'` their `Y`-parts. If `p` is the place of `x`, then `x` and `V'(p)` both have the law `μ`. Given `p` they are independent with the same law, so by martingale convergence they have the same colour with probability tending to 1 for `k -> ∞`. So the mean of `a(V,V')` is at least `1 - 2δ - o(1)`. By the Claim the mean of `D_k([y],[y'])` is at most `2δ + o(1)`; if `V` or `V'` does not meet `Q`, then `a(V,V') = 0`, and there is nothing to show. So the mean of `d_(k+1)` is at most `2δ + o(1)`. Since `g` and `δ` were arbitrary, (V) holds. ∎

## 3. Actions

Let `𝓖` be the hierarchy of the diagonal action of `Λ` on `{0,1}^ℕ × A^Λ`. In `𝓕` we use the coordinates `u_0, u_1, ...` of a sequence `x` in `{0,1}^ℕ` for the first factor of `𝓖`, and the other ones, which are infinitely many, for the bits. Then `𝓕` lives on `{0,1}^ℕ × A^Λ`, and the class of `(x,ω)` for `F_n` consists of all

    (x + s, π(s) ω),      s in Λ_n,                                                         (3)

since `π(Λ_n) = Λ_(k+1)` for `u_k < n <= u_(k+1)`. The map `ψ(x,ω) = x` carries it bijectively onto the `E_n`-class of `x`.

So `T_γ` maps every class of `F_∞` to itself, `ψ T_γ = S_0,γ ψ`, and `T` is a free action whose orbits are the classes of `F_∞`. It preserves the measure, and it is ergodic, since `F_∞` is.

*Far from `S_0`.* Since `S_0` has the orbits of `E_∞`, there is by Borel and Cantelli a rate `h` such that for almost every `x` and all large `n`

    [x]_(E_n) ⊂ B(h(n)) x      and      B(n) x ⊂ [x]_(E_h(n)),                              (4)

where `B(n)` is the ball in `Γ` acting by `S_0`. By (3), (4) holds for `T`, `𝓕` and the same `h`, whatever the `u_k` are. An orbit equivalence `θ` of `T` and `S_0` with the bound `g` gives for almost every `z` and all large `n`

    θ[z]_(F_n)  ⊂  θ( B(h(n)) z )  ⊂  B(g(h(n))) θz  ⊂  [θz]_(E_f(n)),      f = h∘g∘h,

and the same for `θ^(-1)`. So `θ` is a match of rate `f`. Take the `u_k` for this `f`. By the Proposition and the Example there is no such `θ`.

*Entropy.* Let `S_0` have entropy 0. Let `P` be the partition according to `x|j` and `ω` on `Λ_j`. Let `n = u_(k+1)` with `k + 1 >= j`. By (3) the names of the points in a class of `F_n` depend only on `x` and on `ω` on `Λ_(k+1)`, and this has `4^(2^(k+1))` values. So for a finite `B ⊂ Γ` for which all but a fraction `ε` of `Bz` is covered by whole classes of `F_n`, in the mean over `z`, the names of `P` on `B` have, given `x`, at most the entropy `(2^(-n) 2^(k+2) + ε 2^(j+1)) |B|`. By amenability `ε` can be made as small as we like, for fixed `n` and `j`. As `u_(k+1) - k -> ∞`, the entropy of `T` relative to `S_0` is 0. ∎
