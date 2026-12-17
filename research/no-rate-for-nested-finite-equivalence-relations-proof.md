---
rg: 2
id: no-rate-for-nested-finite-equivalence-relations-proof
kind: route
title: "Pointers written in the next block, and counting agreement only at points that are good at all scales"
target: no-rate-for-nested-finite-equivalence-relations
requires: []
---

Notation and definitions are those of the claim. All statements about points hold up to null sets. `y[a,b)` is the word `y_a ... y_(b-1)`, and `y|n = y[0,n)`. The numbers of sections and formulas are shared with `uniqueness-theorems-without-a-rate-proof`; Sections 1 and 4 are there.

## 2. The hierarchy of Theorem B

Let `f` be a rate. Put `a_1 = 1` and for `t >= 1`

    u_t = f(a_t + t),      a_(t+1) = f(u_t).      So  a_t + t <= u_t <= a_(t+1)  and  u_t < u_(t+1).

Divide `{1, 2, 3, ...}` into consecutive intervals `I_1, I_2, ...` with `|I_i| = 2^(i+1)`, and fix bijections `{0,1}^(i+1) -> I_i`. Let `N_i = a_t` for `t = min I_i`. The *block* `i` is the set of coordinates `[N_i, N_(i+1))`; the coordinate 0 lies in no block, since `N_1 = 1`. For `y` in `{0,1}^ℕ` let

    L_i(y) = y[N_i, N_i + i)      the *type* of level i,        t_i(y) in I_i  the image of L_(i+1)(y)      the *pointer*.

`x = ψ(y)` arises from `y` when in each block `i` the windows `[N_i, N_i + i)` and `[a_t, a_t + i)`, `t = t_i(y)`, are exchanged. The coordinate 0 is not changed. (Nothing happens if `t = min I_i`. Since `i <= t` for `t` in `I_i`, the windows are disjoint otherwise and lie in the block.) So

**(2.1)** `L_i(y) = x[a_t, a_t + i)` with `t = t_i(y)`.

If the coordinates of `y` from `N_i` on are given, then so are all pointers `t_j`, `j >= i - 1`; and `y|N_i -> x|N_i` is a bijection of `{0,1}^(N_i)`, since the blocks `i-1, i-2, ...` of `y` can be recovered one after the other. So `ψ` preserves the measure and maps each `E_∞`-class bijectively onto an `E_∞`-class. Let `y F_n y'` if `y E_∞ y'` and `ψ(y) E_n ψ(y')`. This is a dyadic hierarchy, `F_∞ = E_∞` is ergodic, and `F_(N_i) = E_(N_i)`. On a class of `F_n` the word `x|n` takes each value in `{0,1}^n` exactly once.

**(2.2)** *Let `s` be in `I_i` and `t_i(y) >= s`. Then `L_i` is constant on `[y]_(F_(a_s))`.* `F_(a_s)` is contained in `E_(N_(i+1))`, so `t_i` is constant there. By (2.1) `L_i` is read from coordinates `x_m` with `m >= a_s`.

**(2.3)** *Let `t = t_i(y)`. Then on `[y]_(F_n)` with `n = a_t + t` each value of `L_i` is taken at exactly the fraction `2^(-i)` of the points.* As before `t_i` is constant there, and by (2.1) `L_i` is a window of `i <= t` letters of the word `x|n`.

## 3. No match of rate `f`

Suppose that `𝓕` and `𝓔` have a match of rate `f`. Carry `𝓔` over to the space of `𝓕`. So there is a second hierarchy `𝓔'` on `Y = {0,1}^ℕ`, isomorphic to the standard one, with `E'_∞ = F_∞`; the measure `μ` is the same, since a match preserves the measure. We remove an invariant set of measure 0, so that the match maps whole classes of `F_∞` bijectively onto whole classes. For almost every `y`, for all large `t`,

    [y]_(F_n)  ⊂  [y]_(E'_(u_t))  ⊂  [y]_(F_(a_(t+1))),       n = a_t + t.                    (3.1)

Let `G` be the set of all `y` for which (3.1) holds **for all** `t >= t_0`. Choose `t_0` with `μ(G) >= 15/16`, then `i_0 >= 2` with `min I_(i_0) > t_0`. The *colour* of `y` is `L_(i_0)(y)`. For `i >= i_0` let `v_i = u_s`, `s = min I_i - 1`. By (3.1) an `E'_(v_i)`-class `V` that meets `G` lies in one class of `F_(N_i) = E_(N_i)`. So `L_i` is constant on `V`; the value is the *type* of `V`.

The points of an `E'_u`-class `V` are numbered by the words `p` in `{0,1}^u`: `V(p)` is the point whose first `u` coordinates with respect to `𝓔'` are `p`. For two such classes let `a(V,V')` be the fraction of those `p` for which `V(p)` and `V'(p)` are both in `G` and have the same colour. Let `s_i` be the sum of `2^(-l)` over `i_0 <= l < i`. So `s_i < 1/2`.

**Lemma.** *Let `i >= i_0`, and let `V, V'` be `E'_(v_i)`-classes that meet `G` and have different types. Then `a(V,V') <= s_i`.*

*Proof.* For `i = i_0` no colours agree. Let the claim be true for `i`, and let `V, V'` be classes for `v_(i+1)`. Let `t < t'` in `I_i` be the values of the pointer `t_i` on `V` and on `V'`. Then `v_i < u_t < v_(i+1)`. Cut `V` and `V'` into `E'_(u_t)`-classes. It is enough to show `a(W,W') <= s_i + 2^(-i)` for two of these at the same place, `W ⊂ V` and `W' ⊂ V'`. We may assume that both meet `G`.

By (3.1) `W'` lies in one class of `F_(a_(t+1))`, and `t' >= t + 1`. So by (2.2) `L_i` has one value `l'` on `W'`. If `y` is in `W ∩ G`, then by (3.1) `[y]_(F_n) ⊂ W` for `n = a_t + t`, and by (2.3) `L_i = l'` at the fraction `2^(-i)` of this class. So at most `2^(-i) |W|` points of `W ∩ G` have `L_i = l'`. Let `p` be any other place that counts for `a(W,W')`. Then `L_i(W(p)) != l' = L_i(W'(p))`. So the `E'_(v_i)`-classes of `W(p)` and `W'(p)` meet `G` and have different types. By the claim for `i` such `p` make up at most the fraction `s_i`. ∎

*The end.* The coordinates of `𝓔'` generate. So for all large `i` there is a map `w` from `{0,1}^(v_i)` to the colours such that the colour of `y` is `w(first v_i coordinates of y)` outside a set of measure `1/16`. Let `V, V'` be independent random `E'_(v_i)`-classes and `p` a random place. Then `V(p)` and `V'(p)` both have the law `μ`. With probability at least `1 - 4/16` both are in `G` and have the colour `w(p)`. So the mean of `a(V,V')` is at least `3/4`. On the other hand `V` has the type `l` with probability at most `μ(L_i = l) = 2^(-i)`. So with probability at least `1 - 2^(-i)` the classes do not have the same type, and then `a(V,V') < 1/2`, by the Lemma, or 0 if one of them does not meet `G`. The mean is at most `1/2 + 2^(-i)`. For `i >= 3` this is a contradiction. ∎

**Continuum many.** Write `𝓕^g` and `a^g_t` for the hierarchy and the numbers that belong to a rate `g`. For `m` in `ℕ` let `τ(m)` be the first number `>= m` of the form `min I_i`. As `a^g_t >= t`, we have `F^g_n ⊂ E_N` and `E_n ⊂ F^g_N` for `N = a^g_(τ(n))`. So the identity is a match of `𝓕^g` and `𝓔` of rate `z_g(n) = a^g_(τ(n))`. Let `f` be a rate, and `Φ(g) = f∘z_g∘f`. If `𝓕^g` and `𝓕^(g')` are matched at rate `f`, then `𝓕^(g')` and `𝓔` are matched at rate `Φ(g)`. By Theorem B this is impossible if `Φ(g) <=* g'`. The operator `Φ` is monotone, and `Φ(g)(n)` depends only on the values of `g` at numbers up to `z_g(f(n))`.

Let `G_0(n) = n` and `G_(k+1) = max(Φ(G_k), G_k)`. Let `n_0 = 0`, and choose `n_1 < n_2 < ...` such that `z_(G_k)(f(n)) < n_(m+1)` for all `n < n_m` and `k <= 2m + 2`. For `r` in `[0,1]` let `g_r(n) = G_k(n)` with `k = ⌊(1+r)m⌋`, for `n_(m-1) <= n < n_m`. Let `r < r'`, `m` large and `n_(m-1) <= n < n_m`. On `[0, n_(m+1))` we have `g_r <= G_k` with `k = ⌊(1+r)(m+1)⌋`. By induction on `s` this gives `a^(g_r)_s <= a^(G_k)_s` for all `s` up to `τ(f(n))`, since all arguments of `g_r` that occur are at most `z_(G_k)(f(n)) < n_(m+1)`. So `Φ(g_r)(n) <= Φ(G_k)(n) <= G_(k+1)(n) <= g_(r')(n)`, since `k + 1 <= ⌊(1+r')m⌋` for large `m`. So the `𝓕^(g_r)` are not matched at rate `f` for any two different `r`. ∎

**Other numbers of types.** Let the types of level `i` be words of length `b_i`, `m_i = 2^(b_i)`, `|I_i| = m_(i+1)`, with `a_t + max(t, b_i)` in place of `a_t + t`. If `Σ 1/m_i < ∞`, the proof above works, with `s_i` the sum of `1/m_l`. *If `Σ 1/m_i = ∞`, then `ψ` is injective almost everywhere*, so it maps `F_n` to `E_n` for all `n`. In fact let `y, y'` be independent under the condition `ψ(y) = ψ(y') = x`. The coordinates of `y` and `y'` from `N_j` on are independent of `x|N_j`. If `L_(i+1)(y) != L_(i+1)(y')`, then `L_i(y)` and `L_i(y')` are read from disjoint windows of `x`, and are equal with probability `1/m_i`, independently of everything above. So `L_i(y) != L_i(y')` has at most the probability `Π (1 - 1/m_l)`, `i <= l < j`, for every `j`, hence 0. If all types are equal, `y = y'`.

## 5. From hierarchies to actions

Let `S_0` be a free ergodic action of `Γ` with entropy 0 on `{0,1}^ℕ` with the orbit relation `E_∞`. (There is a free ergodic action with entropy 0, by Theorem 6.1 of T. Downarowicz, D. Huczek and G. Zhang, [arXiv:1502.02413](https://arxiv.org/abs/1502.02413), and the variational principle; by Ornstein and Weiss we may carry it over to the orbits of `E_∞`.) By Borel and Cantelli there is a rate `k` such that for almost every `x`, for all large `n`,

    [x]_(E_n) ⊂ B(k(n)) x      and      B(n) x ⊂ [x]_(E_k(n)).                    (5.1)

Let `ψ` and `𝓕` be as in Theorem B for some rate, and let `T_γ y` be the point of `[y]_(E_∞)` with `ψ(T_γ y) = S_0,γ ψ(y)`. This is the lift of `S_0` as in the lifting lemma of `no-quantitative-ornstein-weiss-theorem`. It is a free action with the orbit relation `F_∞ = E_∞`, so it is ergodic. It preserves the measure, since `T_γ` is a measurable bijection with its graph in `E_∞`, and `E_∞` preserves `μ`. By the definition of `F_n`, (5.1) holds for `T`, `𝓕` and the same `k`. Let `θ` be an orbit equivalence of `T` and `S_0`,

    θ(T_γ y) = S_0,α(γ,y) θ(y),      θ^(-1)(S_0,γ x) = T_β(γ,x) θ^(-1)(x),

that satisfies the bound with `g`. For almost every `y` and all large `n`

    θ[y]_(F_n) ⊂ θ( B(k(n)) y ) ⊂ B(g(k(n))) θy ⊂ [θy]_(E_f(n)),      f = k∘g∘k,

and the same for `θ^(-1)`. So `θ` is a match of rate `f`, and `f` depends only on `g` and `S_0`. With `𝓕` from Theorem B for this `f` there is no such `θ`. 

*Every `S`.* Let `S` be a free ergodic action of a group `Λ`. If it is not orbit equivalent to `S_0`, take `T = S_0`. Otherwise an orbit equivalence of `S` and `S_0` satisfies the bound with some rate `h`, for the word lengths of `Λ` and `Γ`; it is chosen before `T`. If `T` and `S` satisfy it with `g`, then `T` and `S_0` satisfy it with `max(h∘g, g∘h)`. So take the `T` that belongs to this rate.

*Continuum many.* If `T^r` and `T^(r')` belong to `𝓕^r` and `𝓕^(r')`, an orbit equivalence with the bound `g` gives a match of these at rate `k∘g∘k`.

*Integrals.* Let `φ -> ∞`; we may take `φ` nondecreasing, since `inf over s >= t of φ(s)` still tends to infinity. Let `μ(|α(s, .)| > t) <= A/φ(t/C)` for all generators `s`, which is weaker than `φ`-integrability. A product of at most `n` generators gives

    μ( |α(γ, .)| > nR for some |γ| <= n )  <=  |B(n)| |Σ| A/φ(R/C).

Choose `R_n` with `φ(R_n/n) >= 2^n |B(n)| |Σ|`. For `n >= C` the right side for `R_n` is at most `A 2^(-n)`. So for almost every `x` and all large `n` all `|α(γ,x)|`, `|γ| <= n`, are at most `n R_n`; we may take a rate that is larger. For `β` use `Λ` in place of `Γ`. The rate depends only on `φ`, `Γ` and `Λ`.

*Entropy 0.* Let `P` be the partition of `Y` according to `y|N_j`, let `i >= j`, and let `𝒜` be the `σ`-algebra of the factor `ψ: T -> S_0`. The partition of an orbit into the classes of `F_(N_i)` is given by `x = ψ(y)`. On such a class `y|N_i` depends only on `x` and on `L_i(y)`, which is constant there and has `2^i` values. Let `B` be a finite subset of `Γ`. The number of classes that meet `By` is at most `2^(-N_i) |B|` plus the number of `b` in `B` for which the class of `T_b y` is not contained in `By`. For right choices of `B` the mean of the last number is at most `δ|B|`, with `δ` as small as we like, since the class of a random point is contained in a fixed ball around it with probability close to 1. So the names of `P` on `B` have, given `𝒜`, entropy at most `(2^(-N_i) + δ) i |B|`. This holds for all `δ > 0` and all `i >= j`. So `T` has entropy 0 relative to its factor `S_0`, and `S_0` has entropy 0. Hence `T` has entropy 0. ∎
