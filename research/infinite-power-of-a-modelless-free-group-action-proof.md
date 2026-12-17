---
rg: 2
id: infinite-power-of-a-modelless-free-group-action-proof
kind: route
title: Record, for every N, the list of those coordinates whose label is at most N; the laws of these lists are forced
target: infinite-power-of-a-modelless-free-group-action
requires: []
---
`G` is a free group with a basis that contains `a` and `b`; the rank may be infinite. `A = ⟨a⟩`, and `H = ⟨a, bab^{-1}⟩`, a free group of rank 2. For a function `h` and `g ∈ G` let `(gh)(x) = h(g^{-1}x)`.

## 1. The action

**Fibres.** Let `V = [0,1]^{G/A}` with the product `λ` of Lebesgue measures, and `(g·y)(c) = y(g^{-1}c)`. Since `a` fixes the coset `A`, `(a·y)(A) = y(A)`.

**Labels.** Let `p_n = 2^{-n}` and `α_n = 2^{-4n³}` for `n ≥ 1`. Let `X = {1,2,3,...} × V` with the measure `μ = p × λ`. We call `n` the *label* of `(n,y)`.

**Links.** If `y(A) ∈ [0, α_n)`, let `θ(n,y) = (n+1, y')`, where `y'(A) = 1/2 + 2y(A)` and `y'(c) = y(c)` for the other cosets. This is a bijection from a subset of `{n} × V` onto the set of the points `(n+1, y')` with `y'(A) ∈ [1/2, 1/2 + 2α_n)`. It preserves `μ`, because `p_n = 2p_{n+1}`. Let `θ` be its inverse on the second set, for every `n`, and the identity at all other points. Since `2α_n ≤ 1/8`, these sets are disjoint, and `θ` is an involution of `X` that preserves `μ`.

**The action.** `T^b(n,y) = b·θ(n,y)`, where `g·(n,y) = (n, g·y)`, and `T^g = g·` for the other elements `g` of the basis.

**(a) `H` keeps the labels.** `θ` changes only the coordinate at `A`, by a rule that depends only on `n` and on this coordinate. So `θ` commutes with `a`. Hence `T^{bab^{-1}} = bθaθ^{-1}b^{-1} = bab^{-1}`, and `T^h = h·` for all `h ∈ H`.

**(b) How `b` changes the labels.** The label of `T^b(n,y)` is the label of `θ(n,y)`, and it depends on `n` and `y(A)`. The label of `T^{b^{-1}}(n,y)` is the label of `θ(n, b^{-1}·y)`, and it depends on `n` and `y(bA)`. In both cases, for random `y`, the label `n` becomes `n'` with probability `t(n,n')`, where

`t(n,n+1) = α_n,  t(n+1,n) = 2α_n,  t(n,n) ≥ 1/2,  p_n t(n,n') = p_{n'} t(n',n)`,

and all other `t(n,n')` are 0. The other elements of the basis do not change labels.

**(c) The gap.** *There is a `c > 0` such that for all `r ≥ 1` and all `f ∈ L²(V^r)` with `∫f = 0`*

`c ||f||² ≤ ||af − f||² + ||bab^{-1}f − f||²`.

*Proof.* `V^r = ([0,1]^r)^{G/A}`. So the functions with integral 0 are the orthogonal sum of the spaces `K_E = L²_0([0,1]^r)^{⊗E}` over the finite nonempty sets `E ⊂ G/A`, and `h ∈ H` maps `K_E` to `K_{hE}`. The sum over the orbit of `E` is induced from the stabilizer `H_E`. A subgroup of finite index of `H_E` fixes a coset `gA`, so it is contained in the cyclic group `gAg^{-1}`. Hence `H_E` is amenable, and the induced representation is weakly contained in a multiple of `ℓ²(H)`. By Kesten's theorem, `ℓ²(H)` satisfies the inequality with some `c > 0`. ∎

**(d) `X` is essentially free and weakly mixing.** An element `g ≠ 1` of `G` moves infinitely many cosets. Let `T^gx = x` for a set of `x = (n,y)` of positive measure. If we write `g` as a word, then `T^gx` differs from `(n', g·y)` only by the label and by a change of at most as many coordinates as the word has letters `b^{±1}`, at cosets from a finite set that depends only on `g`. So `y(g^{-1}c) = y(c)` for infinitely many `c` with `g^{-1}c ≠ c`, and this has probability 0. Now let `B ⊂ X × X` be invariant. By (c) with `r = 2`, `H` acts ergodically on each `{(n,n')} × V²`. So `B` is given by a set of pairs of labels. By (b) `b` moves each pair with positive probability to each pair in which one of the labels is changed by 1. So `B` is null or conull.

**(e) `X` has no uniquely ergodic model.** Let `A_n = {n} × V`. By (b), `μ(T^{b^{±1}}A_n Δ A_n) ≤ 2(α_n + 2α_{n−1})μ(A_n)` (with `α_0 = 0`), and the other elements of the basis preserve `A_n`. So the sets `A_n` are asymptotically invariant. By (a) and (c), for `h ∈ L^∞(X)`,

`c E_{A_n}(|h − E_{A_n}(h)|²) ≤ Σ_{s ∈ {a, bab^{-1}}} E_{A_n}(|sh − h|²)`.

Let `(Y,ν)` be a uniquely ergodic model of a factor of `X`, and `f` a continuous function on `Y`, which we also regard as a function on `X`. Every limit of the means `E_{A_n}` along an ultrafilter is invariant, so on `C(Y)` it is given by an invariant probability measure, and this is `ν`. So the means of `f`, `|f|²` and `|sf − f|²` over `A_n` tend to their integrals. If `∫f dν = 0`, the inequality above becomes `c||f||² ≤ ||af − f||² + ||bab^{-1}f − f||²`, and by density this holds for all `f ∈ L²(Y,ν)` with integral 0. (This is Lemma 2 of the page `jewett-krieger-fails-for-free-groups-proof`.) For `X` this is false: the functions `1_{A_n} − p_n` are not 0 and are invariant under `H`. ∎

## 2. The lists

We now consider `X^ℕ` with the measure `μ^ℕ` and the diagonal action. Let `X_{≤N}` be the set of points of `X` with label at most `N`, and `μ_N` the normalized restriction of `μ`. For almost every `x = (x_1, x_2, ...) ∈ X^ℕ` infinitely many `x_i` lie in `X_{≤N}`. Let

`ζ_N(x) ∈ (X_{≤N})^ℕ`  be the list of these `x_i`, in their order,

and `ζ_{N,r}(x)` its first `r` entries. The position `i` is not recorded. The law of `ζ_{N,r}` is `μ_N^r`. We use two facts.

**(f)** By (a), `ζ_{N,r}(T^hx) = h·ζ_{N,r}(x)` for `h ∈ H`.

**(g)** Let `|g|` be the number of letters `b^{±1}` in the reduced word `g`, and `N ≥ M + |g|`. If `T^gx_i` has a label `≤ M`, then `x_i` has a label `≤ N`. So `ζ_M(T^gx)` is the list of those `T^gz` with label `≤ M`, where `z` runs through the list `ζ_N(x)`.

For `F ∈ L^∞((X_{≤M})^r)`, `g ∈ G`, `N ≥ M + |g|` and `R ≥ 1`, let `F^{g,N,R}(z_1,...,z_R)` be the value of `F` at the first `r` of those points `T^gz_1, ..., T^gz_R` which have a label `≤ M`. If there are fewer than `r` such points, the value is 0; let `B^{g,M,r,N,R}` be the indicator function of this event. By (g)

`F(ζ_{M,r}(T^gx)) = F^{g,N,R}(ζ_{N,R}(x))`  unless  `B^{g,M,r,N,R}(ζ_{N,R}(x)) = 1`,  (1)

and `∫ B^{g,M,r,N,R} dμ_N^R → 0` for `R → ∞`, by the law of large numbers.

## 3. The model

For a word `l ∈ {1,...,N}^r` let `1_l` be the indicator function of the set of those `z ∈ (X_{≤N})^r` which have the labels `l`. For `F ∈ L^∞((X_{≤N})^r)` let `F̄(l)` be the mean of `F` over this set.

**Lemma 1.** `F − Σ_l F̄(l)1_l` *is in the norm closure of the linear span of the functions* `sh − h`, *where* `s ∈ H` *and* `h ∈ L^∞((X_{≤N})^r)`.

*Proof.* There are finitely many `l`, so it is enough to show this for `f ∈ L^∞(V^r)` with `∫f = 0` and the action of `H` on `V^r`. If it is false, then by the Hahn–Banach theorem there is a bounded real functional on `L^∞(V^r)` that is invariant under `H` and not 0 at `f` (we may take `f` real). Its positive and negative parts are invariant, so they are multiples of invariant means. By (c) the action of `H` on `V^r` has spectral gap, so the integral is the only invariant mean (J. Rosenblatt 1981, K. Schmidt 1981). This contradicts `∫f = 0`. ∎

**The algebra.** We choose countable sets `𝒜_{N,r} ⊂ L^∞((X_{≤N})^r)`, for all `N, r ≥ 1`, such that

1. `𝒜_{N,r}` is an algebra over `ℚ(i)`, closed under complex conjugation and under `H`. It contains the functions `1_l`, the indicator functions of all events which are given by the labels of `z_j`, `T^bz_j` and `T^{b^{-1}}z_j` for `j ≤ r`, and a countable family that generates the Borel sets;
2. for `F ∈ 𝒜_{N,r}` and `ε > 0` there are finitely many `h_j ∈ 𝒜_{N,r}` and `s_j ∈ H` with `||F − Σ_l F̄(l)1_l − Σ_j (s_jh_j − h_j)||_∞ ≤ ε`;
3. for `F ∈ 𝒜_{M,r}` the functions `F^{g,N,R}` and `B^{g,M,r,N,R}` are in `𝒜_{N,R}`.

This is possible: start with countable sets as in 1, add for each function the countably many functions that 2 and 3 ask for (2 by Lemma 1), generate algebras again, and repeat this infinitely often.

Let `ℬ` be the C*-algebra in `L^∞(X^ℕ)` that is generated by the functions `F ∘ ζ_{N,r} ∘ T^g` with `F ∈ 𝒜_{N,r}` and `g ∈ G`. It is separable and invariant under `G`. It generates the measurable sets of `X^ℕ`, because the `i`-th entry of `ζ_N(x)` is `x_i` as soon as `N` is at least as large as the labels of `x_1, ..., x_i`. So the spectrum `Y` of `ℬ` is a compact metrizable space with a continuous action of `G`, and with the measure `ν` given by the integral it is isomorphic to `X^ℕ`. The invariant probability measures on `Y` are the invariant states of `ℬ`. So we have to show the following.

**Proposition.** *The integral is the only state of `ℬ` that is invariant under `G`.*

## 4. Proof of the proposition

Let `ω` be an invariant state of `ℬ`. An inequality between two functions of `ℬ` that holds almost everywhere on `X^ℕ` is preserved by `ω`.

**Step 1: given the labels, the fibres have the right law.** Let `ϑ_{N,r}(l) = ω(1_l ∘ ζ_{N,r})`, a probability on `{1,...,N}^r`. By (f), `ω((sh) ∘ ζ_{N,r}) = ω(h ∘ ζ_{N,r})` for `s ∈ H` and `h ∈ 𝒜_{N,r}`. So property 2 gives

`ω(F ∘ ζ_{N,r}) = Σ_l ϑ_{N,r}(l) F̄(l)`  for all `F ∈ 𝒜_{N,r}`.  (2)

In other words: under `ω` the entries of the list have labels with the law `ϑ_{N,r}`, and given the labels, the points of `V` are independent with the law `λ`.

**Step 2: an almost detailed balance for the labels.** Let `w_N(l)` be the measure of the set with the labels `l` for `μ_N^r`, and `t(l,l') = Π_j t(l_j,l'_j)`. By (b), `w_N(l)t(l,l') = w_N(l')t(l',l)`. *For all* `l, l' ∈ {1,...,N}^r`

`|ϑ_{N,r}(l)t(l,l') − ϑ_{N,r}(l')t(l',l)| ≤ 2rα_N`.  (3)

*Proof.* Let `f(x) = 1` if the entries of `ζ_{N,r}(x)` have the labels `l` and their images under `T^b` have the labels `l'`; otherwise `f(x) = 0`. Let `f'(x) = 1` if the entries of `ζ_{N,r}(T^bx)` have the labels `l'` and their images under `T^{b^{-1}}` have the labels `l`; otherwise `f'(x) = 0`. By (2), (b) and the invariance of `ω`, `ω(f) = ϑ_{N,r}(l)t(l,l')` and `ω(f') = ϑ_{N,r}(l')t(l',l)`.

Let `e(x) = 1` if `T^b` changes the label of one of the entries of `ζ_{N,r}(x)` from `N` to `N+1`, and `e'(x) = 1` if `T^{b^{-1}}` does this; otherwise the values are 0. By (2), `ω(e) ≤ rα_N` and `ω(e' ∘ T^b) = ω(e') ≤ rα_N`. So it is enough to show `|f − f'| ≤ e + e' ∘ T^b` almost everywhere.

Let `f(x) = 1` and `f'(x) = 0`. Let `i_1 < ... < i_r` be the positions in `x` of the entries of `ζ_{N,r}(x)`. The points `T^bx_{i_j}` have the labels `l'_j ≤ N`. If these were the first `r` entries of `ζ_N(T^bx)`, then `f'(x) = 1`. So there is a position `i < i_r`, different from all `i_j`, for which `T^bx_i` has a label `≤ N`. Let `i` be the smallest one. It is not among the `i_j`, so the label of `x_i` is larger than `N`. Hence `T^b` changes the label of `x_i` from `N+1` to `N`. Before the position `i` the list `ζ_N(T^bx)` has only entries with positions among `i_1, ..., i_{r−1}`. So `T^bx_i` is one of its first `r` entries, and `e'(T^bx) = 1`.

If `f(x) = 0` and `f'(x) = 1`, the same argument with `T^bx` in place of `x` and `b^{-1}` in place of `b` gives `e(x) = 1`. ∎

**Step 3: the labels have almost the right law.** *Let `r = N`. Then* `Σ_l |ϑ_{N,N}(l) − w_N(l)| ≤ η_N` *with* `η_N → 0`.

*Proof.* Let `N ≥ 2` and `u = ϑ_{N,N}/w_N`. Let `l'` arise from `l` by changing one label from `n` to `n+1`, where `n ≤ N−1`. By (3), `|u(l) − u(l')| ≤ 2Nα_N / (w_N(l)t(l,l'))`. Here `w_N(l) ≥ 2^{−N²}` and `t(l,l') ≥ 2^{−N}α_n ≥ 2^{−N}α_{N−1}`. Any two words are connected by at most `N²` such changes. So any two values of `u` differ by at most

`η_N = 2N³ 2^{N²+N} α_N/α_{N−1} = 2N³ 2^{N²+N} 2^{−(12N²−12N+4)}`,

and this tends to 0. The mean of `u` with respect to `w_N` is 1, so `|u − 1| ≤ η_N`. ∎

**Step 4: the lists have exactly the right law.** *For all `M, r` and `F ∈ 𝒜_{M,r}` we have* `ω(F ∘ ζ_{M,r}) = ∫F dμ_M^r`.

*Proof.* Let `N ≥ M`. We use (1) with `g = 1` and `R = N`. Let `F' = F^{1,N,N}` and `B = B^{1,M,r,N,N}`. Then `|F ∘ ζ_{M,r} − F' ∘ ζ_{N,N}| ≤ ||F||_∞ B ∘ ζ_{N,N}`. By (2) and Step 3 the values of `ω` and of the integral at `F' ∘ ζ_{N,N}` differ by at most `||F||_∞ η_N`, and `ω(B ∘ ζ_{N,N}) ≤ ∫B dμ_N^N + η_N`. So

`|ω(F ∘ ζ_{M,r}) − ∫F dμ_M^r| ≤ ||F||_∞ (2η_N + 2∫B dμ_N^N)`.

The last integral is the probability that among `N` independent points with the law `μ_N` fewer than `r` have a label `≤ M`. Each of them has such a label with probability at least `1/2`. So the right side tends to 0 for `N → ∞`. ∎

**Step 5: all joint laws.** Let `Φ = Π_{j ≤ k} F_j ∘ ζ_{M_j,r_j} ∘ T^{g_j}` with `F_j ∈ 𝒜_{M_j,r_j}` and `||F_j||_∞ ≤ 1`. Let `N ≥ M_j + |g_j|` for all `j`. For every `R`, by (1), `Φ` differs from `F' ∘ ζ_{N,R}`, where `F' = Π_j F_j^{g_j,N,R} ∈ 𝒜_{N,R}`, by at most `Σ_j B_j ∘ ζ_{N,R}`, where `B_j = B^{g_j,M_j,r_j,N,R}`. By Step 4, `ω` and the integral agree at `F' ∘ ζ_{N,R}` and at `B_j ∘ ζ_{N,R}`. So `|ω(Φ) − ∫Φ dμ^ℕ| ≤ 2Σ_j ∫B_j dμ_N^R`, and this tends to 0 for `R → ∞`. The linear combinations of the functions `Φ` are dense in `ℬ`. So `ω` is the integral. ∎

This proves the proposition, and with it the theorem. ∎

## 5. Where the infinite power is used

In `X` an invariant mean can sit at "label infinity": it is a limit of the normalized measures on `A_n`. This is why `X` has no model. In `X^ℕ` such a mean can send any finite number of coordinates to infinity, and even more and more of them. But the lists do not contain these coordinates, and they do not record that something is missing. The only way in which a list `ζ_N` could notice it is an entry that comes from the label `N+1` or goes there. This happens at the rate `α_N`, and `α_N` is much smaller than the rates `α_n`, `n < N`, at which the labels in the list are mixed. That is Step 3.
