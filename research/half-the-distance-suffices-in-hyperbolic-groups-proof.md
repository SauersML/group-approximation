---
rg: 2
id: half-the-distance-suffices-in-hyperbolic-groups-proof
kind: route
title: "Paint layer by layer; in each layer avoid with the local lemma that too many places in a class still show a given pattern, and that a pair that is still alike stays alike in its decisive layer; count the earlier neighbours of a place with thin triangles; for lamplighter groups count the settings of the lamps in a street"
target: half-the-distance-suffices-in-hyperbolic-groups
requires: []
---

`d(u,w) = |u^{-1}w|`. We write `b = β(R)`. Logarithms have base 2.

## 1. Set-up for Theorem 2

`G` has exponential growth, so `b` grows exponentially with `R`. Let `D_R` be the largest `D ≤ C_0b` with `N(D,R) ≤ 2^{(1-ε)b}`. We want a painting such that for all `R ≥ R_0` any two different places at distance at most `D_R` have different views of radius `R`. The *layer* `L_m` is the set of all places `v` with `ℓ(v) = m`. We choose

`θ = ε/16`,   `κ = εb/(4(2R+1))`,   `λ = κ/8`.

So `κ` and `λ` are of the order `b/R`, which is much more than `R log b`, for large `R`.

**Pairs.** A *pair* for `R` is an ordered pair `(w,u)` of different places with `d(w,u) ≤ D_R` and `ℓ(u) ≤ ℓ(w)`. Every set of two places at distance at most `D_R` gives a pair. For `t ∈ B(R)` we compare the colours of `wt` and `ut`. The comparison is made *in the layer* `max(ℓ(wt), ℓ(ut))`, that is, when both colours are known. This layer is `ℓ(w) + j` with `-R ≤ j ≤ R`. Let `n_j(w,u)` be the number of comparisons in the layer `ℓ(w)+j`; the sum of the `n_j` is `b`. The *decisive* index `j* = j*(w,u)` is the largest `j` with `n_j ≥ κ`. After it there are fewer than `(2R+1)κ = εb/4` comparisons. So if `T(w,u)` is the set of all `t` that are compared in layers before `ℓ(w)+j*`, then

(1)   `|T(w,u)| + n_{j*} ≥ (1 - ε/4)b`,   `n_{j*} ≥ κ`.

The pair is *alive* if `c(wt) = c(ut)` for all `t ∈ T(w,u)`. We will arrange that an alive pair is told apart in the layer `ℓ(w) + j*`. A pair is *near* if `d(w,u) ≤ 2R`, otherwise *far*. For a far pair the `2b` places `wt`, `ut` are different.

**Classes.** Let `p` be a place. We look at the pairs `(p,q)`, where `p` has the role of `w`, and at the pairs `(q,p)`, where `p` has the role of `u`. In the second case only those with `ℓ(q) ≤ ℓ(p) + 2R` will matter, and we consider only these. We put two such places `q` into the same *class* if the role of `p`, the number `ℓ(q)`, the index `j*`, the number `n_{j*}`, and all numbers `s_i = |{t ∈ T_q : ℓ(qt) = ℓ(q)+i}|`, `-R ≤ i ≤ R`, are the same; here `T_q` is `T(p,q)` or `T(q,p)`. The number of classes for given `p` and `R` is at most

`P_R = (C_0b+2R+2)(2R+1)(b+1)^{2R+2} = 2^{O(R log b)}`.

Each class `Q` has at most `N(D_R,R) ≤ 2^{(1-ε)b}` elements.

**Survivors.** Let `Q` be a class for `p` and `σ: B(R) → {0,1}` any map. For a layer `m` let `S_m(Q,σ)` be the set of all `q ∈ Q` with `c(qt) = σ(t)` for all `t ∈ T_q` with `ℓ(qt) ≤ m`. All `q ∈ Q` have the same number `n = s_{m-ℓ(q)}` of conditions in the layer `m`. We require

(2)   `|S_m| ≤ max(|S_{m-1}|·2^{-(1-θ)n}, 1)·2^λ`.

*Consequence.* Let `S(Q,σ)` be the set of all `q ∈ Q` with `c(qt) = σ(t)` for all `t ∈ T_q`, and `a = |T_q|`. Then

(3)   `|S(Q,σ)| ≤ max(2^λ, 2^{(1-ε)b - (1-θ)a + (2R+1)λ})`.

Indeed there are at most `2R+1` layers with `n > 0`, and `S_m` never increases. If in one of them the maximum in (2) is 1, then from then on there are at most `2^λ` elements. Otherwise we multiply the inequalities (2).

If `(w,u)` is alive, then `u` is in `S(Q,σ)` for its class `Q` with respect to `p = w`, where `σ` is the view of `w`; and if `ℓ(w) ≤ ℓ(u) + 2R`, then `w` is in `S(Q',σ')` for its class with respect to `p = u`, where `σ'` is the view of `u`. (Only the values `σ(t)`, `t ∈ T_q`, matter. They are known before the decisive layer, which is the same for the whole class.) So (3) bounds the number of alive pairs with a given `w`, and with a given `u`, in each class.

## 2. Painting one layer

We paint `L_0`, then `L_1`, and so on. Suppose that all layers before `L_m` are painted such that (2) holds for all earlier layers, for all `R ≥ R_0` and all `p, Q, σ`, and such that all pairs with an earlier decisive layer are told apart. Now let the colours in `L_m` be independent fair coins; everything before is fixed. We want to avoid the following events, for all `R ≥ R_0`. `ν(A)` is the number of places in `L_m` on which an event `A` depends.

- **(E1) Too many survivors.** Let `p, Q, σ` be as above, `n = s_{m-ℓ(q)}`, `X = |S_{m-1}(Q,σ)|`, `Y = max(X·2^{-(1-θ)n},1)·2^λ` and `k = ⌈Y/b²⌉`. For each set `K ⊆ S_{m-1}(Q,σ)` of `k` places with pairwise distances greater than `2R`: the event that `c(qt) = σ(t)` for all `q ∈ K` and all `t ∈ T_q` with `ℓ(qt) = m`. The places `qt` are different for different `(q,t)`. So `ν = nk` and `P = 2^{-nk}`. (Only `n ≥ 1` matters. For `n = 0` inequality (2) is trivial, and there is no such `K`, since `k ≥ X·2^λ/b² > X`.)
- **(E2) A far pair stays alike.** For each far pair `(w,u)` that is alive and has the decisive layer `m = ℓ(w)+j*`: the event that all `n_{j*}` comparisons in the layer `m` give equal colours. In each of them at least one of the two places is in `L_m`, and all places are different. So `P = 2^{-n_{j*}}` and `ν ≤ 2n_{j*}`.
- **(E3) A near pair stays alike.** The same for near pairs. Let `h = uw^{-1}`, so `ut = h·wt`. Consider the graph on the places that occur, with an edge from `wt` to `ut` for each comparison in the layer `m`. Every place is on at most two edges, and every edge has an end in `L_m`; so `ν ≥ n_{j*}/2 ≥ κ/2`. A connected component with `i` places in `L_m` has all colours equal with probability at most `2^{-i}` if it contains an earlier place, and `2^{-(i-1)} ≤ 2^{-i/2}` if it does not, since then `i ≥ 2`. So `P ≤ 2^{-ν/2}`.

*These events are enough.* If (E1) is avoided, then (2) holds for `m`: a set `S_m` with more than `Y` elements contains more than `Y/b²` elements with pairwise distances greater than `2R`, because `β(2R) ≤ b²`; so it contains a set `K` as in (E1). If (E2) and (E3) are avoided, then all pairs with the decisive layer `m` are told apart, and they have different views of radius `R`.

**The local lemma.** Put `x(A) = 2^{θν(A)}P(A)`. Two events depend on each other only if they have a place of `L_m` in common. Let `W` be the supremum, over all `v ∈ L_m`, of the sum of `x(A)` over all events `A` that depend on `v`. We show below that `W ≤ θ/2` if `R_0` is large; then also `x(A) ≤ W ≤ ½`. By `1 - x ≥ 4^{-x}`,

`x(A)·Π_{A'}(1 - x(A')) ≥ 2^{θν(A)}P(A)·4^{-ν(A)W} ≥ P(A)`,

where `A'` runs through the events that have a place of `L_m` in common with `A`. So by the weighted local lemma finitely many of the events can be avoided together, and by compactness all of them can.

**The sum `W`.** We fix `v ∈ L_m` and `R`, and use `θ = ε/16 < 1/16`.

*(E2).* If the event of `(w,u)` depends on `v`, then `v = wt` or `v = ut` with `t ∈ B(R)`. In the first case there are at most `b` places `w`. For each of them and each class there are at most as many `u` as (3) says. In the second case there are at most `b` places `u`, and `ℓ(w) - R ≤ m = ℓ(ut) ≤ ℓ(u) + R`, so `ℓ(w) ≤ ℓ(u) + 2R`, and (3) bounds the number of `w` in each class. (All colours that matter in (3) here are in layers before `m`, since `T_q` contains only `t` that are compared before the layer `m`.) We have `x ≤ 2^{-(1-2θ)n_{j*}}`. So by (3) the sum over one class is at most the larger one of

- `2^{λ - (1-2θ)κ} ≤ 2^{-κ/2}`, and
- `2^{(1-ε)b - (1-2θ)(a + n_{j*}) + (2R+1)λ} ≤ 2^{(1-ε)b - (1-ε/8)(1-ε/4)b + εb/32} ≤ 2^{-εb/2}`, by (1), and because `(2R+1)λ = εb/32`.

There are at most `2bP_R` choices of `w` or `u` and of the class. So the sum over all events (E2) for `R` is at most `2bP_R(2^{-κ/2} + 2^{-εb/2})`.

*(E3).* There are at most `2b·β(2R) ≤ 2b³` such pairs, and `x ≤ 2^{-(1/2-θ)ν} ≤ 2^{-κ/8}`.

*(E1).* If the event depends on `v`, then `v = qt` with `q ∈ K`. There are at most `b` places `q`; at most `β(D_R) ≤ (|S|+1)^{C_0b} = 2^{O(b)}` places `p`; at most `P_R` classes and `2^b` maps `σ`; and for the rest of `K` at most `C(X,k-1) ≤ k·C(X,k)` choices, where `C(X,k)` is the binomial coefficient and `X ≥ k`. Since `x = 2^{-(1-θ)nk}` and `C(X,k) ≤ (eX/k)^k`,

`C(X,k)·x ≤ (e·X·2^{-(1-θ)n}/k)^k ≤ (e·b²·2^{-λ})^k ≤ 2^{-λk/2}`

for large `R`, because `k ≥ Y/b²` and `λ` is much larger than `log b`. Moreover `k ≥ 2^λ/b²` is larger than every fixed power of `b`. So the sum over all events (E1) for `R` is at most `2^{O(b)}·k·2^{-λk/2} ≤ 2^{-b}` for large `R`. (For given `p, Q, σ` the number `k` is fixed, because everything before `L_m` is painted.)

Since `κ` and `λ` are much larger than `R log b`, all these bounds have a finite sum over `R ≥ R_0`, and it goes to 0 for `R_0 → ∞`. So `W ≤ θ/2` for a suitable `R_0`, which does not depend on `m`. This proves Theorem 2. ∎

## 3. Theorem 1

If all infinite factors are virtually cyclic, then `G` has polynomial growth, and `β(n) ≤ C·β(⌊n/2⌋)`. Then the theorem in [two-colours-tell-all-places-apart](two-colours-tell-all-places-apart.md) with `ε/2` is enough. So let one factor be not virtually cyclic.

**One hyperbolic group.** There are `q > 1` and `C ≥ 1` with `C^{-1}q^n ≤ β(n) ≤ Cq^n` for all `n` (Coornaert). Let `ℓ(g) = |g|`. For every place `w` we fix a geodesic from `w` to 1. Let `d = d(w,u) ≤ D` and `|u| ≤ |w| + 2R`. The Gromov product is `(1|u)_w = ½(|w| + d - |u|) ≥ d/2 - R`. Let `r = max(0, ⌊d/2⌋ - R)`. Since `r ≤ (1|u)_w`, the point at distance `r` from `w` on the geodesic to 1 and the point at distance `r` from `w` on a geodesic to `u` have distance at most `δ`, a constant of `G`. So `u` is at distance at most `δ + d - r ≤ D/2 + R + δ + 1` from a point of the fixed geodesic, and this point is determined by `r ≤ D`. Hence

(4)   `N(D,R) ≤ (D+1)·β(⌊D/2⌋ + R + δ + 2) ≤ C'(D+1)q^R·β(⌊D/2⌋)`,

and `q^R ≤ Cb`. Now let `D` be a number with `β(⌊D/2⌋) ≤ 2^{(1-ε)b}`. Since `β(⌊D/2⌋) ≥ C^{-1}q^{⌊D/2⌋}`, we have `D ≤ C_0b` with a constant `C_0`, and `N(D,R) ≤ C''b²·2^{(1-ε)b} ≤ 2^{(1-ε/2)b}` for large `R`. So Theorem 2 with `ε/2` in the place of `ε` gives Theorem 1.

**Products.** Let `G = G_1 × ... × G_s`, so `|(g_1,...,g_s)| = Σ|g_i|`, and let again `ℓ(g) = |g|`. Let `q > 1` be the largest one of the growth rates `q_i` of the factors that are not virtually cyclic. Then `β(n) ≥ C^{-1}q^n`. Let `d(w,u) ≤ D` and `|u| ≤ |w| + 2R`, and put `d_i = d(w_i,u_i)`, `e_i = |u_i| - |w_i|`. As above, now with `(1|u_i)_{w_i} = ½(d_i - e_i)`, for given `d_i, e_i` there are at most `C·q^{(d_i+e_i)/2}` possible `u_i` in a factor that is not virtually cyclic, and at most a polynomial number in `D` in the other factors. Since `Σ(d_i+e_i)/2 ≤ D/2 + R`, and since there are at most `(3D+1)^{2s}` choices of the numbers, `N(D,R)` is at most a polynomial in `D` times `q^{R}·β(⌊D/2⌋)`. Because `q^R ≤ Cb`, the rest is as before. ∎

**The value of `R_c(n)`.** Let `L = log β(⌊n/2⌋)`. If `L ≤ (1-ε)β(R)` and `R ≥ R_0`, then `R_c(n) ≤ R` by Theorem 1. If `L > β(R-1)`, then `R_c(n) ≥ R` for every painting `c` by counting: among more than `2^{β(R-1)}` places in `B(⌊n/2⌋)` two have the same view of radius `R-1`.

## 4. Amenable groups

Let `G` be amenable, `ℓ: G → {0,1,2,...}` any function, and `D ≥ 1`. For `η > 0` there is a finite set `F ⊂ G` such that at least `(1-η)β(D)|F|` of the pairs `(w,wz)`, `w ∈ F`, `z ∈ B(D)`, are in `F × F`. The set of these pairs is symmetric, because `B(D) = B(D)^{-1}`. In each two pairs `(w,u)`, `(u,w)` at least one has the second place not higher than the first. So for some `w ∈ F` there are at least `½(1-η)β(D)` places `u` with `d(w,u) ≤ D` and `ℓ(u) ≤ ℓ(w)`. This is true for every `η > 0`, so `N(D,0) ≥ β(D)/2`. ∎

## 5. The lamplighter group, one `n` at a time

*A general remark.* Let `Q` be a finite quotient of `G` such that no element `g ≠ 1` with `|g| ≤ n` becomes trivial in `Q`, and let `|Q| ≤ 2^{(1-ε)β(R)}`, `2R ≤ n`, `R` large. Then `G` has a painting in which any two different places at distance at most `n` have different views of radius `R`. To see this, paint `Q` with independent coins. Two different places of `Q` have the same view with probability at most `2^{-β(R)/2}`, and `2^{-β(R)}` if they have distance more than `2R`; the proof is the same as in the Lemma of [two-colours-tell-all-places-apart](two-colours-tell-all-places-apart.md), because `B(R)` is mapped injectively to `Q`. Each such event has a place in common with at most `4β(R)²β(2R)` events of the first kind and `4β(R)²|Q|` events of the second kind. So by the local lemma all of them can be avoided. Then we give to each place of `G` the colour of its image in `Q`.

*The quotient.* Let `G = Z/2 ≀ Z` with the generators `t` and `at` and their inverses: one step to the right, without or with switching the lamp from which we go, and back. The words of length `n` in `t` and `at` give `2^n` different elements, so `β(n) ≥ 2^n`. Let `Q = (Z/2)^{Z/k} ⋊ Z/3k`, where `Z/3k` acts by rotation of `Z/k`. An element `(f,z) ≠ 1` of `G` is trivial in `Q` if `3k` divides `z` and the values of `f` in each residue class modulo `k` have sum 0. If `z ≠ 0`, its length is at least `3k`. If `z = 0`, then `f ≠ 0`, there are two switched lamps whose places differ by at least `k`, and a way that starts and ends at 0 and passes both has length at least `2k`. So we can take `n = 2k-1`. Then `log|Q| = k + log(3k)`, and `log β(⌊n/2⌋) ≥ k - 1`. So it is enough to have `β(R) ≥ (1-ε)^{-1}(k + log 3k)`, which is slightly more than `log β(⌊n/2⌋)`. ∎

## 6. Proof of Theorem 3

If all places at distance at most `n` have different views of radius `R`, then `2^{β(R)} ≥ |A|` for every set `A` of diameter at most `n`.

Let `L` be a finite group, `s = log|L|`, and let `M ≤ s` be a positive integer. Let `K = L^M` and `G = K ≀ Z`, with the generators `t^{±1}` (one step) and all nontrivial elements of each single one of the `M` factors of `K` (change one of the `M` lamps at the place where you are). We write the elements as `(f,z)`: `f` is the setting of the lamps, `z` the position.

*A large set.* Let `k ≥ 1`, and let `A` be the set of all `(f,0)` such that `f` is trivial outside of the places `0,...,k-1`. Then `log|A| = Mks`. To get from one element of `A` to another one, walk from 0 to `k-1` and back, and change on the way each of the `Mk` lamps at most once. So the diameter of `A` is at most `2(k-1) + Mk`. For given `n` let `k` be the largest integer with `(M+2)k - 2 ≤ n`. Then

`β(R_c(n)) ≥ Mks ≥ (Ms/(M+2))·n - O(1)` for every painting `c`.

*Balls.* Let `(f,z)` have length at most `m`. A shortest way visits an interval of `r` places, which contains 0 and `z`. Let `w` be the number of lamps in it that `f` changes. Then `r - 1 + w ≤ m` and `w ≤ Mr`. For given interval, `z` and `w` the number of possible `f` is at most `C(Mr,w)·2^{sw} ≤ 2^{Mr+sw}`. Let `α = M(1+s)/(M+1)` and `γ = (s-M)/(M+1) ≥ 0`. Then `Mr + sw = α(r+w) - γ(Mr-w) ≤ α(m+1)`. There are only polynomially many choices of the interval, `z` and `w`, so

`log β(m) ≤ αm + O(log m)`.

With `m = ⌊n/2⌋` we get

`β(R_c(n)) / log β(⌊n/2⌋) ≥ 2·(M+1)/(M+2)·s/(1+s) - o(1)`,

and with `m = n` half of this for `log β(n)`. For large `M` and `s ≥ M` this is as close to 2, respectively to 1, as we like. ∎

*The usual lamplighter group.* Let `G = Z/2 ≀ Z` with the generators `t^{±1}` and `a` (switch the lamp where you are). Let `s = ⌊2n/5⌋`, and consider the `2^s` places `(f,0)` with `f` supported in `{0,...,s-1}`. The distance of `(f,0)` and `(f',0)` is at most `2(s-1)` plus the number of places where `f` and `f'` differ. So if all places at distance at most `n` have different views, then the `f` with a given view differ pairwise at `d = n - 2s + 3` places at least. Since `2d - s = 2n - 5s + 6 ≥ 6`, the bound of Plotkin says that there are at most `2d/(2d-s) ≤ n` of them. So `2^s ≤ n·2^{β(R_c(n))}`, and `β(R_c(n)) ≥ ⌊2n/5⌋ - log n`. The growth rate of `G` is the golden ratio, so `log β(⌊n/2⌋) = (0.347... + o(1))n`, and `0.4/0.347... = 1.15...`.
