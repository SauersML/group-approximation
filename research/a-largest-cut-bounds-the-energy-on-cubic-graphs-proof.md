---
rg: 2
id: a-largest-cut-bounds-the-energy-on-cubic-graphs-proof
kind: route
title: "Take a largest cut, remove one side, and let two halves of the removed side be witnesses: what stays has the full gap, and one partner for each place keeps the mean state short"
target: a-largest-cut-bounds-the-energy-on-cubic-graphs
requires: []
---

**Setting.** Notation of the claim. A function of the deck is a vector in the tensor product of `N` copies of `H = C^N`, one for each place; the copy at `x` says which card lies at `x`. `τ_xy` exchanges two copies. `ψ` is a unit vector in layer `k`, `<τ> = <ψ,τψ>`, and `<ψ,Lψ> = eN`. We show

    e (1 + 9λ_2/4)  >=  (λ_2/2) ( ((1-δ)(1-5v/2)/2)^{1/2} - (5e/3)^{1/2} )_+²,        δ = 1/12 + 2q.        (*)

*This is enough.* Let `X² = (1-δ)(1-5v/2)/2 = (11/24 - q)(1 - 5v/2)`. If `5e/3 <= X²`, take roots in (*): `e^{1/2} ( (2 + 9λ_2/2)^{1/2} + (5λ_2/3)^{1/2} ) >= X λ_2^{1/2}`. This is the theorem. If `5e/3 > X²`, the theorem holds because `c(1-5v/2)λ_2 <= X²λ_2/(5λ_2/3) < e`.

## 1. Two witnesses

For a set `A` of places and `x` outside `A` let `ρ_xA` be the state of `ψ` on `x` and `A`, and `f^A_x` its square root, an operator on `H ⊗ H_A`. We use the Hilbert-Schmidt norm, so `|f^A_x| = 1`.

**Lemma 1.** Let `A, B` be disjoint and `x, y` different places outside both. Then

    1 - <τ_xy>  >=  ( |f^A_x - f^A_y|² + |f^B_x - f^B_y|² ) / 4.

*Proof.* Let `B'` be all places except `x`, `y` and those of `A`. Read `ψ` as an operator `X` from `(y,B')` to `(x,A)`, and `τ_xyψ` as an operator `Y` in the same way. Then `<τ_xy> = tr X*Y`. Up to a transposition, `XX*, YY*` are `ρ_xA, ρ_yA`, and `X*X, Y*Y` are `ρ_yB', ρ_xB'`. Write `X = U|X|`, `Y = V|Y|`. By the Cauchy-Schwarz inequality for `|Y|^{1/2}|X|^{1/2}` and `|X|^{1/2}U*V|Y|^{1/2}`

    <τ_xy>²  <=  tr(|X||Y|) tr(|X*||Y*|)  =  <f^{B'}_x,f^{B'}_y> <f^A_x,f^A_y>.

`B` is a part of `B'`, and `tr ρ^{1/2}σ^{1/2}` does not fall when a part is ignored (Lieb). So we may put `B` for `B'`. Then `<τ_xy>` is at most the mean of `<f^A_x,f^A_y>` and `<f^B_x,f^B_y>`, and `|f_x - f_y|² = 2 - 2<f_x,f_y>`. ∎

## 2. The cut

Divide the places into two sides `K` and `R` with as many links between them as possible. Then every place has at least two of its three neighbours on the other side; otherwise one would move it. So inside `K`, and inside `R`, the links form a matching. A place with a link inside its own side is called *matched*.

By the octopus inequality we may remove the places of `R` one after the other: `L >= L_Q`, where `L_Q = sum of Q(x,y)(1-τ_xy)` over the pairs in `K`, and `Q >= 0` is the reduced network. For `f` on `K` with values in a Hilbert space let `E_Q(f) = sum of Q(x,y)|f_x-f_y|²` over the pairs. It equals `E_P(F) = (1/3) sum over the links of |F_x-F_y|²`, where `F` is the harmonic extension of `f` to `R`.

For `x` in `K` let `π_x = 1 +` the sum over its neighbours `z` in `R` of `1/(number of neighbours of z in K)`. Then `sum_x π_x = |K| + |R| = N`. Also `π_x <= 2` if `x` is matched, and `π_x <= 5/2` always.

**Lemma 2.** `(1 + 9λ_2/4) E_Q(f) >= λ_2 min_a sum_{x in K} π_x |f_x - a|²`.

*Proof.* Let `a` be the mean of `F` over all `N` places. By the gap of `P`, `E_P(F) >= λ_2 sum_x |F_x-a|²`. For `z` in `R` we replace `|F_z-a|²` by the mean of `|f_x-a|²` over the neighbours `x` of `z` in `K`. This gives the sum with `π`. What does it cost?

* *`z` is not matched.* `F_z` is the mean of its three neighbours. The cost is `(1/3) sum |f_x-F_z|²`, the energy of the links at `z`.
* *`z, z'` are matched with each other.* Let `m, m'` be the means of `f` over the two other neighbours of `z` and of `z'`, and `S` the sum of the four squares `|f_x-m|²`, `|f_x-m'|²`. Then `F_z = (3m+m')/4` and `F_z' = (m+3m')/4`. The cost is `(3/8)|m-m'|² + S/2`. The energy of the five links is `(1/6)|m-m'|² + S/3`. The ratio is at most `9/4`.

No link is counted twice. So the cost is at most `(9/4)E_P(F)` in all. ∎

## 3. The mean root

Divide `R` into `A` and `B` at random, by a rule that treats both alike (section 5). By Lemma 1 for all pairs in `K`, `eN >= <L_Q> >= (E_Q(f^A) + E_Q(f^B))/4`. In Lemma 2 the minimum is at `a = w`, the mean of `f` with the weights `π_x/N`, and it is `N(1-|w|²)`. We take the mean over the division:

    e (1 + 9λ_2/4)  >=  (λ_2/2)(1 - 𝔼|w|²),        w = sum_x π_x f^A_x / N.        (1)

## 4. One partner for each place

Let some `x` in `K` have a partner `z(x)` in `A`. For these let `Π_x = (1+T)/2`, where `T` exchanges the copy at `x` with the copy at `z(x)`; for the others let `Π_x = 1`. Write `f_x` for `f^A_x`. All means over `x` and `x'` have the weights `π_x/N`. Let

    η = mean over x of |f_x(1-Π_x)|²,        p = mean over x, x' of |Π_x' f_x|².

**Lemma 3.** `1 - |w|² >= ( (1-p)^{1/2} - η^{1/2} )_+²`.

*Proof.* `|w|²` is the mean of `tr(f_x f_x')`. Put `Π_x + (1-Π_x)` between `f_x` and `f_x'`, and `Π_x' + (1-Π_x')` on the other side. Let `S, T, U, V` be the means of the squares of

    Π_x' f_x Π_x,    Π_x' f_x (1-Π_x),    (1-Π_x') f_x Π_x,    (1-Π_x') f_x (1-Π_x).

The Cauchy-Schwarz inequality for each of the four terms gives `|w|² <= S + 2(TU)^{1/2} + V`, because the weights are symmetric in `x` and `x'`. And `S+T = p`, `T+V = η`, `S+T+U+V = 1`. So `1-|w|² >= (U^{1/2} - T^{1/2})²` with `U = 1-p-V` and `T = η-V`. If `1-p >= η`, then `U >= T`, the difference of the roots grows with `V`, and `V = 0` is the worst case. If `1-p < η`, there is nothing to show. ∎

The right side of Lemma 3 is jointly convex in `1-p` and `η`, it grows with `1-p` and falls with `η`. So we may take means over the division and over the choice of partners inside, and use bounds for `𝔼p` and `𝔼η`.

*The bound for `p`.* Fix `x'` with a partner `z = z(x')`. Then `|Π_x'f_x|² = (1+<τ_xz>)/2`, since `z` lies in `A` and `x` does not. On layer `k` the largest eigenvalue of `sum_{x in K} c_x τ_xz` is a convex function of the numbers `c_x`. So on `0 <= c_x <= 5/2` it is largest at a corner, where `c_x = 5/2` on a set `M` and 0 elsewhere. There it is `5/2` times the largest eigenvalue of a Jucys-Murphy element of the symmetric group of `M` and `z`. These eigenvalues are contents of boxes, at most the length of the first row minus 1, that is `N-k-1 < vN`. So the mean of `<τ_xz>` over `x` is at most `5v/2`. An `x'` without a partner adds nothing to `1-p`. Let `δ'` be the share of these `x'`, with the weights `π/N`. Then

    1 - 𝔼p  >=  (1-𝔼δ')(1-5v/2)/2.        (2)

*The bound for `η`.* `|f_x(1-Π_x)|² = (1-<τ_{x z(x)}>)/2` if `x` has a partner, and 0 otherwise.

## 5. The division

Two places of `R` are in *conflict* if both are neighbours of one `x` in `K`, or if they are neighbours of `x` and of `x'`, where `xx'` is a link inside `K`. A place of `R` has at most 3 neighbours in `K`, and each of them gives at most 3 conflicts. So 10 colours are enough to give places in conflict different colours. Choose 5 of the 10 colours at random. `A` consists of the places of `R` with these colours, `B` of the others.

* *`x` is not matched.* Its three neighbours in `R` have different colours. None of them is in `A` with chance `C(7,5)/C(10,5) = 1/12`; then `x` gets no partner. Otherwise its partner is a random one of those in `A`.
* *`x` is matched with `x'`, and the link `xx'` lies on no triangle.* The two neighbours of `x` in `R` and the two of `x'` are four places with different colours. If `A` contains a neighbour of `x`, a random one of these is the partner. If not, but `A` contains a neighbour of `x'`, then with chance `7/10` a random one of these is the partner, at distance 2. Otherwise there is none. `A` misses the two at `x` with chance `C(8,5)/C(10,5) = 2/9`, and all four with chance `C(6,5)/C(10,5) = 1/42`. So `x` has no partner with chance `1/42 + (3/10)(2/9 - 1/42) = 1/12`.
* *`x` is matched with `x'`, and the link `xx'` lies on a triangle.* It gets no partner. There are at most `qN` such places, each with weight at most `2/N`.

So `𝔼δ' <= 1/12 + 2q = δ`.

*The loads.* For a partner at distance 2 the octopus inequality with two arms gives `1-<τ_xz> <= 2(1-<τ_xx'>) + 2(1-<τ_x'z>)`. So `𝔼 sum_x π_x(1-<τ_{x z(x)}>)`, over the `x` with a partner, is at most the sum over the links of a load times `1-<τ>`. By `2/9 - 1/42 = 25/126` the loads are at most:

* link `xx'` inside `K`: two ends, `π <= 2`, factor 2: `2 · 2 · 2 · (7/10)(25/126) = 10/9`;
* link `xz` with `x` matched: `2 · (7/9)/2` from `x`, and `2 · 2 · (7/10)(25/126)/2` from `x'`: together `7/9 + 5/18 = 19/18`;
* link `xz` with `x` not matched: `(5/2)(11/12)/3 = 55/72`.

The sum of `1-<τ>` over all links is `3eN`. So `𝔼η <= (1/2)(10/9)(3e) = 5e/3`. With (2), Lemma 3 and (1) this is (*). ∎
