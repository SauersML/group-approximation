---
rg: 2
id: a-random-greedy-set-bounds-the-energy-of-a-full-deck-proof
kind: route
title: "Remove a random set of places without links inside, take half of it as witnesses, and compare every other place with all witnesses within distance 2"
target: a-random-greedy-set-bounds-the-energy-of-a-full-deck
requires: [stars-of-partners-bound-the-energy-of-a-full-deck]
---

**Setting.** Notation of the claim. `ψ` is a unit vector in one irreducible representation of layer `k`, `<τ> = <ψ,τψ>`, and `s` is the mean of `1-<τ_xy>` over the links. There are `Nd/2` links, so `<ψ,Lψ> = sN/2`. We show `s >= 2λ_2 C(v) - o(1)`. `L` does not mix representations, so this is enough. `μ = 1-λ_2` is the second largest eigenvalue of `P`. All functions below have values in operators with the Hilbert-Schmidt norm. `𝔼` is the mean over the random numbers of the rule. `ψ` and all parameters are fixed before these are drawn.

**[S]** is `stars-of-partners-bound-the-energy-of-a-full-deck`, Theorem 1.

**The octopus inequality** (Caputo, Liggett, Richthammer). For a place `z` with neighbours `x_1, ..., x_d`

    (1/d) sum_i (1-τ_{z x_i})  >=  (1/d²) sum over pairs i<j of (1-τ_{x_i x_j}).                       (1)

Sum this over all `z`. Each link occurs twice on the left. So

    sum over z, sum over pairs {x,x'} of neighbours of z, of (1-<τ_xx'>)  <=  d² s N.                (2)

## 1. The set

Each place has a clock, uniform in `[0,1]`, and a coin. A place enters `𝓡` at the time on its clock if no neighbour has entered before.

*Finite range.* Fix a radius `ℓ_0`. Call `x` *undecided* if a path without repetition of length `ℓ_0` starts at `x` along which the clocks fall. There are at most `d^{ℓ_0}` such paths, and along each of them the clocks fall with chance `1/(ℓ_0+1)!`. So a place is undecided with a chance `η_0(ℓ_0)` that tends to 0. If `x` is not undecided, the places within distance `ℓ_0` tell whether it enters. From now on `𝓡` is the set of the decided places that enter. For fixed `ℓ_0` this is a local rule. All limits are taken in the order `N -> infinity`, then `ℓ_0 -> infinity`.

No two places of `𝓡` are linked. The coin puts each place of `𝓡` into `A` or into `B`. Let `K` be the set of the places outside `𝓡`, and `n_x` the number of neighbours of `x` in `𝓡`. Since no link lies inside `𝓡`,

    sum over x in K of n_x  =  d |𝓡|.                                                                    (3)

*The law.* All but `o(N)` places have a tree around them, and there the law of all this is that of the `d`-regular tree, up to `O(η_0)`. Let `D = d-1`. Take a neighbour `y` of `x` on the tree and ignore `x`. Let `G(t)` be the chance that `y` has entered by time `t`. It enters at time `t` if none of its `D` other neighbours has entered before, so `G' = (1-G)^D` and `G(t) = 1-(1+(D-1)t)^{-1/(D-1)}`. The branches at `x` are independent. So the chance of `x` in `𝓡` is, up to `O(η_0)`, `ρ = integral of (1-G)^d dt = (1-D^{-2/(D-1)})/2`.

Let `x` be outside `𝓡`, with `t` on its clock. The status of a neighbour is then the same as if `x` were ignored. Exactly `n` neighbours enter, at least one of them before `t`: chance `binom(d,n)(1-G_1)^{d-n}(G_1^n-(G_1-G(t))^n)`, `G_1 = G(1)`. The same count, one step further out, gives for a neighbour `y` that does not enter and has `k` neighbours in `𝓡` besides the ignored `x`

    q_k  =  binom(D,k) (1-G_1)^{D-k} integral over [0,1] of (G_1^k - (G_1-G(t))^k) dt.

The neighbours of a place of `𝓡` are not in `𝓡`. So the places of `𝓡` at distance 2 from `x` lie behind the `d-n` neighbours outside `𝓡`. This gives the law `P(n,K_2)` of `n` and of the number `K_2` of places of `𝓡` at distance 2, as in the claim.

## 2. Removing the set

Use (1) at each `z` in `𝓡`. No link is used twice, because no link lies inside `𝓡`. So `L >= L_Q` with

    L_Q  =  (1/d) sum over links xy in K of (1-τ_xy)  +  (1/d²) sum over z in 𝓡 and pairs {x,x'} of neighbours of z of (1-τ_xx').

All pairs in `L_Q` lie in `K`, outside `A` and `B`. Let `f^A_x` be the square roots of [S], and `𝓔(f)` the form of `L_Q`, that is `L_Q` with `|f_x-f_y|²` in place of `1-τ_xy`. The first part of [S], for each pair, gives

    sN/2  =  <ψ,Lψ>  >=  ( 𝓔(f^A) + 𝓔(f^B) )/4.

The coins are fair, so both terms have the same mean. From here on `f = f^A`, and

    𝔼 𝓔(f)  <=  sN.                                                                                      (4)

*Extension.* Put `F_x = f_x` on `K`, and for `z` in `𝓡` let `F_z` be the mean of `f` over its `d` neighbours. For each `z` the sum of `|f_x-F_z|²` over its neighbours is `1/d` times the sum of `|f_x-f_x'|²` over the pairs. So `𝓔(f) = <F,(1-P)F>`. For every fixed `c`, by the same identity,

    sum_{z in 𝓡} |F_z-c|²  =  sum_{x in K} (n_x/d)|f_x-c|² - V,
    V  =  (1/d²) sum over z in 𝓡 and pairs {x,x'} of neighbours of z of |f_x-f_x'|².

*The size of V.* Again by [S], and since both coins are alike, `𝔼V` is at most `𝔼` of `(2/d²)` times the sum of `1-<τ_xx'>` over the same pairs. All but `o(N)` places `z` lie in `𝓡` with the same chance `ρ + O(η_0)`, and `ψ` does not know `𝓡`. So by (2)

    𝔼V  <=  2ρ s N + o(N) + O(η_0 N).                                                                   (5)

## 3. The gap

Let `c` be the mean of `F` over all `N` places, and `h = (1-P)F`. Then `h = 0` on `𝓡`, and constants are orthogonal to `h`. So, with `Y = sum_{x in K}|f_x-c|²`,

    𝓔  =  <F-c,h>  =  sum_{x in K} <f_x-c,h_x>  <=  Y^{1/2} |h|.

On the functions orthogonal to constants the spectrum of `1-P` lies in `[λ_2,2]`. There `(q-2)(q-λ_2) <= 0`, that is `q² <= (2+λ_2)q - 2λ_2`. So

    |h|²  <=  (2+λ_2)𝓔 - 2λ_2 X,        X = |F-c|² = sum_{x in K} (1+n_x/d)|f_x-c|² - V.

Let `0 <= t <= 1+λ_2/2`. Then `2t𝓔 - t²Y <= 2tY^{1/2}|h| - t²Y <= |h|²`. With `κ_0 = t²/(2λ_2) < 1` and `w_x = 1+n_x/d-κ_0 > 0` this gives

    (2+λ_2-2t) 𝓔  >=  2λ_2 ( sum_{x in K} w_x |f_x-c|² - V ).

Let `f̄` be the mean of `f_x` over `K` with the weights `w_x`. As `|f_x| = 1`, the sum on the right is at least `(1-|f̄|²)` times the sum of the `w_x`. By (3) this last sum is `N - κ_0|K|`. It is `ΠN` up to `o(N) + O(η_0 N)`, with `Π = 1-κ_0(1-ρ)`, outside a small event. Now take the mean, with (4), which is allowed because `2+λ_2-2t >= 0`, and with (5). For `W = 𝔼|f̄|²`

    Λ s  >=  Π(1-W) - o(1) - O(η_0),        Λ = (2+λ_2-2t)/(2λ_2) + 2ρ.                                          (6)

## 4. The mean is short

We use the second part of [S] with this local rule: the witnesses are `A`, the set `K` is as above, `π_x = w_x`, and the partners of `x` are all places of `A` within distance 2. There are `m_1` at distance 1 and `m_2` at distance 2, `m = m_1+m_2`, and `b_x = b(m_1,m_2)`. If there is no tree around `x` up to distance 2, let `x` have no partner. The numbers `w_x` and `b_x` are bounded, and the mean of the sum of the `w_x` over `K` is at least a fixed share of `N`, as [S] asks. The rule may depend on `λ_2`, and so change along the sequence of graphs; [S] is uniform in the rule, given these bounds.

*The rule is fair.* It uses clocks and coins only, not the names of the places. If there is a tree around `z`, up to distance `ℓ_0+4`, the law of the load `ω_z` is that at the root of the tree. All but `o(N)` places are of this kind. And neither the clocks nor the coins depend on `ψ`.

So for every `η > 0` and large `N`, in a suitable realisation of `ψ`,

    W  <=  A_v (1+Z) + η,        A_v = M+v(1-M),        Z = 𝔼 mean over x of b_x sum over its partners z of (1-<τ_xz>),

where `M` is the mean of `(1+b)/(1+b(m+1))` in the claim. (4), (5) and (6) hold in every realisation.

*What the partners cost.* For places `x, z` at distance `j` with a tree around them let `γ_j` be the mean of `w_x b_x` on the event that `x` is in `K` and `z` in `A`. This is the same number for all such pairs, because the symmetries of the tree carry each ordered pair at distance `j` to each other one. There are `d` places at distance 1 from `x` and `dD` at distance 2, so

    dγ_1 = 𝔼[w_x b_x m_1; x in K],        dDγ_2 = 𝔼[w_x b_x m_2; x in K].

The sum of `1-<τ_xz>` over ordered pairs at distance 1 is `dsN`. Over ordered pairs at distance 2 it is at most `2d²sN + o(N)`, by (2). So

    ΠN Z  <=  γ_1 d s N + γ_2 2d² s N + o(N)  =  sN 𝔼[ w_x b_x (m_1 + (2d/D) m_2); x in K ] + o(N),

that is `Z <= sΓ + o(1)`.

## 5. The end

(6) and section 4 give `Λs >= Π(1-A_v) - ΠA_vΓ s - Πη - O(η_0) - o(1)`. So

    s  >=  Π(1-A_v)/(Λ+ΠA_vΓ) - O(η+η_0) - o(1)  =  2λ_2 C(v) - O(η+η_0) - o(1).

`s` does not depend on the realisation of `ψ`. So we may let `N -> infinity`, then `η -> 0` and `ℓ_0 -> infinity`. All errors are uniform in the graph, given `λ_2` and the number of places without a tree, and in `k` and `ψ`. ∎
