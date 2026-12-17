---
rg: 2
id: any-update-order-obeys-the-path-formula-up-to-logs-proof
kind: route
title: "Proof: the blocking measure is needed only for the order of two kinds of discrepancies, never for the growth rule"
target: any-update-order-obeys-the-path-formula-up-to-logs
requires: []
---

*The idea of (B) and the tree in (C) are those of `exclusion-heights-obey-a-path-formula-up-to-logs`, found independently by two AI agents. New here is only that the schedule may be arbitrary, with (V), (N) and (S).*

## (B)

It is enough to bound the supremum over `|x| <= N`, for every `N`, with a bound that does not depend on `N`. These heights depend on finitely many updates, and which ones they are can be seen from the schedule alone. So assume that there are only finitely many updates.

Every update keeps `h <= h'`, commutes with constants, and keeps the order of configurations `η <= η'`. Let `η^` be the configuration of `g = max(h,h')`. Where `h' - h` is zero, `g` changes from `h` to `h'`, so `η <= η^ <= η'`, now and later.

*Marks.* A site with `η = 0`, `η' = 1` is marked, with type `B` if `η^ = 1` and `A` if `η^ = 0`. At the start all `A` are to the left of all `B`. Since `g_t - h_t` grows by 1 at each `B` and vanishes far to the left, and `g_t - h'_t` drops by 1 at each `A` and vanishes far to the right,

    D_t(x) = min( number of B at sites <= x, number of A at sites > x ).      (1)

*One update of the pair (x,x+1).* If both sites are marked, then `η = 00` and `η' = 11`: neither `h` nor `h'` changes, whatever the coin says. The two types, if different, become `AB` for "down" and `BA` for "up". If at most one site is marked, no two marks change their order.

*The coins that remain.* Run `(h,h')` alone. It never uses the coin of an update that finds both sites marked. So, given the schedule and the whole evolution of `(h,h')`, these coins are still independent, with their original `θ`. Number the marks from left to right, and let `N_j` be the number of `B` among the marks with number `<= j`. Given all this, `(N_j)` changes only by updates of neighbouring marks `j, j+1`:

    down: N_j := max( N_(j-1), N_(j+1) - 1 ),     up: N_j := min( N_(j-1) + 1, N_(j+1) ).

Both are monotone in `N`, and "up" is above "down". So `N` can only grow if every `θ` is raised to `θ*`, and if the start is replaced by a larger one.

*The measure.* Let `inv` be the number of pairs with a `B` to the left of an `A`. On the types that differ from the start in finitely many places, with the same balance, let `π = r^inv / Z`. These orders correspond to partitions `λ` with `|λ| = inv` (inside a rectangle, if there are finitely many marks). For `θ = θ*` an update draws the order of two neighbouring marks from `π`, given everything else. So `π` is invariant under every update, hence under every sequence of them. The start is the smallest state. Therefore the types at time `t` lie below a sample of `π`, whatever the schedule was.

*The bound.* If `D_t(x) >= k`, then by (1) `k` letters `B` stand to the left of `k` letters `A`, and `λ` contains a square with side `k`; larger states keep this. A partition that contains this square consists of the square, a partition with at most `k` rows to its right, and a partition below it. Hence

    π( λ contains the square ) <= r^(k^2) prod_(i<=k) (1 - r^i)^(-1) <= C_r r^(k^2).

(With finitely many marks, `π` is the law on all partitions restricted to those in a rectangle. That is a decreasing event, and `r^|λ|` is a log-modular weight on a distributive lattice, so by the FKG inequality the restriction only lowers the probability.) []

## (C)

The first inequality holds because `h_0 >= h_0(y) + w_y`. For the second, let `g[a,b]` be the smallest height function that agrees with `h_0` on `[a,b]`. Then `g[a,b] = max(g[a,m], g[m,b])`, the difference `g[m,b] - g[a,m]` is nondecreasing and zero at `m`, and `g[a,a+1]` is `h_0(a) + w_a` or `h_0(a+1) + w_(a+1)`. Let `m' = n + 40`. Start with a block of length `2^k`, between `2Am'` and `4Am' + 2`, that contains `[-Am',Am']`; it gives the right heights in `[-n,n]` with probability at least `1 - e^(-m') >= 1 - n^(-10)/2`. Halve it `k` times and follow the larger half. Each halving costs at most the `sup_x D` of its pair. There are fewer than `2^k` pairs, so by (B) all of them are below `m` with probability at least `1 - 2^k C_r r^(m^2)`. With `m = c sqrt(log n)` and `c` large this is at least `1 - n^(-10)/2`, and the total error is at most `k m <= C (log n)^(3/2)`. []

## (V)

`L` is stationary and superadditive: `L(y,s;x,t) >= L(y,s;z,u) + L(z,u;x,t)`. It is integrable: constant functions do not move, so `L <= 0`; and `w_0 >= -Am` on `[-Am,Am]`, so for `m >= n` and `|x| <= m` we have `L(0,0;x,n) >= -Am` with probability at least `1 - e^(-m)`. So `L(0,0;[un],n)/n` has a limit `V(u)` for every `u`. A shift of the two end points by a fixed amount in space and time changes `L` by an amount that stays bounded in probability. So the limit is invariant under all shifts, and by ergodicity it is a constant. Since `|L(y,0;x,n) - L(y',0;x,n)| <= |y-y'|`, the limit is uniform for `u` in a bounded set. By (C)

    h_n(0)/n -> max over |u| <= A' of [ p u + V(-u) ] =: v(p),

a maximum of affine functions of `p`. []

## (N)

Consider one ring of the window with sites `s1, s2, s3`; write `φ = 1-θ` and `σ = 1-ρ`. Given one particle in the window, the product measure gives `100, 010, 001` the same weight 1. After the first update the weights are `2θ, 2φ, 1`, after the second `2θ, θ(1+2φ), φ(1+2φ)`. For two particles `110, 101, 011` the weights become `1, 2θ, 2φ` and then `θ(1+2θ), φ(1+2θ), 2φ`. Subtract 1 from each, and let `N(...)` count a pattern in a configuration on a circle. With `N(100) = N(001)`, `N(110) = N(011)` and `N(001) - N(010) = N(011) - N(101)`, the total change of weight of a configuration is

    (1-2θ)^2 [ N(011) - N(101) ] = (1-2θ)^2 sum over x of ( η(x)η(x+1) - η(x)η(x+2) ).

(Check: for `0011` on a circle of four sites the four windows give `φ(1+2φ) + 2φ + θ(1+2θ) + 2θ - 4 = (1-2θ)^2`.) On `Z` the derivative of `P(η(0) = η(1) = 1)` at time 0 is the sum of the covariances of `η(0)η(1)` with these terms:

    [ ρ^2 - ρ^4 + 2(ρ^3 - ρ^4) ] - 4(ρ^3 - ρ^4) = ρ^2 σ^2,

times `(1-2θ)^2`. A direct count of the four windows that meet the sites 0 and 1 gives the same for `θ = 0`. []

## (S)

*The move keeps both orders.* If `x` is empty for `η'`, it is empty for `η`, and a particle that can enter in `η` can enter in `η'`; going through the cases gives `Sη <= Sη'`. For heights: `S_x` only lowers `h(x-1)` or raises `h(x)`. If `h <= h'`, `h(x-1) = h'(x-1)` and `h'` falls there, then `h` has the same steps at `x-1, x` and falls too. If `h(x) = h'(x)` and `h` rises there, then `h'` has the same steps at `x-1, x, x+1` and rises too.

*What it does to the order of marks.* Write `0`, `1`, `m` for a site that is empty for both, occupied for both, or marked. Going through all cases, `S_x` moves a `B` to the left of an `A` only in these two situations:

1. the sites `x, x+1` are marked `A, B` and `x-1` is `0` or marked `A`. They become `B, A`, and `(h,h')` does not change;
2. the sites `x-1, x, x+1` are `A, 0, B`. They become `0, B, A`, and `h'` changes: its particle goes from `x-1` to `x`.

All other effects on the order replace `BA` by `AB`. Leaving them out only makes the state larger.

*Given the evolution of `(h,h')`.* (1) While two marks are neighbours, they are sorted by a coin at a rate of at least `θ` by rings that do not change `(h,h')`, and moved up at rate at most `d`. So each such event is "up" with probability at most `θ' = θ + d/θ`. Let `s = θ'/(1-θ')`, which is below 1 for small `d`. (2) The change of `h'` in situation 2 is also caused by a ring of the window `(x-1,x,x+1)`, with first coin "down", at rate `1-θ`; then the second update of this ring sorts the two marks, which are now neighbours. The total rate of this change is at most `3`. So, given `(h,h')`, each such change comes with a forced `BA` with probability at most `u = d/(1-θ)`, and with a sorting of the same two marks with probability at least `κ = (1-θ)/3`, independently for all changes.

*A linear equation in place of the blocking measure.* As in (B), it is enough to treat finitely many pairs of marks, with constants that do not depend on their number. Let `N_j` be the number of `B` among the marks with number `<= j`, where at the start the marks `j <= 0` are `A` and the marks `j >= 1` are `B`. Then `N_0 = sup_x D_t(x)` by (1). Let `z_j = E[ s^(-N_j) | h, h' ]`. After a sorting of the marks `j, j+1` with probability `θ'` for "up",

    z_j = (1-θ') z_(j-1) + θ' z_(j+1)      (exactly).

Indeed `N_(j+1) - N_(j-1)` is 0, 1 or 2, the first two cases are clear, and for 2 one needs `s^(-1) = (1-θ') + θ' s^(-2)`, which is true. A forced `BA` at `j, j+1` with probability `u` adds at most `u (z_(j+1) - z_j)`. The number `a_j = N_j - j` counts the `A` with number `> j`. In the same way `y_j = s^j z_j = E[ s^(-a_j) | h, h' ]` grows by at most `u (y_(j-1) - y_j)`.

*The envelope.* Let `v_j = z_j - 1` for `j <= 0` and `v_j = y_j - 1` for `j >= 0` (the same for `j = 0`). At the start `v = 0`. For `j` different from 0 let `out` and `in` be the neighbours of `j` farther from and nearer to 0. A sorting gives

    v_j = (1-θ') v_out + θ' v_in   (j not 0),      v_0 = 1 - 2θ' + (1-θ')( v_(-1) + v_1 ).

Since `2(1-θ') = 2/(1+s) < 1/s`, there is a `K` with `2(1-θ') < K < 1/s`; for it `(1-θ')/K + θ'K < 1`. Choose `δ > 0` small and then `C >= 1` large such that, if `v_i <= C K^(-|i|)` for all `i`, a sorting at `j` gives `v_j <= (1-δ) C K^(-|j|)`. A forced exchange with probability `u` adds at most `u (2/s) C K^(-|j|)`. Now claim that always

    v_j <= (1 - δ + b_j) C K^(-|j|),   b_j <= δ.

Sorting puts `b_j` to 0. A change as in situation 2 turns `b_j` into at most `(1-κ) b_j + 2u/s`. So `b_j <= 2u/(sκ)`, which is at most `δ` if `d` is small. Updates at other marks do not touch `v_j`. This proves the claim by induction over the updates, and `E s^(-N_0) = 1 + E v_0 <= 1 + C`. The constants do not depend on `t`, `h`, `h'`. The proof of (C) and (V) is as before, with `m = c log n`. []

*What this argument uses.* Only that between two forced wrong exchanges of the same two marks a sorting is likely enough, for every evolution of `(h,h')`. No invariant measure is used, neither for the rule nor for the types.

## Attempts: rates of single jumps that depend on the neighbours

Let a particle at `x` jump to `x+1` at rate `p(a,b)`, and one at `x+1` jump to `x` at rate `q(a,b)`, with `a = η(x-1)`, `b = η(x+2)`.

- The order of heights holds if and only if `p(1,.) >= p(0,.)`, `p(.,0) >= p(.,1)`, `q(0,.) >= q(1,.)`, `q(.,1) >= q(.,0)`.
- *Both* orders can be kept by one coupling of all starts if `p` is constant and `q(a,b) = c + d (1-a) + e b` with `c, d, e >= 0`, `d + e <= p`. Add to the usual updates, at rate `d`, the move "if `x` is empty, a particle enters it, from the left if possible, otherwise from the right", and at rate `e` its mirror image.
- **Where the proof of (B) breaks.** Let `η = 000`, `η' = 101` at `x-1, x, x+1`, with an `A` at `x-1` and a `B` at `x+1`. The new move turns this into `η' = 011` with `B` at `x` and `A` at `x+1`. So `AB` becomes `BA` at the very moment at which `h'` changes. This is forced in every coupling that keeps the order of configurations: with the same `b`, `η^ = 001` jumps left faster than `η' = 101` does, and then the particle at `x-1` has to fill `x` in `η'`. The opposite exchange is impossible at that moment. So, given `(h,h')`, the types no longer have an invariant measure that is the same for all evolutions.
- **How far the proof of (S) goes.** Now the two marks are neighbours for a random time and are sorted at a positive rate during it. If this time is short, no sorting happens, and `b_j` grows by `2u/s`. Up to time `n` and for all marks in `[-n,n]`, at most `C log n` such periods without enough sorting follow each other, with high probability. So the defect is at most `C log n` up to time `n` if `d, e <= c_0 / log n`. (Sketch.)
- **What is missing for small constant `d, e`.** Follow `z_0` backwards: each step goes to the last sorting of a pair of marks. One has to show that these steps seldom meet a pair with many short periods. Such pairs are very rare at a fixed time. But the steps go to times that depend on the future, and a bound over all possible steps loses a factor of the order of `n^2` for each. Tried without success: a density with respect to the law of `(h,h')` (needs bounded rates of the reversed process), and moving the rings in time (fails where many rings are very close).
- `q < p` everywhere is not enough. In the mean-field approximation `v = -ρ(1-ρ)(p - c - d(1-ρ) - eρ)`, which for `e = 0` is convex at `ρ = 0` only if `p >= c + 2d`, not `p >= c + d`. (Approximation, not a proof.) Where `v` lies strictly above its largest convex minorant, the path formula fails by an amount of order `n`: this follows from Fact 3 of `order-preserving-growth-has-one-law`.
