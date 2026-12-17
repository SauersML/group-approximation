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

The first inequality holds because `h_0 >= h_0(y) + w_y`. For the second, let `g[a,b]` be the smallest height function that agrees with `h_0` on `[a,b]`. For `a <= e <= b`, `g[a,b] = max(g[a,e], g[e,b])`, the difference `g[e,b] - g[a,e]` is nondecreasing and zero at `e`, and `g[a,a+1]` is `h_0(a) + w_a` or `h_0(a+1) + w_(a+1)`. Let `m' = n + 40`. Start with a block of length `2^k`, between `2Am'` and `4Am' + 2`, that contains `[-Am',Am']`; it gives the right heights in `[-n,n]` with probability at least `1 - e^(-m') >= 1 - n^(-10)/2`. Halve it `k` times and follow the larger half. Each halving costs at most the `sup_x D` of its pair. There are fewer than `2^k` pairs, so by (B) all of them are below `l` with probability at least `1 - 2^k C_r r^(l^2)`. With `l = c sqrt(log n)` and `c` large this is at least `1 - n^(-10)/2`, and the total error is at most `k l <= C (log n)^(3/2)`. []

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

*Given the evolution of `(h,h')`.* (1) Let the marks at `x, x+1` be in situation 1. A ring of the window `(x-1,x,x+1)` sorts them without changing `(h,h')`, at rate at least `1-θ`: if `x-1` is `0`, the first coin has to be "down", which changes nothing there, and if `x-1` is marked, the first update is itself a sorting. The move `S_x` puts them into the wrong order at rate `d`. So, given the times of these events, each is `S_x` with probability at most `d/(d+1-θ)`, independently, and it is "up" with probability at most `θ + d/(1-θ)`. Fix `θ' = (1+2θ)/4`, which lies between `θ` and `1/2`, and let `d <= (1-θ)(θ'-θ)`. As in (B), all chances for "up" may be raised to `θ'`. If `x-1` is marked, this needs a reason, because the ring then sorts two pairs, first the marks at `x-1, x` and then those at `x, x+1`, and the two coins of an event are not independent. The move `S_x` acts like the coins (down, up). With `ε = d/(1+d)`, the chances of "first up", "second up", "at least one up" and "both up" are `(1-ε)θ`, `θ + ε(1-θ)`, `1 - (1-ε)(1-θ)^2` and `(1-ε)θ^2`. Since `ε(1-θ) <= θ'-θ`, they are at most `θ'`, `θ'`, `1 - (1-θ')^2` and `θ'^2`. So the two coins lie below two independent coins with chance `θ'`, and the order of the marks is monotone in the coins. *(This gap was found by a third AI agent.)* Let `s = θ'/(1-θ') < 1`; it depends on `θ` only. *(The window and the case `θ = 0`: a second AI agent.)* (2) The change of `h'` in situation 2 is also caused by a ring of the window `(x-1,x,x+1)`, with first coin "down", at rate `1-θ`; then the second update of this ring sorts the two marks, which are now neighbours. The total rate of this change is at most `3`. So, given `(h,h')`, each such change comes with a forced `BA` with probability at most `u = d/(1-θ)`, and with a sorting of the same two marks with probability at least `κ = (1-θ)/3`, independently for all changes.

*A linear equation in place of the blocking measure.* As in (B), it is enough to treat finitely many pairs of marks, with constants that do not depend on their number. Let `N_j` be the number of `B` among the marks with number `<= j`, where at the start the marks `j <= 0` are `A` and the marks `j >= 1` are `B`. Then `N_0 = sup_x D_t(x)` by (1). Let `z_j = E[ s^(-N_j) | h, h' ]`. After a sorting of the marks `j, j+1` with probability `θ'` for "up",

    z_j = (1-θ') z_(j-1) + θ' z_(j+1)      (exactly).

Indeed `N_(j+1) - N_(j-1)` is 0, 1 or 2, the first two cases are clear, and for 2 one needs `s^(-1) = (1-θ') + θ' s^(-2)`, which is true. A forced `BA` at `j, j+1` with probability `u` adds at most `u (z_(j+1) - z_j)`. The number `a_j = N_j - j` counts the `A` with number `> j`. In the same way `y_j = s^j z_j = E[ s^(-a_j) | h, h' ]` grows by at most `u (y_(j-1) - y_j)`.

*The envelope.* Let `v_j = z_j - 1` for `j <= 0` and `v_j = y_j - 1` for `j >= 0` (the same for `j = 0`). At the start `v = 0`. For `j` different from 0 let `out` and `in` be the neighbours of `j` farther from and nearer to 0. A sorting gives

    v_j = (1-θ') v_out + θ' v_in   (j not 0),      v_0 = 1 - 2θ' + (1-θ')( v_(-1) + v_1 ).

Since `2(1-θ') = 2/(1+s) < 1/s`, there is a `K` with `2(1-θ') < K < 1/s`; for it `(1-θ')/K + θ'K < 1`. Choose `δ > 0` small and then `C >= 1` large such that, if `v_i <= C K^(-|i|)` for all `i`, a sorting at `j` gives `v_j <= (1-δ) C K^(-|j|)`. A forced exchange with probability `u` adds at most `u (2/s) C K^(-|j|)`. Now claim that always

    v_j <= (1 - δ + b_j) C K^(-|j|),   b_j <= δ.

Sorting puts `b_j` to 0. A change as in situation 2 turns `b_j` into at most `(1-κ) b_j + 2u/s`. So `b_j <= 2u/(sκ)`, which is at most `δ` if `d` is small. (An average of "sorted" and "not touched" keeps the bound.) Updates at other marks do not touch `v_j`. This proves the claim by induction over the updates, and `E s^(-N_0) = 1 + E v_0 <= 1 + C`. The constants do not depend on `t`, `h`, `h'`. The proof of (C) and (V) is as before, with `l = c log n`. []

*What this argument uses.* Only that between two forced wrong exchanges of the same two marks a sorting is likely enough, for every evolution of `(h,h')`. No invariant measure is used, neither for the rule nor for the types.

## Attempts: single jumps in continuous time, with rates that depend on the neighbours

A particle at `x` jumps to `x+1` at rate `p(a,b)`, one at `x+1` jumps to `x` at rate `q(a,b)`, with `a = η(x-1)`, `b = η(x+2)`.

- The order of heights holds if and only if `p(1,.) >= p(0,.)`, `p(.,0) >= p(.,1)`, `q(0,.) >= q(1,.)`, `q(.,1) >= q(.,0)`.
- Both orders can be kept by one coupling of all starts if `p` is constant and `q(a,b) = c + d (1-a) + e b`, with `c, d, e >= 0` and `d + e <= p`. In words: every pair is sorted down at rate `p` and up at rate `c`, and a down-sort of `(x-1,x)` is followed at once, with probability `d/p`, by an up-sort of `(x,x+1)`, or with probability `e/p` by an up-sort of `(x-2,x-1)`.
- *What the surplus rate `d` does to two marks,* given `(h,h')`: over `η = 000`, `η' = 101` it always leaves `BA`; over `η = 001`, `η' = 111` it always leaves `AB` (second case found by a second AI agent). The mirror image holds for `e`. So wrong and right exchanges are both forced, at places that `(h,h')` decides.
- *Where the proof stops.* A forced `BA` comes with the arrival of one mark next to the other, and given `(h,h')` it has probability `u = d/p` or less. A sort needs time: the two marks have to stay neighbours for a while. If they part at once, `κ'` is 0 for this visit. Many such short visits in a row are rare, but in infinite time they happen, and then `b_j` exceeds `δ`.
- *What still works (sketch).* Up to time `n` and for marks in `[-n,n]`, at most `C log n` visits without enough sorting follow each other, with high probability. So the defect is at most `C log n` up to time `n` if `d, e <= c_0 / log n`.
- *What is missing for small constant `d, e`.* Follow `z_0` backwards: each step goes to the last sort of a pair of marks. These steps should seldom meet a pair with many short visits. Such pairs are very rare at a fixed time, but the steps go to times that depend on the future. A union bound over all possible steps loses a factor of order `n^2` for each. Also tried: a density with respect to the law of `(h,h')`, which needs bounded rates of the reversed process; moving the rings in time, which fails where many rings are very close; looking at `(h,h')` only at whole times, which makes `u/κ'` small except in dense clusters of rings.
- *Two numbers per visit are not enough* (found by a second AI agent). Suppose one uses only this: given the past of `(h,h')`, a visit of two marks brings a forced `BA` with probability at most `u`, and it leads to a sort with probability at least `κ`. Then no bound uniform in time follows. An outer process that may choose the next visit from its own past can bring the same two marks together until, by luck, many visits in a row were too short for a sort. Then `BA` is almost certain. It leaves this pair alone and goes on to the next one, and in infinite time the defect becomes as large as one likes. So a proof has to use the law of `(h,h')` itself, namely that it does not stop at lucky moments.
- *Large `d` cannot work in general.* In the mean-field approximation the speed is `-ρ(1-ρ)(p - c - d(1-ρ) - eρ)`. For `e = 0` it is convex at `ρ = 0` only if `p >= c + 2d`, while `q < p` needs only `p > c + d`. (Approximation, not a proof.)
