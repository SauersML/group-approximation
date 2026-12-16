---
rg: 2
id: a-crowd-rises-at-full-speed-or-never-proof
kind: route
title: "A rare kind of people spreads out over half of all places and goes down while all others go up"
target: a-crowd-rises-at-full-speed-or-never
requires: [a-crowd-goes-up-in-five-rounds-or-never]
---

The *home* of a person is the place where it stands at the beginning. The *column* over `g` is `{g} x Z`. We write `up^k` for the map `(g,n) -> (g,n+k)`. In a product of rounds the first round acts first.

## 1. A small part is as large as the whole

Let `G` be not amenable, and let `h > 0` be the edge expansion of its Cayley graph: `|dF| >= h |F|` for all finite `F`. Let `N_D(F)` be the set of elements at distance at most `D` from `F`. Each element has at most `|S|` neighbours, so `|N_1(F)| >= (1 + h/|S|) |F|`, and `|N_D(F)| >= (1 + h/|S|)^D |F|`.

**Lemma 1.** For every `m >= 2` there are a number `D <= 1 + log m / log(1 + h/|S|)`, a partition of `G` into sets `A_1, ..., A_m`, and bijections `phi_j : A_j -> G` that move each element by at most `D`.

*Proof.* Let `D` be the least integer with `(1 + h/|S|)^D >= m`. Join `(g,j)` in `G x {1,...,m}` to all `g'` in `G` at distance at most `D` from `g`. If `Y` is a finite subset of `G x {1,...,m}` and `F` its image in `G`, then `|Y| <= m |F| <= |N_D(F)|`. By Hall's theorem, for graphs with finite degrees, there is an injective map `i : G x {1,...,m} -> G` along the joins. The map `g -> (g,1)` is injective in the other direction. By the proof of the theorem of Cantor and Bernstein there is a bijection `b : G -> G x {1,...,m}` such that for each `g`, `b(g)` is `(g,1)` or `i(b(g)) = g`. So the first coordinate of `b(g)` has distance at most `D` from `g`. Let `A_j` be the set of all `g` for which the second coordinate of `b(g)` is `j`, and `phi_j(g)` the first. []

*The tree.* Let `Y` be a 3-regular tree with a chosen end. Each vertex has one *parent*, in the direction of the end, and two *children*, the child 0 and the child 1. For `a >= 1` and `m = 2^a` and a word `w = w_1 ... w_a` in 0, 1 let `A_w` be the set of vertices that one reaches from some vertex `u` by going to the child `w_1`, then to the child `w_2`, and so on, and let `phi_w` map this vertex to `u`. The sets `A_w` form a partition of `Y` into `m` sets, and `phi_w : A_w -> Y` is a bijection that moves each vertex by `a`.

## 2. Spreading out

Let `A_j`, `phi_j` be as in Lemma 1 and `e` in `{0,1}`. The *kind* `(j,e)` consists of all `(g,n)` with `g` in `A_j` and `n = e` mod 2. There are `2m` kinds, and each place has exactly one. Let `sigma = sigma_(j,e)` be the involution of `G x Z` that exchanges

    (g,n)  and  (phi_j(g), n+1)      for g in A_j and n = e mod 2,        (1)

and fixes all other places. This is well defined: the places on the left are those of the kind `(j,e)`, the places on the right are all places on the floors `n = e+1` mod 2, each exactly once, since `phi_j` is a bijection; and the two sets are disjoint. `sigma` commutes with `up^2`.

**Lemma 2.** `sigma` is a product of `c_m` rounds, where the number `c_m` is the same for all `2m` kinds and depends only on `m`, `G`, `S`. There is a constant `b`, depending on `G` and `S`, with `c_m <= b m^b` for all `m >= 2`. For the tree `c_m = (a+1)(2a+1)`, `m = 2^a`, is enough.

*Proof.* Choose for each pair (1) a path without repetitions from `(g,n)` to `(phi_j(g), n+1)` of length `l' <= l = D + 1`: first in the horizontal direction and then one step up. The exchange of the two ends of a path `p_0, ..., p_(l')`, all other places fixed, is the product of the `2l' - 1` changes of `p_0 p_1`, `p_1 p_2`, ..., `p_(l'-1) p_(l')`, ..., `p_1 p_2`, `p_0 p_1`. If a set of paths is disjoint, this can be done for all of them at the same time in `2l - 1` rounds. So it suffices to colour the paths such that paths of the same colour are disjoint; the number of rounds is at most `2l - 1` times the number of colours. A place can lie only on paths that begin at distance at most `l` from it, and there are at most `(|S|+3)^l` places so near. So each path meets at most `(l+1)(|S|+3)^l` others, and one more colour than this is enough (for infinite families by compactness, or colour one path after the other). As `l <= 2 + log m/log(1 + h/|S|)`, this is bounded by a power of `m`.
*The tree.* Here `(g,n)` with `g` in `A_w` is joined to `(u,n+1)`, `u = phi_w(g)`, by the path that goes `a` steps to the parents on the floor `n` and then up; `l = a+1`. The path visits the vertices `u`, the child `w_1` of `u`, and so on down to `g`. Paths with different `n` are disjoint, since they use the floors `n` and `n+1`, and all `n` have the same parity. Let the level of a vertex increase by 1 from parent to child, and colour the path with the level of `u` mod `a+1`. If two paths with the same `n` and with `u != u'` meet at a vertex `x`, both `u` and `u'` are among `x` and its first `a` ancestors, so their levels differ by a number from 1 to `a`. So `a+1` colours are enough, and each needs `2a+1` rounds. []

## 3. Riding

Let `L` be even. For `e` in `{0,1}` let `V_e` be the following product of `L` rounds: in the round `i = 1, ..., L` all people on floors `n = e+i-1` mod 2 change with the people one floor above. The people who begin on floors `= e` mod 2 go up in every round, and all others go down in every round. So `V_e` is `up^L` on the floors `= e` mod 2, and `up^(-L)` on the others.

**Lemma 3.** For the kind `(j,e)` let `W = sigma V_e sigma`, `sigma = sigma_(j,e)`. Then `W` is `up^(-L)` on the places of the kind `(j,e)`, and `up^L` on all other places. It is a product of `L + 2 c_m` rounds.

*Proof.* `sigma` commutes with `up^L`. A person of the kind `(j,e)` goes by `sigma` to a floor `= e+1` mod 2, then down by `L`, and by `sigma` home, so in total down by `L`. If a person is not of this kind and lives on a floor `= e+1` mod 2, it goes by `sigma` to a place of the kind `(j,e)`, whose floor is `= e` mod 2, then up by `L`, and by `sigma` home, so in total up by `L`. All others live on floors `= e` mod 2 and are fixed by `sigma`; they go up by `L`. []

The maps `W` for the `2m` kinds move each person only by `L` or `-L` in its column. As `L` is even, its place always has the kind of its home. So the product of all `2m` maps `W` moves everybody `2m-1` times up and once down:

    up^((2m-2)L)  is a product of  2m (L + 2 c_m)  rounds, for all m >= 2 and all even L >= 2.        (2)

## 4. The speed is 1

Let `G` be not amenable. By (2), `r((2m-2)L)/((2m-2)L) <= m (L + 2c_m)/((m-1)L)`. For `L -> infinity` this tends to `m/(m-1)`, and `m` is arbitrary. The limit of `r(k)/k` exists by Fekete's lemma, as `r(1)` is finite. So it is 1.

*The upper bound in part 2.* Let `k >= 2` and `m >= 2`. Let `L` be the largest even number with `(2m-2)L <= k`. The remaining number of floors is less than `4(m-1)`, and costs at most `4m r(1)` rounds. By (2), also for `L = 0`,

    r(k)  <=  (2m-2)L + 2L + 4m c_m + 4m r(1)  <=  k + k/(m-1) + 4m (c_m + r(1)).        (3)

By Lemma 2 the last term is at most `b' m^(b+1)`. Take for `m` the least integer `>= 2` with `m >= k^(1/(b+2))`. Then `r(k) <= k + C k^(1-delta)` with `delta = 1/(b+2)`.

*The free group.* Its Cayley graph contains, with all vertices, a graph whose components are 3-regular trees, and `r(1) = 5` (`a-crowd-goes-up-in-five-rounds-or-never`, Section 4 of its route). So we may use the tree in each component. Take in (3) `m = 2^a` and `c_m = (a+1)(2a+1)`, where `a >= 1` is the largest integer with `a 2^a <= sqrt(k)`, or `a = 1` if there is none. Then `4m(c_m + 5) <= C' a^2 2^a <= C' a sqrt(k)`, and `k/(m-1) <= 2k/2^a <= C' (a+1) sqrt(k)`, since `(a+1) 2^(a+1) > sqrt(k)`. As `a <= log_2 k`, this gives `r(k) <= k + C sqrt(k) log k` for `k >= 3`, after a change of `C`.

## 5. Lower bounds

Let `r` rounds give `up^k`, and `x = r - k`. For a person let `u, d, s` be the numbers of its steps up, down and to the side. Then `u - d = k` and `u + d + s <= r`, so `2d + s <= x`. So each person goes down at most `x/2` times, and since it comes back to its column, it is always over a point at distance at most `s/2 <= x/2` from its home column.

Let `B_t` be the ball of radius `t` in `G`. We count the vertical changes in the columns over `B_(x/2)` between floors in `[-M-r, M+r]`. *Up:* the people with home over 1 on the floors `-M, ..., M` make all their steps up there, so there are at least `(2M+1)k` steps up. *Down:* a person who makes a step down there has its home over `B_x`, on a floor in `[-M-2r, M+2r]`, and makes at most `x/2` of them. So there are at most `|B_x| (2M+4r+1) x/2` steps down. Both numbers are equal. For `M -> infinity`

    k  <=  (x/2) |B_x|.        (4)

As `|B_x| <= (|S|+1)^x`, this gives `x >= c log k` for all `k >= 2`. (For small `k` use that `x >= 1`: if `x = 0`, then (4) gives `k <= 0`.) For the free group `|B_x| = 2 * 3^x - 1`, so `k < x 3^x`. If `k >= 3` and `x <= log_3 k`, then `3^x > k/x >= k/log_3 k`. So in every case `x >= log_3 k - log_3 log_3 k`.

## 6. Amenable groups, and quantum circuits

*Amenable groups.* Suppose that `r` rounds give `up^k`, `k >= 1`. Define `E_t(g)` as in Section 1 of the route of `a-crowd-goes-up-in-five-rounds-or-never`. Vertical changes do not change it, `E_0 = 0`, and `E_r(g) = k`. A horizontal change on the floor `n` can change it only if one of the two people has crossed the line between the floors 0 and 1, so only if `|n| <= r`. So between two neighbouring columns the sum of all changes is at most `r(2r+1)`, and as there, `k |F| <= r(2r+1) |dF|` for all finite `F`. So `G` is not amenable.

*Half of the full speed.* The last inequality says `k <= r(2r+1) h`. If `r(k) <= 2k`, it gives `1 <= 2(4k+1) h`, so `k >= 1/(8h) - 1/4`. In the other direction take `m = 4` and `L = 4 c_4`. By (2), `k = 6L` floors need at most `8(L + 2c_4) <= 12 L = 2k` rounds. By the proof of Lemma 2, `c_4 <= (2l-1)((l+1)(|S|+3)^l + 1)` with `l <= 2 + log 4/log(1 + h/|S|)`. As `h <= |S|`, this `l` is at most a constant times `1/h`, where the constant depends only on `|S|`. So `k <= exp(C/h)`.

*Quantum circuits.* In one round of gates on disjoint pairs of neighbours an operator at one place spreads to places at distance at most 1. So `r` rounds cannot give the shift by `k > r` floors. Changes of places are gates, so over a group that is not amenable the least number of rounds is at least `k` and at most `r(k)`, and the speed is 1. Over an amenable group no circuit of finite depth gives the shift by `k >= 1` floors: the argument in Section 5 of the same route applies to the shift by `k` floors, whose index on `F x Z` is `q^(k|F|)` or its inverse; the automaton called `beta` there has range at most `r + k`. So `k |F| <= (r+k) |N| <= (r+k) (|S|+1)^(2r) |dF|` for all finite `F`, where `N` is the set called so there. Hence `h > 0`, and `G` is not amenable. []
