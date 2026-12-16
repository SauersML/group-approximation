---
rg: 2
id: optimal-cayley-colourings-encode-all-sfts-proof
kind: route
title: "Cliques along Z make each colour class a function, and generic numbers make the allowed differences spell out letters and rules"
target: optimal-cayley-colourings-encode-all-sfts
requires: []
---

**Setting.** `G` is a group with a finite symmetric generating set `S`, `1` not in `S`. `A` is a finite nonempty alphabet, `m = |A|`. For each `s` in `S` there is a set `P_s` of pairs of letters, and `(a,b) in P_s` if and only if `(b,a) in P_{s^{-1}}`. Put

    X   = { x : G -> A  |  (x(g), x(gs)) in P_s  for all g in G, s in S },
    X^- = { x : G -> A  |  (x(gs), x(g)) in P_s  for all g in G, s in S }.

`G` acts on both by `(g_0 x)(g) = x(g_0^{-1} g)`.

## 1. The numbers

Let `k = 17^{6m}` and `N = 6k`. As `6` and `k` have no common divisor, `Z/N = Z/6 x Z/k`. We write elements of `Z/N` as pairs `(u,y)`. Number the `6m` elements of `A x Z/6` from `0` to `6m-1`, and let `x_i = 17^i in Z/k` for the element with number `i`.

**(Gen)** *If `c_i` are integers with `sum |c_i| <= 8` and `sum c_i x_i = 0` in `Z/k`, then all `c_i` are `0`.* Indeed, the integer `sum c_i 17^i` has absolute value at most `8 · 17^{6m-1} < k`, so it is `0`. If some `c_i` were not `0`, take the smallest such `i`; then `17` divides `c_i`, but `|c_i| <= 8`.

So an equation between sums of the `x_i` with at most 8 terms altogether holds in `Z/k` only if it holds formally, in the free abelian group on the symbols `x_i`. Below, "formally" refers to this. For `c = sum c_i x_i` we write `|c| = sum |c_i|`.

Put `ξ(a,u) = (u, x_{a,u})` in `Z/N`, and

    M_a     = { ξ(a,u) : u in Z/6 },
    δ       = { ξ(a,u') - ξ(a,u) : a in A, u != u' },
    Δ_s     = { ξ(b,u') - ξ(a,u) : (a,b) in P_s,  u, u' in Z/6 }.

So `-δ = δ` and `-Δ_s = Δ_{s^{-1}}`.

**Lemma 1.** Let `K` be a subset of `Z/N` with exactly one point `(u, h(u))` above each `u in Z/6`, such that all differences of two different points of `K` lie in `δ`. Then `K = t + M_a` or `K = t - M_a` for some `t in Z/N`, `a in A`.

*Proof.* Let `v` be one of the five nonzero elements of `Z/6`. By assumption there are `a_v` and `p_v` with

    h(v) - h(0) = x_{H(v)} - x_{L(v)},     L(v) = (a_v, p_v),   H(v) = (a_v, p_v + v).

Let `v != v'` be nonzero. Then

    h(v') - h(v) = x_{H(v')} + x_{L(v)} - x_{L(v')} - x_{H(v)},

and this has to be `x_β - x_α` with `β != α`. By (Gen), with at most 6 terms, the identity is formal. If `L(v) != L(v')` and `H(v) != H(v')`, then no positive term on the right side of the display cancels a negative one, since also `H(v') != L(v')` and `L(v) != H(v)`; then the right side has `|·| = 4`, but `|x_β - x_α| = 2`. So `L(v) = L(v')` or `H(v) = H(v')`. Not both, because `x_β - x_α` is not `0`.

Suppose `H(v) = H(v')` for one pair. Let `v''` be a third nonzero element. If `L(v'') = L(v)`, then `H(v'') != H(v) = H(v')`, so `L(v'') = L(v')`, hence `L(v) = L(v')`, a contradiction. So `H(v'') = H(v)`. Therefore either all `L(v)` are equal, or all `H(v)` are equal.

- *All `L(v)` are equal to `(a,p)`.* Then `h(v) = f + x_{a,p+v}` with `f = h(0) - x_{a,p}`, for all `v`, also for `v = 0`. So `K = (-p, f) + M_a`.
- *All `H(v)` are equal to `(a,q)`.* Then `L(v) = (a, q-v)` and `h(v) = f - x_{a,q-v}` with `f = h(0) + x_{a,q}`, for all `v`. So `K = (q, f) - M_a`. ∎

**Lemma 2.** Let `s in S`, `t, t' in Z/N`, `a, b in A`. (The proof works for any set of pairs in place of `P_s`.)

- (i) All differences `κ' - κ` with `κ in t + M_a`, `κ' in t' + M_b` lie in `Δ_s` if and only if `t = t'` and `(a,b) in P_s`.
- (ii) All differences `κ' - κ` with `κ in t - M_a`, `κ' in t' - M_b` lie in `Δ_s` if and only if `t = t'` and `(b,a) in P_s`.
- (iii) It never happens that all differences between a set `t + M_a` and a set `t' - M_b`, taken in one of the two orders, lie in `Δ_s`.

*Proof.* The "if" parts of (i) and (ii) are clear: `ξ(b,u') - ξ(a,u)`, and `-ξ(b,u') + ξ(a,u)`. Now let all differences lie in `Δ_s`. Let `t' - t = (e, w)`.

(i) For all `u, u'` the element `w + x_{b,u'} - x_{a,u}` of `Z/k` is of the form `x_β - x_α` (here `β = α` is possible). Fix one pair `u, u'`; so `w` is the value of a formal sum `ŵ` with `|ŵ| <= 4`. For any other pair the equation has at most `4 + 2 + 2 = 8` terms, so it holds formally with `ŵ`. At most 4 symbols occur in `ŵ`, and there are 6 symbols `x_{b,·}` and 6 symbols `x_{a,·}`. So we can choose `u', u` such that `x_{b,u'}` and `x_{a,u}` do not occur in `ŵ` and are different. Then `|ŵ + x_{b,u'} - x_{a,u}| = |ŵ| + 2`, and this is at most 2. So `ŵ = 0` and `w = 0`. For this pair, `x_{b,u'} - x_{a,u} = x_β - x_α` is not `0`, so `β = (b,u')` and `α = (a,u)`. The difference in `Δ_s` is thus `ξ(b,u') - ξ(a,u)` with `(a,b) in P_s`, and its first coordinate `u' - u` equals `e + u' - u`. So `e = 0` and `t = t'`.

(ii) Apply (i) to the negatives: `-κ'` runs through `-t' + M_b` and `-κ` through `-t + M_a`, and all differences `(-κ) - (-κ') = κ' - κ` lie in `Δ_s`. So `t = t'` and `(b,a) in P_s`.

(iii) As in (i), a formal sum `ŵ` with `|ŵ| <= 4` would satisfy: `ŵ - x_{b,u'} - x_{a,u}` (or `ŵ + x_{b,u'} + x_{a,u}`) is of the form `x_β - x_α` for all `u, u'`. Choose `u, u'` such that the two symbols are different and do not occur in `ŵ`. Then two symbols have the same coefficient `-1` (or `1`), which does not happen in `x_β - x_α`. ∎

## 2. The graph

Let `Γ = G x Z`, written `(g,n)`, and

    T = { (1,n) : |n| < N,  n mod N not in δ ∪ {0} }  ∪  { (s,n) : s in S, |n| < N,  n mod N not in Δ_s }.

`T` is finite, symmetric, and does not contain `1`. It generates `Γ`: above each `u in Z/6`, the set `δ` has at most `6m` points and `Δ_s` at most `6m^2` points, and `6m^2 < k`. So `T` contains some `(1,n)` with `n = 1` mod `6`, it contains `(1,6)` since the points of `δ` do not lie above `0`, and it contains some `(s,n)` for each `s in S`.

**Proposition.** `χ(Cay(Γ,T)) >= k`.

(a) For `x in X` or `x in X^-` and `t in Z/N` put `K_g = t + M_{x(g)}`, respectively `K_g = t - M_{x(g)}`. Then `{ (g,n) : n mod N in K_g }` contains no edge, and for fixed `x` the `k` sets with `t = (0,j)`, `j in Z/k`, form a proper colouring with `k` colours.

(b) In every proper colouring with `k` colours, the set of points of each colour is of the form described in (a), with a unique sign, a unique `t` and a unique `x`.

(c) So `χ(Cay(Γ,T)) = k` if and only if `X ∪ X^-` is not empty. For each colour `j` the map that sends a `k`-colouring to the `x` of its colour `j` is a continuous map to the disjoint union of `X` and `X^-`; it commutes with `G`, and `Z` acts trivially on the target.

*Proof.* The points `(g, n), (g, n+6), ..., (g, n+6(k-1))` are joined to each other: the differences `6i` with `0 < |i| < k` satisfy `|6i| < N`, are not `0` modulo `N`, and lie above `0 in Z/6`, so they are not in `δ`. So `χ >= k`.

(a) Two different points of the set above the same `g` have a difference `n` with `n mod N in δ ∪ {0}`, so they are not joined. For points above `g` and `gs` the difference modulo `N` lies in `Δ_s` by the easy direction of Lemma 2, so they are not joined. (For `x in X^-` this is part (ii): `(x(gs), x(g)) in P_s`.) The sets `(0,j) + M_a`, `j in Z/k`, form a partition of `Z/N`, and so do the sets `(0,j) - M_a`.

(b) Let a proper `k`-colouring be given. Each clique `(g, n + 6i)`, `0 <= i < k`, contains each colour exactly once. Compare the cliques that start at `n` and at `n+6`: the points `(g,n)` and `(g,n+N)` have the same colour. So the colouring has period `N` in the direction `Z`. Fix a colour, and let `K_g` be the set of `n mod N` such that `(g,n)` has this colour. It has exactly one point above each `u in Z/6`. If two different points of `K_g` had a difference outside `δ`, this difference would have a representative `n` with `|n| < N`, and by periodicity there would be an edge between two points of the same colour. So Lemma 1 applies: `K_g = t_g ± M_{x(g)}`. In the same way all differences between `K_g` and `K_{gs}` lie in `Δ_s`. By Lemma 2 the sign and `t_g` are the same at `g` and `gs`, hence everywhere, as `S` generates `G`; and `x in X` if the sign is `+`, `x in X^-` if it is `-`. For uniqueness, let one set `K` be written in two ways, with data `(±, t, a)` and `(±, t', b)`. All differences of points of `K` have the form `ξ(a,u') - ξ(a,u)`, by the first way of writing it. So they lie in the set `Δ` that belongs to the rule `{(a,a)}`. Lemma 2, used for this rule, with `K` written in the first way on one side and in the second way on the other, gives equal signs by (iii), and `t = t'` and `a = b` by (i) or (ii).

(c) The first statement follows from (a) and (b). The letter `x(g)` and the sign depend only on the colours of the points `(g,n)`, `0 <= n < N`, so the map is continuous. A translation by `(g_0, n_0)` moves the colour class with data `(±, t, x)` to the one with data `(±, t + n_0, g_0 x)`. ∎

## 3. Part 1: amenability

*`G` amenable.* Then `G x Z` is amenable. For each `T` the space of optimal colourings is compact and not empty, and the group acts on it by homeomorphisms. So there is an invariant probability measure.

*`G` not amenable.* There is a finite symmetric generating set `S_1` that contains `1`, with `|F S_1| >= 2|F|` for all finite subsets `F` of `G` (Følner's criterion gives a finite set `K` that contains `1` and generates `G`, and an `ε > 0`, with `|FK| >= (1+ε)|F|` for all `F`; take a high power of `K ∪ K^{-1}`). By the marriage theorem for infinite, locally finite bipartite graphs, there is for each `g` a set `O(g)` of two elements of `S_1` such that the two-element sets `g O(g)` are pairwise disjoint. We say that `g` *sends* to `gp` for `p in O(g)`. Each `g` sends to two points, and each point receives at most once.

This is a nearest neighbour subshift. Let `S = S_1 \ {1}`. A letter is a pair `(O, r)`, where `O` is a two-element subset of `S_1` and `r` is an element of `S_1` or the sign `∅`, such that `1 in O` if and only if `r = 1`. The meaning of `r = p` at the point `h` is that `h` receives from `h p^{-1}`; `∅` means that it receives nothing. The rule for `s in S`: the pair `((O,r), (O',r'))` is in `P_s` if and only if

    ( s in O  ⟺  r' = s )   and   ( s^{-1} in O'  ⟺  r = s^{-1} ).

Exchanging the two letters gives the rule for `s^{-1}`. The sets `O(g)` from above give a point of `X`. So `X` is not empty.

- *Let `x = (O,r) in X`.* If `g` sends to `h = gs`, then `r(h) = s`; for `s in S` this is the rule, for `s = 1` it is the condition on letters. So each `h` receives from at most one point, namely `h r(h)^{-1}`.
- *Let `x = (O,r) in X^-`.* Then for all `g` and `s in S`, with `h = gs`: `s in O(h)` if and only if `r(hs^{-1}) = s`. Now let `h` send to `h p^{-1}` for `p in O(h)`. Each point `g` receives only from `g r(g)`, so at most once. (For `p = 1` this is again the condition on letters.)

In both cases each point sends to exactly two points, and receives from at most one. Suppose there is a `G`-invariant probability measure on `X`, or on `X^-`. Let `f(g,h)` be the probability that `g` sends to `h`. Then `f(g_0 g, g_0 h) = f(g,h)`, and

    2 = sum_h f(1,h) = sum_h f(h^{-1},1) <= 1,

a contradiction. So neither `X` nor `X^-` has a `G`-invariant probability measure, and neither has their disjoint union.

Take the graph of Section 2 for this `X`. By (c), `χ = k`. A `G`-invariant probability measure on the optimal colourings would be mapped by the map of (c), for any one colour, to a `G`-invariant probability measure on the disjoint union of `X` and `X^-`. So there is none. ∎

## 4. Parts 2 and 3: the group `Z^3`

Let `G = Z^2`, `S = {±e_1, ±e_2}`, and let `A` be a finite set of Wang dominoes (unit squares with coloured sides, not to be turned). Let `P_{e_1}` be the set of pairs `(a,b)` such that `b` fits to the right of `a`, `P_{e_2}` the set of pairs such that `b` fits on top of `a`, and `P_{-e_i}` the reversed sets. Then `X` is the set of tilings of the plane with `A`. The map `x ↦ (g ↦ x(-g))` is a bijection from `X^-` to `X`: if `(x(g+s), x(g)) in P_s` for all `g`, then `y(g) = x(-g)` satisfies `(y(g'), y(g'+s)) in P_s`, with `g' = -g-s`. So `X ∪ X^-` is not empty if and only if `A` tiles the plane.

*Part 2.* `T` and `k` are computed from `A`, and `χ(Cay(Z^3,T)) = k` if and only if `A` tiles the plane. An algorithm that computes `χ` would solve the domino problem, against Berger's theorem. For `Z^d` with `d > 3` let `G = Z^{d-1}`, with the same rules for `±e_1, ±e_2` and with all pairs allowed for the other generators; each horizontal plane then carries a tiling, so again `X ∪ X^-` is not empty if and only if `A` tiles the plane.

*Part 3.* Let `A` be a set of dominoes that tiles the plane but has no tiling with a nonzero period. (For dominoes this is the same as having no tiling with two independent periods.) Let `(v,n)` be a period of a `k`-colouring of `Cay(Z^3,T)`. Then the translation by `(v,n)` maps each colour class to itself. By the last line of the proof of the Proposition and the uniqueness in (b), the `x` of this class satisfies `v + x = x`, that is, `x(g - v) = x(g)` for all `g`. If `x` is in `X^-`, then `g ↦ x(-g)` is a tiling with the period `-v`. So `v = 0` in both cases. So all periods lie in `0 x Z`; by the uniqueness of `t` they are exactly the multiples of `(0,N)`.

Now let `A` be a set of dominoes that tiles the plane but has no computable tiling. If a `k`-colouring of `Cay(Z^3,T)` were computable, then so would be the `x` of one of its colours, because `x(g)` is found from the colours of the points `(g,n)`, `0 <= n < N`. By the bijection above there would be a computable tiling. ∎
