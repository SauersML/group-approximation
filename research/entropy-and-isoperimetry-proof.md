---
rg: 2
id: entropy-and-isoperimetry-proof
kind: route
title: "Connect the points of a long orbit piece by a cheap tree; isoperimetry bounds the price of the tree, and the tree translates the names of one action into names of the other"
target: entropy-and-isoperimetry
requires: []
---

All logarithms have base 2, and `H(t) = -t log t - (1-t) log(1-t)`. There are at most `2^(N H(k/N))` sequences of `N` answers 0 or 1 with `k` times 1. So such a sequence can be told with `N H(k/N) + 2 log N + 3` bits. We use the notation of the claim page: `T_g x = S_(α(g,x)) x`, `Σ` is a finite symmetric generating set of `Γ` without `e`, and `j` is the profile of `Γ`. The *edges* of an orbit are the pairs `{y, T_s y}`, `s ∈ Σ`. So every orbit is a copy of the Cayley graph of `Γ` with edges `{g, sg}`. For a finite set `C` in an orbit `∂C` is the set of the edges that leave `C`. The function `j` is concave, `j(0) = 0`, unbounded and nondecreasing, and `j(v)/v` is nonincreasing. So

- **(J1)** `|∂C| >= |C|/j(|C|)`;
- **(J2)** `|∂C| >= w/j(w)` for `0 < w <= |C|`;
- **(J3)** `j(a+b) <= j(a) + j(b)`.

**Plan.** We are given the names of a finite partition along the orbits of one action. We want to know the names along the orbits of the other one. For this we need, for a large finite set `C` in an orbit, the places of its points for both actions. If `α(s,y)` is in a fixed finite set `Λ_0`, it is part of the name of `y`. The other values of `α` must be told, and each costs about `log 1/q_s(α)` bits. We do not have to tell all of them, only so many that `C` is connected. Section 1 finds a cheap way to connect.

## 1. Cheap trees

Let `V` be a finite set in an orbit, with the edges inside `V`. Let `w(e) >= 0` be a weight for each edge `e` inside `V`. Let `b(V) = |∂V|`.

**Proposition 1.** *Let `τ > 0`. There are disjoint sets `S_1, ..., S_m` in `V`, subsets `C_i ⊂ S_i`, and for each `i` a tree `R_i` of edges inside `V` with vertex set `C_i`, such that `|S_i| >= τ` and*

    |V \ (C_1 ∪ ... ∪ C_m)|  +  Σ_i w(R_i)   <=   54 ( Σ_e j(w(e)) + b(V) j(τ) ).

*Let also `w_0 > 0`, `τ_* > 0`. Then `τ` can be chosen in `[τ_*, 2τ_*]` such that at most `w_0/τ_*` times the number of all edges inside `V` satisfy `w(e) <= w_0` and leave one of the `S_i`.*

*Proof.* We use the growing clusters of M. Goemans and D. Williamson. At each time `t` in `[0,τ]` the set `V` is divided into *clusters*, and each cluster is *active* or *frozen*. For a set `S` let `y_S` be the time during which `S` was an active cluster. At time 0 the clusters are the connected components of the graph of the edges of weight 0. All are active.

- An edge `e` is *full* when `Σ y_S = w(e)`, where the sum is over all `S` with `e` in `∂S`. When an edge between two clusters becomes full, the two clusters are united, and we keep `e` as a *link*. The union is active if one of the two was active.
- An active cluster `S` is frozen when the sum of all `y_(S')`, `S' ⊂ S`, is `|S|`. (It can become part of an active cluster later.)

If several things happen at the same time, we first unite, in some fixed order, and then freeze. All clusters of all times form a family in which two sets are disjoint or nested. By construction

- **(1.1)** `Σ y_S <= w(e)`, over all `S` with `e` in `∂S`, for each edge `e` inside `V`;
- **(1.2)** `Σ y_(S') <= |S|`, over all `S' ⊂ S`, for each cluster `S`, with equality if `S` was frozen at some time;
- **(1.3)** `Σ y_S <= τ`, over all `S` that contain a given point.

Each cluster has a spanning tree of links and of edges of weight 0; we choose the latter once and for all at time 0. The trees of smaller clusters are parts of those of larger ones.

*The sets.* Let `S_1, ..., S_m` be the clusters that are active at time `τ`. Every `S_i` contains a point `v_i` that never was in a frozen cluster, since an active union has an active part. So by (1.2) `|S_i| >= τ`. Let `R` be the tree of `S_i`. As long as there is a set `Z ⊂ S_i` that was a frozen cluster at some time, and exactly one edge of `R` leaves `Z`, we remove from `R` all points of `Z` and all edges that meet `Z`. The part of `R` inside `Z` is connected, so `R` remains a tree. The point `v_i` always remains. Let `R_i` be the tree at the end, and `C_i` its set of points. If `Z` was a frozen cluster and meets `C_i`, then at least two edges of `R_i` leave `Z`.

*The price in terms of `D = Σ y_S`.* The points outside of all `C_i` lie in clusters that were frozen at some time. The maximal ones among the clusters that were removed, or are frozen at the end, are disjoint. So by (1.2) there are at most `D` such points. All edges of `R_i` with positive weight are full. So

    w(R_i)  =  Σ_S y_S |R_i ∩ ∂S|  =  ∫_0^τ Σ over the active clusters S ⊂ S_i at time t of |R_i ∩ ∂S| dt.

At a time `t` let `k` clusters in `S_i` meet `C_i`, and let `k'` of them be frozen. If we contract each cluster to a point, `R_i` becomes a tree with `k` points. The sum of its degrees is `2k - 2`. The frozen ones have degree at least 2. So the active ones have together at most `2k - 2 - 2k' < 2(k - k')`. So `w(R_i)` is at most `2 Σ y_S` over the `S` in `S_i`. Together the left side in the proposition is at most `3D`.

*The bound for `D`.* We give every edge in `∂V` the weight `τ`. By (1.3) then (1.1) holds for these edges too. Let `y_S > 0`. By (1.1) all edges in `∂S` have positive weight. Call `e` in `∂S` *light for `S`* if `w(e) < |S|`, and *heavy for `S`* otherwise.

First take the sum over all `S` for which at least half of the edges in `∂S` are light. For a light `e` we have `1/|∂S| <= j(w(e))/w(e)` by (J2). So

    Σ y_S  <=  Σ_S (2/|∂S|) Σ_(e light) y_S  <=  2 Σ_e ( j(w(e))/w(e) ) Σ_(S with e in ∂S) y_S  <=  2 Σ_e j(w(e)).

Now let `𝓗` be the family of all other `S`, and let `𝓗_κ`, for an integer `κ`, be the part with `2^κ <= j(|S|) < 2^(κ+1)`. The maximal sets `M` in `𝓗_κ` are disjoint. If `e` is heavy for `M`, then `j(w(e)) >= j(|M|) >= 2^κ`. An edge leaves at most two of the `M`. By (1.2) and (J1)

    Σ over 𝓗_κ of y_S  <=  Σ_M |M|  <=  Σ_M j(|M|) |∂M|  <=  2^(κ+1) Σ_M 2 #{e in ∂M heavy}  <=  2^(κ+3) #{e : j(w(e)) >= 2^κ}.

The sum over all `κ` is at most `16 Σ_e j(w(e))`. Hence `D <= 18 Σ_e j(w(e))`, where the edges in `∂V` contribute `18 b(V) j(τ)`.

*The last claim.* Let `N(t)` be the number of the edges with `w(e) <= w_0` that leave an active cluster at time `t`, for the process that runs until `2τ_*`. While `e` leaves an active cluster, the sum in (1.1) grows at least with speed 1. So `∫ N(t) dt` is at most `w_0` times the number of edges. So `N(t)` is at most `w_0/τ_*` times this number for some `t` in `[τ_*, 2τ_*]`. ∎

## 2. Clusters in the space

Let `q_s`, `s ∈ Σ`, be the probability vectors of the theorem. For each edge we fix in a measurable way one of its two descriptions `(y,s)`, `(T_s y, s^(-1))`, and put `L(e) = 1 + ⌈log 1/q_s(α(s,y))⌉`. By Kraft's inequality there is for each `s` a prefix code for the elements of `Λ` with length at most `L`. For a finite symmetric set `Λ_0` in `Λ` let `w(e) = 0` if `α(s,y)` is in `Λ_0`, and `w(e) = L(e) >= 1` otherwise. By (J3) and the assumption

    D(Λ_0)  =  Σ_s ∫ over {α(s,y) not in Λ_0} of j(1 + ⌈log 1/q_s(α(s,y))⌉) dμ  <  ∞,     and it tends to 0 for Λ_0 -> Λ.

**Corollary 2.** *For every `ε > 0` there is a finite `Λ_0` such that for every `η > 0` there are measurable families of disjoint finite sets `S_i` and `C_i ⊂ S_i` in the orbits, each `C_i` with a tree `R_i` of edges, such that*

- *(a) the complement `Z` of the union of all `C_i` has measure at most `ε`, and the weights of all trees are together at most `ε` (per unit of measure, so this is the integral over the set `Y` of one root `r(C_i)` from each `C_i`);*
- *(b) `μ(Y) <= η`;*
- *(c) the set of the points of some `S_i` with an edge that leaves this `S_i` has measure at most `η`.*

*Proof.* By Ornstein and Weiss the orbit relation is the increasing union of relations with finite classes. So there is a relation `E` with finite classes `V` such that `Σ_s μ{y : T_s y is not in the class of y}` is at most `β`, as small as we like. Apply Proposition 1 to all classes. The two numbers in (a) are at most `54 (D(Λ_0) + β j(2τ_*))`. Choose `Λ_0` with `54 D(Λ_0) <= ε/2`; then `w_0` such that the edges with `w(e) > w_0` have small measure; then `τ_*` large, with `1/τ_* <= η` and `w_0|Σ|/τ_*` small; then `β`. ∎

This also holds, with the same proof, for a free action on another space that is an extension of `T` and has the same function `α`.

## 3. Codes

*A picture* of a finite set `C` in an orbit, with a root `r` in `C`, for one of the actions `A = T, S` and a finite partition `Q`, is the set of all `(δ, Q(A_δ r))` with `A_δ r` in `C`. All codes are prefix codes.

**Lemma 3.** *Let `𝒞` be a measurable family of disjoint finite sets in the orbits, with roots `r(C)`, let `Y` be the set of the roots, `Z` the complement of the union, `η = μ(Y) <= 1/2`. Let `P` be a finite partition and `A` one of the two actions. Suppose that to each `C` a word of a fixed prefix-free set is assigned, of length `ℓ(C)`, that determines the rooted picture of `C` for `A` and `P`. Then*

    h(A,P)  <=  ∫_Y ℓ(C) dμ + H(η) + μ(Z)(1 + log|P|).

*Proof.* Let `F` be a finite set in the group of `A`, and `x` in `X`. We describe the names `P(A_f x)`, `f ∈ F`. We tell for which `f` the point `A_f x` is the root of a `C` that is contained in `{A_f x : f ∈ F}`; then the codes of these `C`, in a fixed order of `F`; then the names of all other points, one after the other. The first part costs at most `|F| H(k/|F|) + 2 log|F| + 3` bits, if there are `k` such roots; the mean of `k/|F|` is at most `η`. The mean of the total length is at least the entropy of the names, and this is at least `|F| h(A,P)`. Since `H` is concave, and increasing up to `1/2`, the mean divided by `|F|` is at most the right side of the lemma plus an error that tends to 0 if `F` becomes more and more invariant, because then for most `x` most points outside of `Z` lie in sets `C` contained in `{A_f x}`. ∎

**Lemma 4.** *Let `U` be a free action of a countably infinite amenable group `Δ` on `(X,μ)`, `Q` a finite partition, `ε > 0`. There is a free action `Ũ` on a space `X̃ = X × Ω`, `Ũ_δ (x,ω) = (U_δ x, U'_δ ω)`, and a partition of `X̃` into finite sets `B` in the orbits of `Ũ`, with at most `N_1` points each and roots of total measure at most `ε`, such that the rooted pictures for `Ũ` and `Q` have a code with finitely many words and with mean length `∫_(roots) ℓ(B) <= h(U,Q) + ε`.*

*Proof.* Let `ε' > 0`. By Ornstein and Weiss there is a number `r`, depending on `ε'` only, such that for suitable finite sets `F_1, ..., F_r` in `Δ`, all as invariant as we like, every free action of `Δ` has sets `A_1, ..., A_r` for which the sets `F_k ω`, `ω ∈ A_k`, `k <= r`, cover all but the measure `ε'` and contain disjoint subsets of size at least `(1-ε')|F_k|`. Let `U'` be a Bernoulli shift of `Δ` on `Ω`, and take such sets `A_k` in `Ω`. For `(x,ω)` with `ω ∈ A_k` let `B` be the disjoint subset of `F_k (x,ω)`, and let the other points be single sets `B`; for these we tell the name. (A point can belong to several `A_k`; then it is the root of several `B`, and all integrals over roots are sums over the `B`. The root may lie outside of `B`; the picture is defined in the same way.) One bit says whether `B` is a single point. To describe another `B` we tell `k`, the subset of `F_k`, and the names `Q(U_f x)`, `f ∈ F_k`. As `x` and `ω` are independent, the names have the law that they have on `(X,μ)`. So with the code of Shannon the last part has the mean length at most `H(∨ over f in F_k of U_f^(-1) Q) + 1 <= |F_k| (h(U,Q) + ε') + 1`. The second part costs at most `|F_k| H(ε') + 1` bits, the first one at most `log r + 2`. The sum of all `μ'(A_k)|F_k|` is at most `1/(1-ε')`. If `ε'` is small and then all `F_k` are large, the claim follows. ∎

## 4. The proof of the theorem

The orbits are infinite, so `Λ` is infinite. And `Λ` is amenable, since it has a free action that preserves a probability measure and has a hyperfinite orbit relation. So both entropies are defined, and Section 3 applies to both groups. Let `U` be one of the two actions, and `A` the other one. We show `h(A) <= h(U)`. Let `P` be a finite partition of `X` and `ε > 0`. Take `Λ_0` from Corollary 2, and let `Q` be the partition that tells `P(x)` and for each `s ∈ Σ` the value `α(s,x)` if it is in `Λ_0`, and `*` if not. Take `X̃`, `Ũ` and the sets `B` from Lemma 4 for `U`, `Q`, `ε`.

*The other action on `X̃`.* If `U = S`, let `T̃_g (x,ω) = S̃_(α(g,x)) (x,ω)`. If `U = T`, let `β(λ,x)` be the element with `S_λ x = T_(β(λ,x)) x`, and `S̃_λ (x,ω) = T̃_(β(λ,x)) (x,ω)`. By the cocycle identities these are free actions, they preserve the measure, `T̃` and `S̃` have the same orbits and the function `α(g,x)`, and they are extensions of `T` and `S`. The partitions `P` and `Q` depend on `x` only. So `h(T̃,P) = h(T,P)` and so on. We write `T, S, X` for `T̃, S̃, X̃` from now on.

*The clusters.* The numbers `N_1`, and the code words for the `B`, are now fixed. Take the sets `S_i`, `C_i` of Corollary 2 for a very small `η`. For most points `x` the set `B(x)` that contains `x` lies in `{T_g x : |g| <= n}`, for some `n`. Let `X''` be the set of all `x` in some `S_i` for which `B(x)` is not contained in this `S_i`. If `x` is in `X''` and `B(x)` lies in the ball of radius `n`, then there is a way of length at most `n` from `x` that leaves `S_i`. So by (c) `X''` has a measure as small as we like, if first `n` is large and then `η` small. Let `X'` be the union of all `B` that meet some `S_i` and are not contained in it. Each of them contains a point of `X''` and has at most `N_1` points. So `μ(X') <= N_1 μ(X'')`, and this is as small as we like too, also after multiplication with fixed numbers that depend on `N_1` and the code words.

*Description of one `C = C_i`.* Let `𝓑` be the set of all `B` that meet `C`, `m` their number and `W` their union. The tree `R = R_i` connects `C`. So we can choose `m - 1` edges of `R` that connect the `B` in `𝓑` like a tree. We begin with the `B` that contains the root of `C`, and go through this tree in depth first order. The edges that go out from one `B` are ordered like the pairs `(y,s)`, and the depth first order follows this order; inside a `B` the points are ordered by a fixed enumeration of the group of `U`. For each `B` there is a first point, by which we enter it. For the first `B` this is the root of `C`. We write down the number `m`, with `2 log m + 3` bits, and then:

1. the code words of the `B` in `𝓑`, in this order;
2. for all points `y` of `W`, in this order, 0 or 1 for each of the following questions: is `y` outside of `C`? is `y` the first point of its `B`? and for each `s`: is `(y,s)` one of the `m - 1` edges, on the way from `B` to a later one? is `(y,s)` the fixed description of an edge of `R` of positive weight?
3. for the edges of `R` of positive weight, in this order, the code word of `α(s,y)`.

*This determines the pictures of `C` for both actions and `P`.* Each code word gives the picture of `B` for `U` and `Q`. For an edge `(y,s)` of the `m-1` edges the point `T_s y` is the first point of the next `B`. If `U = T`, its place is known. If `U = S`, we have `T_s y = S_λ y` with `λ = α(s,y)`, and `λ` is known from `Q(y)` or from part 3. (If the edge was described as `(T_s y, s^(-1))`, we know `λ^(-1)`.) So we know the picture of `W` for `U` and `Q`, and the set `C`. Now we look at all edges `(y,s)` with both ends in `C` for which `α(s,y)` is in `Λ_0`, which we see in `Q(y)`, and at those of part 3. For them we know `s` and `α(s,y)`, and so the step from `y` to `T_s y` in both groups. These edges contain `R`, so they connect `C`. (If `U = S`, we find the point `T_s y = S_λ y` in the picture for `S`; if `U = T`, in the picture for `T`.) So we know the places of all points of `C` for both actions, and `P`.

*The length.* We take the integral over the roots of all `C_i`. Outside of `X'` a set `B` meets at most one `C_i`, and always at most `N_1` of them. So part 1 has the length at most `h(U,Q) + ε + ε`. In part 2 there are `(2 + 2|Σ|)|W|` answers, together at most `(2 + 2|Σ|)(1 + ε)`. The number of answers 1 is at most: the points of `W` outside of `C`, together at most `μ(Z) + ε <= 2ε`; the first points and the `m - 1` edges, together at most `2(ε + ε)`; the edges of positive weight, at most `ε`, since `w(e) >= 1` for them. As `H` and `log` are concave, and the roots have measure at most `η`, part 2 costs at most `(2 + 2|Σ|)(1 + ε) H(7ε) + ε`, for small `ε` and then small `η`. Part 3 costs at most the weights of the trees, `ε`. The numbers `m` cost at most `η(2 log(1/η) + 3)`, since the mean of `m` over the roots is at most `2ε/μ(Y)` and `log` is concave; this tends to 0 with `η`. So the mean length is at most

    h(U,Q) + κ(ε),     with κ(ε) -> 0 for ε -> 0, where κ depends on |Σ| only.

*The end.* By Lemma 3 for the sets `C_i` and the action `A`

    h(A,P)  <=  h(U,Q) + κ(ε) + H(η) + ε(1 + log|P|)  <=  h(U) + κ(ε) + H(η) + ε(1 + log|P|).

`ε` and `η` are arbitrary. So `h(A,P) <= h(U)` for every finite partition `P`. ∎

## 5. The two special cases

*Shannon's condition.* Take `q_s = p_s`, the law of `α(s,·)`. Since `j(v) <= v` (`|∂C| >= 1`, and `j` is the smallest concave function), finite entropy of the `α(s,·)` is enough.

*The moment condition.* Let `Λ` be finitely generated and `V(r)` the number of its elements of length at most `r`. Let `q(λ) = c/(V(|λ|)(1+|λ|)²)`. The sum over the elements of length `r` is at most `c/(1+r)²`, so `q` is a probability vector for a suitable `c`, up to adding mass at `e`. As `V(r) >= r + 1`, `log 1/q(λ) <= 3 log V(|λ|) + log 1/c`. By (J3) `j(log 1/q(λ)) <= 3 j(log V(|λ|)) + j(log 1/c)`. So it is enough that `j(log V(|α(s,·)|))` is integrable. Since `V(a + b) <= V(a)V(b)`, a constant inside does not matter: `log V(|λ|) <= C ( log V(|λ|/C) + log V(1) )` for integers `C >= 1`.
