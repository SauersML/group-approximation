---
rg: 2
id: giants-grow-without-jumps-if-cuts-are-thick-proof
kind: route
title: "Big clusters that are not mainly one giant touch each other in many places, whatever their size, so they unite faster than their number allows"
target: giants-grow-without-jumps-if-cuts-are-thick
requires: []
---

Notation and statements are those of the claim page.

## Proof

Always `r ≥ t_0`, time is measured by `log t`, and `c_e = min(1, r w_e)` is the *weight* of the edge `e` at time `r`. For a set `C` of vertices let `c(∂C)` be the total weight of the edges between `C` and the rest. `Y_ℓ(t)` is the number of vertices in clusters with at least `ℓ` vertices, so `E Y_ℓ = n p_ℓ`. It does not decrease with `t`.

### 1. Counting clusters

Let `W(t)` be the sum of `w_(xy)` over all pairs in different clusters of `G(t)`. The number of clusters falls by one at rate `W(t)`, and by less than `n` in all; and `W` does not increase. So `t E W(t) ≤ ∫_0^t E W(u) du ≤ n`:

`t E W(t) ≤ n` for all `t`, and the mean number of unions between the times `s < t` is at most `n log(t/s)`. **(1)**

One union changes `Y_ℓ` by at most `2ℓ`. Hence `0 ≤ p_ℓ(t) - p_ℓ(s) ≤ 2ℓ log(t/s)`. **(2)**

The inequality of Efron and Stein, together with `1 - e^(-t w_e) ≤ t w_e`, gives `Var Y_ℓ(t) ≤ t E Σ_e w_e (change of Y_ℓ if e is opened)²`, with the sum over the closed edges between different clusters. So by (1)

`Var( Y_ℓ(t)/n ) ≤ 4ℓ²/n`. **(3)**

### 2. A cluster has few closed edges around it

*For every vertex `x` and `b = c(∂C_x(r))`: `E (b - 2|C_x(r)|)^+ ≤ 2`.* **(4)**

Explore the cluster of `x`: look at the edges between the part found so far and the other vertices, one after the other, and add a vertex when an open edge is found. An edge of weight `c` is closed with probability at most `e^(-c)`. Let `Z` be `exp(half the weight of the closed edges seen) · 2^(-number of open edges seen)`. One step multiplies the mean of `Z` by at most `e^(-c) e^(c/2) + (1-e^(-c))/2 ≤ 1`, since `1-e^(-c) ≤ 2(1-e^(-c/2))`. At the end all edges around `C_x` have been seen closed, and `|C_x|-1` open ones have been found. So `E exp( b/2 - |C_x| log 2 ) ≤ 1`, and (4) follows from `2 log 2 < 2` and `P( b - 2|C_x| ≥ 2u ) ≤ e^(-u)`.

### 3. Big clusters touch each other

Let `R` and `ℓ > 2R` be given. Call a cluster *big* if it has at least `ℓ` vertices, *small* if it has at most `R`, and *middle* otherwise. Let `B_ℓ(r)` be the total weight at time `r` of the edges between different big clusters.

**Lemma.** Let `0 < ρ, p ≤ 1`. There are `ε_0 > 0` and `R_0`, and for every `R ≥ R_0` a number `c_1 > 0`, which do not depend on `ℓ`, `r` and `n`, such that for all large `n`, all `r ≥ t_0` and `ℓ > 2R` the following holds. If

`P( Y_ℓ(r) - |C_1(r)| ≥ ρn ) ≥ p` and `E( Y_(R+1)(r) - Y_ℓ(r) ) ≤ ε_0 n`,

then `E B_ℓ(r) ≥ c_1 n`.

*Proof.* Let `β = min(β(ρ/8), 1)`, `p_0 = p/4`, `ε_0 = pβ/128`, `R_0 = 128/(pβ)`. Let `H = G(r)`.

**Labels.** Give each big cluster the label 1 or 2 by a fair coin, independently. `M_1` and `M_2` are the unions of the big clusters with label 1 and 2. *With probability at least `p_0` both have at least `ρn/8` vertices.* Let the first event of the Lemma happen. Then `Y_ℓ(r) > 0`, so the largest cluster is big. If the largest cluster has at least `ρn/4` vertices, then with probability at least 1/2 at least half of the remaining big clusters, counted by vertices, get the other label. If not, the big clusters can be divided into two groups with at least `ρn/4` vertices each; with probability at least 1/4 at least half of the first group gets label 1 and at least half of the second group label 2.

**A flow.** By (4), the edges around middle clusters have a mean total weight of at most `2 E(Y_(R+1) - Y_ℓ) + 2n/R`: each middle cluster `C` contributes `2|C|` and an excess, and the excess is the sum over `x` in `C` of `(c(∂C) - 2|C|)^+/|C|`, with `|C| > R`. So this total weight is more than `βn/2` with probability at most `(2ε_0 + 2/R)(2/β) ≤ p_0/4`. By (1) the total weight `Q` of all edges between different clusters is more than `4n/p_0` with probability at most `p_0/4`. So with probability at least `p_0/2` the pair of `H` and the labels is *good*: `M_1` and `M_2` have at least `ρn/8` vertices, middle clusters have at most the weight `βn/2` around them, and `Q ≤ 4n/p_0`.

Let it be good. Consider the network whose nodes are `M_1`, `M_2` and the small clusters, with the closed edges between different nodes; the capacity of an edge is its weight. Let `S` be the union of `M_1` and some small clusters. By (E), and since weights do not decrease with time, `S` has at least the weight `βn` around it, and at most `βn/2` of it leads to middle clusters. So every cut between `M_1` and `M_2` in this network has at least the capacity `βn/2`. Hence there is a flow `f` from `M_1` to `M_2` of value `v ≥ βn/2` with `f ≤ c`. We may take it without circles. Let `F(q)` be the flow through a node `q`. The flow is a sum over chains `P = (e_1, …, e_j)` from `M_1` through different small clusters `q_1, …, q_(j-1)` to `M_2`, with

`f(P) = f(e_1) · f(e_2)/F(q_1) · … · f(e_j)/F(q_(j-1))`.

Let `h` be the smallest whole number with `h ≥ 32/(p_0 β)`.

- `Σ_P f(P) · (length of P) = Σ_e f(e) ≤ Q ≤ 4n/p_0`. So chains of more than `h` edges carry at most `βn/8`.
- There are at most `n` small clusters. So chains through some `q` with `F(q) < β/8` carry at most `βn/8`.

The other chains carry at least `βn/4`, and for them `Π c(e_i) ≥ Π f(e_i) = f(P) Π F(q_i) ≥ (β/8)^h f(P)`. So

`Σ_(P with at most h edges) c(e_1) ⋯ c(e_j) ≥ (β/8)^h βn/4`. **(5)**

**Opening all edges of a chain but the last.** Let `P` be such a chain, and `H' = H ∪ {e_1, …, e_(j-1)}`. Since `e_1, …, e_(j-1)` are closed in `H`, `P(G(r) = H') = P(G(r) = H) Π_(i<j) (e^(r w(e_i)) - 1) ≥ P(G(r) = H) Π_(i<j) c(e_i)`. In `H'` one big cluster of `M_1` has grown by `q_1, …, q_(j-1)`, and nothing else has changed. So the big clusters of `H'` correspond to those of `H`; we give them the same labels, which have the same probability. And `e_j` is a closed edge between two different big clusters of `H'`.

*How often is a pair of `H'` and `e_j` reached?* Let `y` be the end of `e_j` in the enlarged cluster `K'`. The edge `e_(j-1)` is a bridge of `K'` that cuts off a part with at most `R` vertices which contains `y`. For two such bridges one of the parts contains the other strictly, since `K'` has more than `2R` vertices. So there are at most `R` possibilities for `e_(j-1)`. Take this edge away. In the same way there are at most `R` possibilities for `e_(j-2)`, which cuts off a part that contains the end of `e_(j-1)`; and so on. So a given `H'` with its labels, `e_j` and `j` come from at most `R^h` chains. (The labels say which end of `e_j` is `y`: the one in a cluster with label 1.)

Take the mean of (5) over all good pairs. This gives

`(p_0/2) (β/8)^h βn/4 ≤ h R^h E B_ℓ(r)`. ∎

**How long this can last.** Let `ℓ > 1`. When a big cluster arises from two clusters that are not big, at least `ℓ` vertices are in a big cluster for the first time. So at most `n/ℓ` big clusters ever arise in this way, and there are at most `n/ℓ` unions of two big clusters in all. These happen at rate at least `B_ℓ(r)/r`, since closed edges have no memory and `c_e ≤ r w_e`. Hence, if `E B_ℓ(r) ≥ c_1 n` for all `r` in `[s,s']`, then

`c_1 log(s'/s) ≤ 1/ℓ`. **(6)**

### 4. There is no jump

By (2), every subsequence has a further subsequence along which `p_(ℓ,n)(t)` converges for all `ℓ` and `t > 0`, to functions `p_ℓ(t)` that are continuous in `t` and nondecreasing. Let `g(t) = inf_ℓ p_ℓ(t)`. It is nondecreasing, and continuous from the right as an infimum of continuous functions. *Claim: `g` is also continuous from the left at every `t_* > t_0`.*

Suppose that `δ = g(t_*) - g(t_*-) > 0`. Apply the Lemma with `ρ = δ/2` and `p = 1/2`; this gives `ε_0` and `R_0`. Let `ε = min(δ/16, ε_0/7)`. Take `R ≥ R_0` with `p_R(t_*) ≤ g(t_*) + ε`. This fixes `c_1`. Let `A = 3/c_1` (we may take `A > ε`), and `q = e^(-4A/ε)`. All this does not depend on the numbers `κ` that follow. In the following `n` is large, depending on everything else.

**(i) Shortly before `t_*` most vertices of the future giant are in clusters of size at least `ε/κ`.** Let `0 < κ ≤ 1`, `s = t_* e^(-κ)` and `ℓ_2 ≥ 1/κ`. By (1) there are on average at most `κn` unions between `s` and `t_*`. So the clusters with at least `ℓ_2` vertices at time `t_*` consist of at most `κn + n/ℓ_2 ≤ 2κn` clusters of time `s`, on average. Those with fewer than `ε/κ` vertices contain at most `2εn` vertices together. Since `p_(ℓ_2)(t_*) ≥ g(t_*)`, we get in the limit, for the smallest whole number that is at least `ε/κ`: `p_(ε/κ)(s) ≥ g(t_*) - 2ε`.

**(ii) On some scale they are even in clusters of size at least `A/κ`.** Let `κ_i = κ_0 (ε/A)^i` for `i = 0, 1, …, m-1`, with `m > 1/(qε)` and a small `κ_0`. The intervals `[ε/κ_i, A/κ_i)` are disjoint. Let `s_i = t_* e^(-κ_i)`. By (1) the clusters `C` at time `s_i` satisfy `Σ_C s_i w(∂C) = 2 s_i W(s_i)`, with mean at most `2n`, where `w(∂C)` is the total rate of the edges around `C`. So the clusters with `s_i w(∂C) > (2/ε)|C|` contain at most `εn` vertices on average. Any other cluster of size less than `A/κ_i` stays as it is until time `t_*` with probability at least `exp(-(e^(κ_i)-1)(2/ε)(A/κ_i)) ≥ q`. So, if at time `s_i` on average more than `2εn` vertices were in clusters with a size in `[ε/κ_i, A/κ_i)`, then at time `t_*` on average at least `qεn` vertices would be in clusters with such a size. This cannot be so for all `m` values of `i`, since the intervals are disjoint and `m q ε > 1`. So for each `n` there is an `i` with at most `2εn` such vertices. Pass to a subsequence with the same `i`, and write `κ = κ_i`, `s = s_i`, `ℓ` for the smallest whole number that is at least `A/κ`. Then

`p_ℓ(s) ≥ g(t_*) - 4ε`.

**(iii) Contradiction.** Let `s' = t_* e^(-κ/2)` and `s ≤ r ≤ s'`.

- `Y_ℓ(r) ≥ Y_ℓ(s) ≥ (g(t_*) - 5ε)n` with probability tending to 1, by (3).
- `g(s') ≤ g(t_*-)`. So there is `R'` with `p_(R')(s') ≤ g(t_*-) + ε`, and `|C_1(r)| ≤ |C_1(s')| ≤ max(R', Y_(R')(s')) ≤ (g(t_*-) + 2ε)n` with probability tending to 1, by (3).
- So `Y_ℓ(r) - |C_1(r)| ≥ (δ - 7ε)n ≥ δn/2` with probability tending to 1.
- `p_(R+1)(r) - p_ℓ(r) ≤ p_R(t_*) - p_ℓ(s) ≤ 5ε` in the limit, so at most `7ε ≤ ε_0` for large `n`.
- `ℓ > 2R` and `s ≥ t_0`, if `κ_0` is small.

So the Lemma holds for all `r` in `[s,s']`, and (6) gives `c_1 κ/2 ≤ 1/ℓ ≤ κ/A = c_1 κ/3`. This is a contradiction. ∎

### 5. End of the proof

*For every `t > t_0` and `ε > 0` there is an `ℓ` such that for all large `n`: `P( Y_ℓ(t) - |C_1(t)| ≥ εn ) ≤ ε`. The same then holds for every larger `ℓ`.* **(7)**

Since `Y_ℓ` decreases in `ℓ`, it is enough to find one `ℓ`. Suppose that there is none. Then there is a sequence of values of `n` along which `P( Y_ℓ(t) - |C_1(t)| ≥ εn ) > ε` for every fixed `ℓ` and all large `n` of the sequence. Take a further subsequence as in section 4. Apply the Lemma with `ρ = ε/2` and `p = ε/4`; this gives `ε_0` and `R_0`. Let `ε_3 = min(ε²/8, ε_0/4)`. Take `R ≥ R_0` with `p_R(t) ≤ g(t) + ε_3`, and by section 4 a `κ > 0` with `t e^(-κ) ≥ t_0` and `g(t e^(-κ)) ≥ g(t) - ε_3`. Let `t e^(-κ) ≤ r ≤ t` and `ℓ > 2R`. In the limit

`p_R(t) - p_ℓ(r) ≤ (g(t) + ε_3) - g(t e^(-κ)) ≤ 2ε_3`.

So for large `n` on the one hand `E(Y_(R+1)(r) - Y_ℓ(r)) ≤ 3ε_3 n ≤ ε_0 n`. On the other hand `E(Y_ℓ(t) - Y_ℓ(r)) ≤ 2ε_3 n + o(n)`, so `Y_ℓ(r) ≥ Y_ℓ(t) - εn/2` except with probability at most `ε/2 + o(1)`. Since `|C_1(r)| ≤ |C_1(t)|`, we get `Y_ℓ(r) - |C_1(r)| ≥ εn/2` with probability at least `ε/2 - o(1) ≥ ε/4`. So the Lemma holds for all these `r`, and by (6) `c_1 κ ≤ 1/ℓ`. But `ℓ` can be taken as large as we like, and `c_1` and `κ` do not depend on it. This is a contradiction. ∎

**(a)** If `|C_2(t)| ≥ εn > ℓ`, then `Y_ℓ ≥ |C_1| + |C_2|`, so `Y_ℓ - |C_1| ≥ εn`. Use (7).

**(b)** `|C_1(t)| ≤ max(ℓ, Y_ℓ(t))`, and by (3) `Y_ℓ(t)/n` is close to `p_ℓ(t)`. The other direction is (7).

**(c)** Otherwise there would be an `ε` and a subsequence as in section 4 along which `E|C_1(t e^κ)| - E|C_1(t e^(-κ))| ≥ εn` for every fixed `κ > 0` and large `n`. By (b) `E|C_1(u)|/n -> g(u)` for all `u > t_0` along it. So `g(t e^κ) - g(t e^(-κ)) ≥ ε` for all `κ > 0`, against the continuity of `g`. ∎

## The giant comes soon, and it fills the network

*For `0 < η ≤ 1/3`, every `t > 0` and all large `n`: `P( |C_1(t)| ≤ (1-η)n ) ≤ t_0/(β(η) t)`.*

If `|C_1(t)| ≤ (1-η)n`, then some union `S` of clusters has `ηn ≤ |S| ≤ (1-η)n`: the largest cluster, or, if all clusters are smaller than `ηn`, a union with at most `2ηn` vertices. By (E), `W(t) ≥ e_(t_0)(S)/t_0 ≥ β(η)n/t_0`. By (1) and Markov's inequality this has probability at most `t_0/(β(η)t)`. ∎
