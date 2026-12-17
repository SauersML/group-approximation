---
rg: 2
id: low-density-branching-walks-have-one-family-graph-proof
kind: route
title: "Explore the family graph from the root in short time slices; groups of particles that do not touch are exactly independent, so only lower bounds are needed, and they add up to one"
target: low-density-branching-walks-have-one-family-graph
requires: []
---

**Idea.** Particles that do not touch do not feel each other. So the probability that the root sees a given finite piece of the family graph is an exact product, taken over a few particles that are alone in the world, times the probability that the rest of the system stays away. We bound this from below for each finite picture. The lower bounds add up to almost 1, so they are sharp, and nothing has to be said about the complicated pictures. Everything rests on one fact about transient walks: if `ψ` is decreasing and integrable, then `R ψ(R) -> 0`.

## 0. Conventions

`X` is the Cayley graph, `o` the identity, `D` the degree, `B(x,r)` a ball. `ρ = p/(1-p)`, so `ρ = β` in Model 1. The *activity* is `a = 1` in Model 1 and `a = p` in Model 2. `P_A` is the law of the process `Z` started from the finite set `A`, with nothing else in the world. `C, c` are positive constants that depend on `X` only, and may change; `C(...)` may depend on what is in brackets.

**Births.** We say that a site is *born* when it becomes occupied. A particle causes births at total rate at most `C a`, and only on neighbouring sites.

**Touching.** Two sets touch if they meet (Model 1) or have distance at most 1 (Model 2). *Independence:* processes started from sets that do not touch, run together, are independent until they touch for the first time. (Give each group its own clocks. As long as the groups do not touch, no clock of one group acts on the other.) This also holds if one of the groups is infinite. After touching, the union goes on as one process from its present state. (In Model 1 a birth on an occupied site changes nothing. Seen from the mother alone it is a branching, and it is also a touch of the two groups.)

**Reversal.** For finite sets, `ρ^|A| P_A(path from A to B) = ρ^|B| P_B(reversed path)`. In Model 1 a jump from `x` to an empty `y` is the reverse of a jump from `y` to `x`, and a birth (`x` puts a daughter on the empty site `y`, rate `β/D`) is the reverse of a jump from `y` onto `x` (rate `1/D`). In Model 2 "`x` makes `y`" (rate `p`) is the reverse of "`x` removes `y`" (rate `1-p`). For the same reason the product measure `μ` with density `p` is reversible for the infinite system.

**Transport.** If `f(x,y) ≥ 0` is invariant under the group, then `Σ_y f(o,y) = Σ_y f(y,o)`.

In both models each line has a descendant at every later time and an ancestor at every earlier time.

## 1. Walkers

A *walker state* is a single particle or, in Model 2 only, a pair of neighbours. Start from one particle. The first *event* is the first branching (Model 1), or the first time when there are three particles (Model 2). Call its time `T`. We use the same words for a process that starts from a pair of neighbours in Model 2; Lemma 1 holds for it with the same proof. Up to time `T` the process is called a *walker*; it is *quiet* on `[0,t]` if `T > t`.

**Lemma 1.** There is a decreasing function `ψ` with `∫_0^∞ ψ < ∞`, not depending on `p ≤ 1/2`, such that for all `x, z, t`

(a) `P_x(z ∈ Z_t, T > t) ≤ ψ(at)`,

(b) `P_x(T ∈ dt, z ∈ Z_t) ≤ C ρ a ψ(at) dt`, and `P_x(T ∈ dt) ≤ C ρ a dt`.

*Proof.* Let `p_s` be the kernel of simple random walk with jump rate 1. Then `p_s(x,z) ≤ p_s(o,o)`, this is decreasing in `s`, and it is integrable because the walk is transient. Model 1: a quiet walker is this walk and events have rate `β`. Model 2: from `{x}` a neighbour `y` is made at rate `Dp`, all neighbours alike. From `{x,y}` one goes to `{x}` and to `{y}` at rate `1-p` each, and to three particles at rate `2(D-1)p`. So the single states that are visited form a walk that stays or steps with probability 1/2 each, and this walk is independent of the times and of `T`. After `N` steps its probability at a point is at most `((1+λ)/2)^N` integrated over the spectral measure of simple random walk, and `((1+λ)/2)^N ≤ e^(-(1-λ)N/2)`, so it is at most `p_(N/2)(o,o)`. The number of steps up to time `t` is at least `cpt` except with probability `C e^(-cpt)`. This gives (a) for single states with `ψ_0(r) = C(p_(cr)(o,o) + e^(-cr))`. A pair state is entered at rate at most `Dp` and left at rate at least 1. So a given pair is present at time `t` with probability at most `C p (ψ_0(pt/2) + e^(-t/2))`, and some pair with probability at most `Cp`. An event needs a pair and then has rate `2(D-1)p`. This gives (b), with `ψ(r) = C(ψ_0(r/2) + e^(-r/2))`. ∎

We use two consequences. For fixed `k` the function `ψ_k(r) = ψ(max(r-k,0)/k)` is also decreasing and integrable, and for every such function

(1.1) `R ψ_k(R) -> 0` and `(1/R) ∫_0^R r ψ_k(r) dr -> 0` as `R -> ∞`.

**Lemma 2.** Two independent walkers whose starting points have distance at least `M` touch before one of them has an event with probability at most `δ(M)`, where `δ(M) -> 0` as `M -> ∞`, uniformly in `p`.

*Proof.* A touch is created by a birth, so the probability is at most `C ∫_0^∞ P(both quiet, distance ≤ 2 at time r/a) dr`. The integrand is at most `C ψ(r)`. For fixed `r` it tends to 0 as `M -> ∞`, uniformly in `p`, because the number of births up to time `r/a` is dominated by a Poisson variable with mean `C r`. ∎

**Excursions.** Consider the state just after an event of a walker, or just after two walkers touch (before an event). In Model 1 two walkers that touch are one particle at once, and after a branching there are two particles at distance 1. In Model 2 there are finitely many such states up to translation. Fix `M`. The *excursion* lasts from this time until the first time when the set is a walker state, or consists of two single particles at distance at least `M`. After an excursion each walker that is left starts anew: its next event is the first one from then on.

**Lemma 3.** For every `M` there are `θ` and `R` such that for small `p` the excursion lasts at most `θ/a` and stays in a ball of radius `R`, except with probability `1/M`. After an event it ends with two particles with probability `s_M(p)`, where `s_M(p) -> s_M` as `p -> 0`, and `0 ≤ s_M - s ≤ δ(M)` for some `s > 0`. If it started with two walkers that touched and it ends with two particles, then, except with probability `o(1)` as `p -> 0`, each of the two old lines has exactly one of them as its only descendant.

*Proof.* Model 1. Up to a further branching (probability `o(1)` in bounded time) we have two independent walks until they meet or reach distance `M`. Mod translation this is a finite chain from which meeting can be reached from everywhere. So the end is reached in a time with exponential tails, and `s_M ↓ s = γ`. We have `γ > 0`, since distance `M` is reached with positive probability, and then the walks never meet with probability at least `1 - δ(M)`.

Model 2. As long as two particles are neighbours, particles are removed at rate at least 1, while births have rate at most `Cp`. So up to an error `O(p)` there are no births until no two particles are neighbours. The states from which we start contain at most two particles that are pairwise not neighbours (three connected particles, or two walker states). So we arrive at one or two particles. The last particle is never removed. From two particles that are not neighbours the next birth comes at rate of order `p`, all pairs (particle, neighbour) alike. Then again only removals follow, up to an error `O(p)`, and one or two particles are left. So for `p -> 0` we see a Markov chain on single particles and pairs, with waiting times of order `1/p`. From a pair at distance less than `M` the two particles can move towards each other step by step; at distance 2 a birth between them can remove one of them. So the end is reached after a number of steps with geometric tails. The probability `s_M` to reach distance `M` before being single decreases to the probability `s` of never being single, and `s_M - s ≤ δ(M)` by Lemma 2. We have `s > 0`: take a geodesic word `s_1 s_2 ... s_n`. The event can lead to `{o, s_1, s_1 s_2}`, then `s_1` can be removed, and then the second particle can walk along the geodesic, never being near a neighbour of `o`. So distance `M` is reached with positive probability, and then the particles never touch with probability at least `1 - δ(M)`. Finally, in this picture without extra births each of the two old lines consists at every time of one particle or two neighbours, so it is connected and does not split. A line that loses its last particle leaves a set that is a walker state, or becomes one by removals only, and the excursion ends there with one group. ∎

**The time unit.** Let `h = ετ` be the length of a slice, `ε > 0` fixed. In Model 1, `P(T ≤ h) = 1 - e^(-βh)`. In Model 2 a pair state leads to an event with probability `(D-1)p + O(p^2)`, so `P(T ≤ h) = 1 - exp(-D(D-1)p^2 h) + o(1)`. With `τ = 1/(βs)`, `s = γ`, in Model 1 and `τ = 1/(κp^2)`, `κ = D(D-1)s`, in Model 2, we get in both cases

(1.2) `P(T ≤ h) = (ε/s)(1 + O(ε)) + o(1)`, `c ε ≤ ρ a h ≤ C ε`, and so `a h -> ∞`.

*The constants on `Z^d`.* In Model 1 the difference of two walks is a walk, so `γ = 1/G`. In Model 2 let `x` be the difference of the two particles in the limit chain. A step of `x` to a site that is not a neighbour of 0 has rate `p`, half of it from each particle. If `x+e` is a neighbour of 0, a birth there has rate `2p` (from both sides), and then with probability 1/2 the new particle is removed, otherwise only one group is left. So `x` is a simple random walk that is killed when it hits the set `S` of neighbours of 0. After an event we have a path of three particles, the middle one is removed with probability 1/2, and then `x = e_1 + e_2`, uniform with `e_2 ≠ -e_1`. Let `u` be the probability that the walk from a point of `S` never returns to `S`. Then `s = u D/(2(D-1))` and `κ = D^2 u/2`. The walk from 0 hits `S`, so `1 = Σ_(y ∈ S) G(0,y) u = (G-1) D u`. Hence `κ = d/(G-1)`.

## 2. Counting touches

For a path `Z` of finite sets on `[0,h]` let `μ_Z` be the measure on `[0,h]` with mass `|Z_0|` at 0, mass 1 at each birth of `Z`, and density `a|Z_s|`. Let `m_Z` be its total mass.

**Lemma 4.** Let `Z` be a random path and let `W^x`, `x ∈ X`, be walkers, stopped at their events, independent of `Z`. Given `Z`, the expected number of touches of `W^x` and `Z` created in `ds` before the event of `W^x` is at most `C ψ(as) μ_Z(ds)` for each `x`, and at most `C μ_Z(ds)` when summed over `x`. The expected number of touches created in `ds` between `Z` and an independent stationary system is at most `C p μ_Z(ds)`.

*Proof.* At a birth of `Z` at a site `z` the other side must be within distance 1 of `z`. For `W^x` this has probability at most `C ψ(as)`, and `Σ_x P_x(w ∈ W_s) = E|W_s| ≤ 2` by transport. For the stationary system it has probability at most `Cp`. The other side creates a touch by a birth from a particle within distance 2 of `Z_s`, at rate at most `C a` per particle. ∎

The same bound for the stationary system holds if finitely many given sites are left empty at the start, since this law is at most `(1-p)^(-k)` times `μ`.

**Good pieces.** We define four kinds of paths on a slice `[0,h]`. In all of them the excursion has the length and the radius allowed in Lemma 3, and it begins before `h - θ/a`.

- `I`: from one particle to one particle; quiet, or with exactly one event, whose excursion ends in a walker state.
- `Y`: from one particle to two; exactly one event, its excursion ends with two particles at distance at least `M`, and from then on these are two quiet walkers that do not touch.
- `Λ`: from two particles to one: the reversed paths of `Y`.
- `X` (Model 2 only): from two particles to two: at first two quiet walkers that do not touch, for a positive time, then a touch, an excursion that ends with two particles at distance at least `M`, each old line having exactly one of them as descendant, then two quiet walkers that do not touch.

In `Λ` the final line descends from both particles at the start, since every line has a descendant. In `Y` both final lines descend from the first.

*Weights:* `I` from `u` to `v`: `P_u(I, Z_h = {v})`. `Y` from `u` to `{v,v'}`: `P_u(Y, Z_h = {v,v'})`. `Λ` from `{u,u'}` to `v`: `ρ P_{u,u'}(Λ, Z_h = {v})`, which by reversal is the weight of `Y` from `v` to `{u,u'}`. `X` from `{u,x}` to `(v,y)`: `ρ P_{u,x}(X, ...)`, where `v` descends from `u`. Let `K_I, K_Y` be the total weights of `I, Y` from `o`, and `K_X` the total weight of `X` with `u = o`, summed over `x, v, y`. By transport and reversal the total weights with one given particle are:

| given particle | `I` | `Y` | `Λ` | `X` |
|---|---|---|---|---|
| at the bottom | `K_I` | `K_Y` | `2K_Y` | `K_X` |
| at the top | `K_I` | `2K_Y` | `K_Y` | `K_X` |

This is where "split at rate 1, merge at rate 2" comes from.

Write `err` for quantities that are at most `C(ε^2 + ε δ_1(M)) + o(1)`, where `δ_1(M) = δ(M) + 1/M`, `C` does not depend on `ε, M, p`, and `o(1)` is for `p -> 0` with `ε, M` fixed.

**Lemma 5.** (a) `K_Y = ε + err` and `K_I ≥ 1 - ε - err`.

(b) Let `U` start from `o` and `W^x` from `x`, independent. Then `ρ Σ_x P(U ∈ I, and W^x touches U before the event of W^x) ≤ 2K_Y + K_X + err`.

(c) `ρ E_o[m_Z^2; I] ≤ C ε (1 + ah)` and `p^2 E_o[m_Z^2; I] ≤ C ε^2 + o(1)`. Let `m_Q` be the mass `m_Z` for a good piece `Q` of kind `Y`, `Λ` or `X`. Then the sum of (weight) `· p m_Q` over all pieces of this kind with one given particle is at most `C ε^2 + o(1)`.

*Proof.* (c) Outside of its excursion a good path has at most 4 particles, so births have rate at most `C a`. The excursion adds to `m_Z` a variable whose moments are bounded by some `C(M)`, since it has length at most `θ/a` and stays in a ball of radius `R`. As `ah -> ∞` for `p -> 0`, we have `E m_Z ≤ C(1+ah)` and `E m_Z^2 ≤ C(1+ah)^2` for small `p`, with `C` not depending on `M`. With `ρah ≤ Cε` the first claims follow. For `Y`: `E[m_Z; T ≤ h] ≤ C ε (1 + ah)`. To see this, note that after `T` the expected mass is at most `C(1+ah)` given the past. Before `T`: in Model 1 events have constant rate `β`; in Model 2 an event at time `t` needs a pair state, which was entered at rate at most `Dp` a time before `t` with an exponential tail, so the probability of an event in `dt` together with the mass before is at most `C p^2 (1 + at) dt`. For `Λ`: under reversal births become removals, and their numbers differ by at most 2 on a good path. For `X`: before the touch there are two independent walkers `U, W^x`. By Lemma 4, `ρ Σ_x E[m_U; touch] ≤ Cρ E m_U^2 ≤ C ε(1 + ah) + o(1)`; by transport the same holds with `m_(W^x)`. After the touch use that the touch has weight at most `Cρ E m_U ≤ C ε + o(1)`. Multiply by `p` and use `p ah ≤ Cε`.

(a) A second event after the first has probability at most `C ε + o(1)` given the first, so two events have probability at most `C ε^2 + o(1)`. An event later than `h - θ/a`, or a pair state at time `h`, has probability `o(1)`. A bad excursion after an event has probability at most `Cε/M`. Two walkers that start at distance at least `M` touch with probability at most `δ(M)`, again after an event. The rest is `I` or `Y`. So `K_I + K_Y ≥ 1 - err`, and `K_Y = P(T ≤ h) s_M(p) + err = ε + err` by (1.2) and Lemma 3.

(b) The part in which `U` has an event is at most `C ρ E[m_U; T ≤ h] ≤ C ε^2 + o(1)`. So let `U` and `W^x` be quiet until they touch for the first time, at time `ς`. This has weight at most `C ε + o(1)`. From `ς` on let the union go on as one process. The following parts belong to `err`: an event after the excursion (`≤ Cε · Cε + o(1)`); `ς > h - θ/a` or the excursion ends before `θ/a` (`o(1)`); the excursion is too long or too wide (`≤ Cε/M`), or it ends with two particles but not with one descendant for each line (`o(1)`); it ends with two particles which touch later (`≤ Cε δ(M)`); a pair state at time `h` (`o(1)`); the distance of `o` and `x` is less than `M` (`≤ ρ|B(o,M)| = o(1)`). In what remains, if the excursion ends with two particles, the path is in `X`; the total is at most `K_X`. In Model 1 this does not occur. Otherwise the excursion ends at a time `σ` in a walker state, and then the path is quiet and ends with one particle `v`. Look at it backward from `v`. It is quiet until time `σ`, and there it has an event, because two particles that are not neighbours cannot become a walker state in one step in Model 2, and in Model 1 a meeting is a branching backward. Then, backward, let `s_1` be the first time with two single particles at distance at least `M`. It exists, since the starting points have distance at least `M`. We have `s_1 ≤ ς`, since otherwise the forward excursion would have ended at `s_1`. So before `s_1` there are two quiet walkers that do not touch. Hence the path is in `Λ`, unless the backward excursion is too long or too wide; by reversal and transport the weight of the latter is at most twice the probability that a walker has an event with a bad excursion, that is `≤ Cε/M + o(1)`. The total weight of `Λ` with `o` at the bottom is `2K_Y`. ∎

## 3. Pictures

Put all of `[t_0 τ, t_m τ]` into slices of length `h`, such that the times `t_i τ` are boundaries of slices. (If the `t_i` are not multiples of `ε`, take lengths between `h/2` and `h`; nothing changes.) Boundaries are called layers `0, ..., n`, `n ≤ C(t)/ε`. The root is `o` in layer `i_0`.

In each slice the particles at its bottom form *families*: start with single particles and join two groups when they touch. So different families never touch in the slice, and each family develops as if it were alone.

**Exploration.** Fix `r`. We follow lines from the root, in both directions. When a line is followed up from a particle at the bottom of a slice, look at its family in this slice. If this is of kind `I`, go on with its top. If `Y`, go on up with both tops. If `Λ`, go on up with the top, and follow the partner at the bottom down. If `X`, go on up with the descendant `v`; follow the partner `x` down, as a *helper*; stop at `y`. When a line is followed down from a particle at the top of a slice: if `I`, go on down. If `Λ`, go on down with both. If `Y`, go on down, and follow the sibling at the top up. If `X`, go on down with the ancestor `u`, follow `x` down as a helper, and stop at `y`. Each change of direction adds 1 to the generation. Lines that go up are followed only up to generation `r`; otherwise we stop at their first particle. Lines that go down are always followed to layer 0. For helpers we stop at all siblings, and all helpers that they meet are followed down as well. If a family is not of one of the four kinds, or if we come back to a family by another way, the exploration fails.

When the exploration reaches two particles that play the same role, that is the two tops of a `Y` seen from below or the two bottoms of a `Λ` seen from above, a fair coin decides which is the first and which the second. If the exploration does not fail, the result is a finite tree `P` of pieces, together with these labels. We call it a picture. Every particle of `P` that is not in layer 0 is the top of exactly one piece of `P`. A particle where we stopped is the bottom of no piece; the others below layer `n` are the bottom of exactly one. If `k` is the number of particles in layer 0, then counting vertices and edges of the tree gives

(3.1) `k - 1 = number of pieces Λ and X in P`.

If one deletes the helpers, that is the links through `X`, the rest of `P` shows the family graph around the root up to `r` changes of direction. So it determines the ball of radius `r` in the family graph for the times `t_i`: a path in that graph is a path of descents, turning at most `r` times.

**The comparison.** Let `Π` be the law of the following random tree. Each line that is followed chooses its piece in each slice independently, with the probabilities from the table for `Y, Λ, X`, and `I` with probability `1 - 3K_Y - K_X`. The exploration rules are the same, with a fair coin for each such pair. The number of pieces has mean at most `C(r,t)/ε`, and the number of pieces that are not `I` has mean at most `C(r,t)`, because in each slice a line gets a further line with probability at most `Cε`, and there are at most `r+1` generations. In the same way two pieces that are not `I` lie in the same slice with probability at most `C(r,t) ε`. For a number `L` let `𝒫(L)` be the set of pictures with at most `L/ε` pieces, at most `L` of them not `I`, no two of those in the same slice. Then

(3.2) `Π(𝒫(L)) ≥ 1 - C(r,t)(1/L + ε)`.

If one deletes the helpers from a tree with law `Π`, one gets lines with probabilities `K_Y, 2K_Y` up and `2K_Y, K_Y` down for `Y, Λ`. By Lemma 5(a) and the independence of the lines, this differs in total variation by at most `C(r,t)(ε + δ_1(M)) + o(1)` from the exploration of the limit tree in slices of length `ε`.

So the theorem follows from

**Proposition.** For fixed `r, L, M, ε` and `p -> 0`, the probability `q(P)` that the exploration gives `P`, given a particle at `(o, i_0)`, satisfies `q(P) ≥ Π(P)(1 - C(L)(ε + δ_1(M))) - f(P) - o(1)` for all `P ∈ 𝒫(L)`, where `Σ_(P ∈ 𝒫(L)) f(P) ≤ C(L)(ε + δ_1(M))`.

Indeed, `𝒫(L)` is finite. Adding up, and using (3.2) and `Σ q(P) ≤ 1`, one sees that the total variation distance of `q` and `Π` is at most `C(r,t)(1/L + ε) + C(L)(ε + δ_1(M)) + o(1)`. The law of the ball in the family graph does not depend on `L, M, ε`. Let first `p -> 0`, then `ε -> 0`, `M -> ∞`, and at last `L -> ∞`.

## 4. The exact formula

Fix `P ∈ 𝒫(L)`. An *embedding* gives a site to each particle of `P`, the root going to `o`. Let `𝐌` be the measure on embeddings together with a path for each piece, in which each piece has its weight from Section 2, with its path, and with a factor 1/2 for each pair that is labelled by a coin. The two orders of such a pair have equal weights, so the factor 1/2 gives back the entry of the table. The total mass `w(P)` of `𝐌` is the product of the factors from the table, seen from the root, with `K_I` for each `I`. So for the piece `I` it is `K_I` and not `1 - 3K_Y - K_X`. Let `𝐄` be the law of an *environment*, independent of the paths: at layer 0 it has density `p` outside of the sites of `P`, then it moves by the rules, and at each layer the particles of `P` at which the exploration stopped are added to it. Let `N_1` be the event that two different pieces in the same slice never touch, and `N_2` the event that the environment never touches a piece. Then

(4.1) `q(P) ≥ (1-p)^(k-1) (𝐌 × 𝐄)(N_1 ∩ N_2)`.

In fact, let an embedding be given and ask that the particles of `P` in layer 0 are present, that each piece is a family in its slice with the right path, that its tops are the given ones, and that the coins fall as in `P`. By independence, applied slice after slice, this has probability `p^k` times the probability that independent processes for the pieces and for the rest do what we want and do not touch, and that the coins do so. Because of the labels these events are disjoint for different embeddings. Divide by `p`, the probability of the root, write `p^(k-1) = (1-p)^(k-1) ρ^(k-1)`, and give one factor `ρ` to each `Λ` and `X`, using (3.1).

If one takes a piece `I` out of the tree, the rest falls into subtrees that hang on its two ends. By invariance the total mass of each subtree does not depend on where it hangs. So under `𝐌/w(P)` the path of a piece `I` has, up to translation, the law of `Z` under `P_o` given `I`. In the same way one can compute the `𝐌`-mean of any function of one piece.

We show, for `P ∈ 𝒫(L)`:

(4.2) `𝐌(N_1^c) = o(1)`,

(4.3) `(𝐌 × 𝐄)(N_2) ≥ w(P) exp(-λ i(P)) - f_1(P) - o(1)`, where `i(P)` is the number of pieces `I`, `λ = 2K_Y + K_X + err`, and `Σ_P f_1(P) ≤ C(L)(ε + δ_1(M))`.

*This gives the Proposition.* By Lemma 5(a), `K_I e^(-λ) ≥ 1 - 3K_Y - K_X - err`. So `w(P) e^(-λ i(P)) ≥ Π(P)(1 - err)^(i(P))`, and `i(P) ≤ L/ε`. Here `err · L/ε ≤ C L (ε + δ_1(M)) + o(1)`. ∎

## 5. Pieces do not touch each other: (4.2)

A good piece consists of at most four paths of quiet walkers and at most one excursion, which has length at most `θ/a` and radius at most `R`. By Lemma 1(b), Lemma 4 and reversal the time `t_e` of the event or touch in a piece has density at most `C ρ a dt_e`, also if we ask for a given place, with a factor `ψ` then. So `𝐌` is at most a constant `C(P)` times a measure under which the times `t_e` have densities `ρ a dt_e`, and, given these times, the tree is made of independent quiet walkers that are joined at excursions. Consider two points of the tree, and let `ℓ` be the total time along the path in the tree that joins them. This path has at most `k = k(P)` parts. One of them has length at least `(ℓ - kθ/a)/k`. Hold all others fixed and use Lemma 1(a) for this one, read forward or backward. So, given the times, the probability that the two points are within distance `C` of each other is at most `C(P,M) ψ_k(aℓ)`, with a perhaps larger `k`. Parts that are not on the path have bounded mass.

Now let `Q ≠ Q'` be pieces in the slice `j`, and look at both at the same time `s`. How long is the path in the tree between these two points? It leaves `Q` at the bottom or at the top; by symmetry let it be the bottom, in layer `j-1`. This particle is the bottom of no other piece than `Q`. So the path goes on in slice `j-1`. Either it crosses this slice completely, and then `ℓ ≥ h`, up to a constant that depends on the excursion. Or it turns there, and then it does so at the event or touch of a piece at a time `t_e` in slice `j-1`, and `ℓ ≥ s - t_e`. (If the path leaves `Q` at the bottom only after a turn inside of `Q`, this makes it longer.)

Touches are created by births, at rate at most `C a` per particle, or are there at the start of the slice. So `𝐌(Q and Q' touch)` is at most a constant `C(P,M,ε)` times

`ψ_k(ah) + ∫_0^h ψ_k(as) ρa ds + ah ψ_k(ah) + ∫_0^h ∫_0^h ψ_k(a(s+s')) ρa ds' a ds`.

The first and the third term tend to 0 by (1.1). The second is at most `ρ ∫ψ_k`. The last is at most `ρ ∫_0^(2ah) r ψ_k(r) dr = ρ · o(ah) = o(1)`, by (1.1) and (1.2). There are finitely many pairs. This is (4.2).

## 6. The environment stays away: (4.3)

**Added particles are not seen.** *Lemma 6.* Let `ζ` have the law `μ` and let `v` be an independent random site with law `ν`. Then the law of `ζ ∪ {v}` has distance at most `(Σ_x ν(x)^2 / p)^(1/2)` from `μ` in total variation.

*Proof.* Its density with respect to `μ` is `Σ_(x ∈ ζ) ν(x)/p`, which has mean 1 and variance `Σ ν(x)^2 (1-p)/p`. ∎

Let `ζ_j` be the environment in layer `j` and `𝒵_(>j)` the paths of all pieces above layer `j`.

**Lemma 7.** Under `𝐌 × 𝐄`, the joint law of `(ζ_j, 𝒵_(>j))` differs from (law `μ`) × (law of `𝒵_(>j)`) in total variation by `o(1)`, for every `j`.

*Proof.* At layer 0 the environment differs from a sample of `μ` with probability at most `kp`. The motion of the environment is independent of all pieces and keeps `μ`, so the error does not grow from layer to layer. At a layer `j` at most one particle `v` is added, because there is at most one piece in slice `j` that is not `I`. This `v` is the top of a branch that is a quiet walker from the end `σ` of the excursion to the end of the slice, and nothing in `𝒵_(>j)` depends on this branch. Let `η > 0`. The part with `σ` in the last `ηh` of the slice has mass at most `C(P,ε)(ρ a η h + ρθ) ≤ C(P,ε) η + o(1)`. Otherwise condition on everything but this branch. Let `g` be the conditional probability that the branch does what the piece asks for, and `ν` the law of `v` then. By Lemma 1(a), `ν(x) ≤ ψ(aηh)/g`. By Lemma 6 the error is at most `g · (ψ(aηh)/(gp))^(1/2) ≤ (ψ(aηh)/p)^(1/2)`. By (1.2), `ah` is at least `c ε/p`, so (1.1) shows that this tends to 0 for fixed `η`. Then let `η -> 0`. ∎

**One slice.** Let `𝒵_j` be the paths of the pieces in slice `j`, and let `H_j` be the event that the environment touches one of them in this slice. Given all paths, `P(H_j | ζ_0, ..., ζ_(j-1)) = g_j(ζ_(j-1))` for a function `g_j` that depends on `𝒵_j`. For a particle `x` let `q_j(x)` be the probability that a walker from `x`, independent of the paths, touches a piece `I` of slice `j` before its event. Put

`S_j(ζ) = Σ_(x ∈ ζ) q_j(x)`, `Λ_j = p Σ_x q_j(x)`.

**Lemma 8.** Let `ζ` have the law `μ`, independent of the paths. Then

(a) `𝐌[E|S_j(ζ) - Λ_j|] = o(1)`,

(b) `𝐌[E(g_j(ζ) - S_j(ζ))_+] ≤ w(P)(C ε^2 i_j + b_j) + o(1)`, where `i_j` is the number of pieces `I` in slice `j`, and `b_j = 0` if all pieces in slice `j` are `I`. If there is another piece, `w(P) b_j` is `C` times the product `w(P)` with the factor of this piece replaced by `ε^2`,

(c) `𝐌[Λ_j] ≤ w(P) λ i_j` and `𝐌[Λ_j^2] ≤ w(P) C i_j^2 ε^2 + o(1)`.

*Proof.* (c) `Λ_j` is at most the sum over the pieces `I` of slice `j` of `ρ Σ_x P(W^x touches this piece before its event)`. By Section 4 and Lemma 5(b) each has mean at most `(2K_Y + K_X + err)/K_I`, and `1/K_I ≤ 1 + 2ε + err`. By Lemma 4 the square of each is at most `Cρ^2 m_Z^2`; use Lemma 5(c).

(a) The variance of `S_j(ζ)` given the paths is at most `p Σ_x q_j(x)^2`. It is enough to consider one piece `Z` of kind `I` and to show that `ρ Σ_x P(W^x touches Z)^2` has mean `o(1)`. By Lemma 4, used for two independent copies of `W^x`, for the earlier touch in the form summed over `x` and for the later one in the form for each `x`, this is at most

`C ρ E ∫ ψ(as) μ_Z([0,s]) μ_Z(ds) ≤ C ρ (1 + ∫_0^h ψ(as)(1 + as) a ds) = Cρ(1 + ∫_0^(ah) ψ(r)(1+r) dr) = ρ · o(ah) + O(ρ) = o(1)`.

(b) By Lemma 4 the environment touches a piece that is not `I` with probability at most `C p m_Z`; by Lemma 5(c) this gives `b_j`. Now consider touches with pieces `I`. Let `z` be a particle of the environment at time `s` in the slice. Call `z` *clean* if its family up to time `s` started from one particle and is a quiet walker. If the first touch comes from a clean particle, which stays so with this step, then it is a touch by a quiet walker from some `x ∈ ζ`, and this is counted in `S_j`. We bound the rest.

*The probability that `z` is occupied at time `s` but not clean is at most `Cpε + o(p)`.* Look backward from time `s`. The environment is stationary and reversible. Given that `z` is occupied, the other sites are independent with density `p`. So backward we see a process from `z` alone, and the rest, which are independent until they touch. If the process from `z` is quiet down to the bottom of the slice, ends there with one particle, and is not touched by the rest, then the family of `z` is this path, and `z` is clean. (In Model 1 there is one exception: a birth on an occupied site cannot be seen backward. It needs another particle next to the path and has rate `β`, so it has probability at most `Cβph = o(1)`.) By Lemma 1(b) and Lemma 4 the probability that this fails is at most `Cρah + Cp + Cp(1 + ah) + o(1) ≤ Cε + o(1)`.

So by the proof of Lemma 4 the expected number of touches by particles that are not clean is at most `(Cpε + o(p)) m_Z`. It remains that a clean particle of the environment creates the touch by a birth which is itself an event, or by which it also touches another family of the environment. In Model 1 the first is a branching next to the piece, which has rate at most `Cβp|Z_s|`; the second cannot happen, since the new particle is on a site of `Z`. In Model 2 both need two particles of the environment within bounded distance of `Z_s`, so the rate is at most `C p · p^2 |Z_s|`. Integrated over the slice, both are `o(1)`. With `p E m_Z ≤ Cε + o(1)` we get (b). ∎

**All slices.** Let `A_j` be the integral over `𝐌 × 𝐄` of `1(no H_i for i ≤ j) · Π_(i>j) (1 - Λ_i)_+`. So `A_n = (𝐌 × 𝐄)(N_2)`. Then

`A_(j-1) - A_j ≤ ∫ (g_j(ζ_(j-1)) - Λ_j)_+ ≤ ∫ min(1, |S_j - Λ_j| + (g_j - S_j)_+)`.

The integrand depends only on `ζ_(j-1)` and `𝒵_j` and is at most 1. So by Lemma 7 we may take `ζ_(j-1)` with the law `μ` and independent of `𝒵_j`, up to `o(1)`. Lemma 8 gives

`(𝐌 × 𝐄)(N_2) ≥ 𝐌[Π_j (1 - Λ_j)_+] - w(P) Σ_j (C ε^2 i_j + b_j) - o(1)`.

For `x ≥ 0` we have `(1-x)_+ ≥ e^(-x) - x^2`. So the product is at least `exp(-ΣΛ_j) - ΣΛ_j^2`. By Jensen's inequality and Lemma 8(c),

`𝐌[exp(-ΣΛ_j)] ≥ w(P) exp(-𝐌[ΣΛ_j]/w(P)) ≥ w(P) e^(-λ i(P))`.

So (4.3) holds with `f_1(P) = w(P) Σ_j (C ε^2 i_j + C ε^2 i_j^2 + b_j)`. For `P ∈ 𝒫(L)` at most `2L+2` lines are present at any time, so `i_j ≤ 2L+2`, and there are at most `C(t)/ε` slices. This gives `f_1(P) ≤ C(L) ε w(P) + w(P) Σ_j b_j`. Moreover `w(P) ≤ e^(C L) Π'(P)`, where `Π'` is the law like `Π` in which `K_X` is replaced by `max(K_X, ε)` (still at most `Cε`, since by the proof of Lemma 5(b) all touches together have weight at most `Cε + o(1)`): the factors `K_I ≤ 1` and `1 - 3K_Y - max(K_X, ε)` differ by at most `Cε`, and there are at most `L/ε` of them. If one factor of `w(P)` is replaced by `ε^2`, the result is at most `Cε e^(CL) Π'(P)`, because each factor of a piece that is not `I` in `Π'` is at least `ε/2`. So `Σ_P f_1(P) ≤ C(L) ε`. This proves (4.3), the Proposition and the Theorem. ∎

## 7. What was used

The two models enter only through the following properties: finite range; a reversible product measure of small density; independence of groups that do not touch; an activity `a` with `ah -> ∞` and `ρah` of order `ε`; Lemma 1 (transience); Lemma 3 (what happens when two lines are close is over soon); every line has a descendant and an ancestor; two particles that are not neighbours cannot become a walker state in one step in Model 2, and a meeting is a branching backward in Model 1. We expect the same limit, with its own constant in the time unit, for other models with these properties, but we have written the proof for these two only.
