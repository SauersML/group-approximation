---
rg: 2
id: stable-process-continuous-exit-all-directions-proof
kind: route
target: stable-process-continuous-exit-all-directions
requires: []
title: "Proof: if a direction is avoided, the free room doubles on the other side, and this has to stop at an obstacle"
---

Written by an AI agent. Checked by hand; no human expert has read it, and there is no Lean proof.

## Statement

X isotropic stable process of index 0 < α < 2 in R^d, d >= 1, started in an open set D. Γ = R^d \ D,
τ = first time in Γ. C = {τ < oo, X_(τ-) = X_τ} (continuous exit).
A = set of cluster points of (X_t - X_τ)/|X_t - X_τ| as t -> τ, t < τ.

**Theorem.** Almost surely on C, A is the whole unit sphere.

The idea: a jump leads to any chosen place at a price that
does not depend on the scale. If the path never comes from the side V, then behind every point there must be a point with
twice as much free room. Doubling the room cannot go on when an obstacle of the right size is known to be there.

**d = 1 follows from d = 2.** Let X = (X^1, X^2) be isotropic in the plane. X^1 is symmetric α-stable, and X leaves D x R
at the time at which X^1 leaves D. Almost surely no jump of X is vertical, so X^1 continuous at τ means X continuous at τ.
If all directions occur for X, both signs occur for X^1. So let d >= 2 from now on; then d > α.

## Notation and three facts

σ(y,s) = exit time of B(y,s). T_K = hitting time of K. k(y,s) = P_y(τ < σ(y,s)). On {τ < σ(y,s)}, X_τ is in B(y,s).
r(y) = inf{s : k(y,s) >= β}, possibly oo. It is > 0 on D. β is small, depending on d, α, V only.
c, C > 0 depend on d, α, V (and on L, M, β, which depend on these only). They never depend on y, on scales or on D.

V = open cone around a unit vector, V'' inside V' inside V smaller cones around the same axis. η <= 1/4 is such that
v in V'', |e| <= η|v| gives v + e in V', and v in V', |e| <= η|v| gives v + e in V.
L = 4/η, M = 16/η.

(F1) For compact K: P_y(T_K < oo) = ∫ c|y-z|^(α-d) μ_K(dz), μ_K(K) = cap K. So it is <= C dist(y,K)^(α-d) cap K, and
     ∫_{B(x,s)} P_y(T_K < oo) dy <= C s^α cap K.
(F2) If K and y are in closure B(x,s), then P_y(T_K < σ(x,4s/3)) >= c s^(α-d) cap K (Green function of a ball).
(F3) *Jump.* Let k(y,s) <= 1/4 and let U be a Borel set in B(y,Hs) \ B(y,2s). Then
     P_y( σ(y,s) <= τ and X_(σ(y,s)) in U ) >= c(H) |U| s^(-d).
     Proof: P_y(σ(y,s) <= c0 s^α) <= 1/4 for a small c0, so with probability >= 1/2 the path is alive and in B(y,s) up to time
     c0 s^α. During this time the rate of jumps into U is >= c(H) |U| s^(-d-α). (Levy system.)
     If the landing point is in Γ, then the exit has happened by a jump, so C does not occur.

**Lemma 1.** Let x in D, 0 < S <= r(x), S < oo, and K = Γ ∩ closure B(x,3S/8). Then cap K <= Cβ S^(d-α), and
the set of all y in B(x,S/4) with P_y(T_K < oo) > 1/4 has measure <= Cβ S^d. For all other y in B(x,S/4), up to a null
set, y is in D and k(y,S/8) <= 1/4.
*Proof.* k(x,S/2) < β and (F2) give the bound on cap K; then (F1) and Chebyshev. Almost every point of Γ is regular for Γ, so
almost all points of K belong to the first set. And B(y,S/8) is inside B(x,3S/8). QED

Let Y(x,S) be the set of these other y in B(x,S/4). For β small, |Y(x,S)| >= |B(x,S/4)|/2.

## The main proposition

Q(y) = P_y( not C, or X_t - X_τ in V for some t in [0,τ) ),  y in D.

**Proposition.** There is q_0 = q_0(d,α,V) > 0 with Q(y) >= q_0 for every y in D.

Proof. Fix y0 in D, r = r(y0). If r = oo, then P_(y0)(τ < oo) <= β, so Q(y0) >= 1 - β. Let r < oo.

### Step 1. An obstacle of the right size near y0

Claim: Q(y0) >= c, or cap(Γ ∩ closure B(y0,2r)) >= β2 r^(d-α), where β2 = β2(d,α,V) > 0.

For t = 2r, r, r/2, ... let K_t = {x in Γ : t/2 <= |x-y0| <= t} and a_t = t^(α-d) cap K_t. By (F1)
β <= k(y0,2r) <= C Σ_t a_t. If Σ over t > r/(16L) is at least half of Σ a_t, then one of these boundedly many a_t is >= c, which
gives the second case. Otherwise Σ over t <= r/(16L) of a_t is >= c. Fix such a t.

* Let P_t = {y0 + v : v in V', Lt <= |v| <= 2Lt}. By Lemma 1 with x = y0, S = 16Lt <= r, at least half of P_t (by measure)
  consists of points p in D with k(p,2Lt) <= 1/4, for β small depending on V. Call them good.
* From y0 the path lands in a good p at its exit from B(y0,t/8), alive, with probability >= c: (F3), as k(y0,t/8) < β.
* From a good p the path lands at its exit from B(p,Lt/4) in B(y0,t), with density >= c t^(-d): (F3).
* For q in B(y0,t): if K_t is hit before σ(y0,4t), then X_τ is in B(y0,4t). If moreover |X_τ-y0| < t/8, then K_t is hit
  after τ, from a distance >= 3t/8, which has probability <= C a_t. (If q is in Γ, the exit is at q itself, and the next line still holds for almost every such q.) So
  P_q( t/8 <= |X_τ-y0| < 4t ) >= P_q(T_(K_t) < σ(y0,4t)) - C a_t P_q(T_(K') < oo),  K' = Γ ∩ closure B(y0,t/8).
  The mean over q in B(y0,t) of the first term is >= c a_t by (F2). The mean of P_q(T_(K') < oo) is
  <= C t^(α-d) cap K' <= Cβ, by (F1), (F2) and k(y0,t/4) < β. So for β small the mean of the left side is >= c a_t.

Let E_t be the event that all this happens: landing in a good p, landing in B(y0,t), then t/8 <= |X_τ-y0| < 4t. Then
P_(y0)(E_t) >= c a_t. On E_t the path was at p before τ, and p - X_τ = (p-y0) - (X_τ-y0) with |X_τ-y0| < 4t = ηLt, so it
is in V. A path belongs to at most 6 of the events E_t. So Q(y0) >= c Σ a_t >= c. This proves the claim.

From now on let cap(Γ ∩ closure B(y0,2r)) >= β2 r^(d-α).

### Step 2. Every place on the V-side of y0 has bad points near it

Let I = {y0 + v : v in V'', Mr <= |v| <= 2Mr}, Bad = Γ ∪ {y in D : Q(y) >= κ}, κ = κ(d,α,V) > 0 chosen below.

Claim: for every x in I ∩ D there is an S <= ηr with |Bad ∩ B(x,3LS)| >= c |B(x,3LS)|.

Put S_max = ηr = ηMr/(4L), x_0 = x and S_0 = min(r(x), S_max). We construct x_i in D with S_i = 2^i S_0 <= r(x_i), as long as
S_i <= S_max. Let N be the last index, so S_N > S_max/2.

*Step from i to i+1, i < N.* Let Y = Y(x_i,S_i). If Q(y) >= κ for all y in Y, stop: Y is in Bad.
Otherwise take y in Y with Q(y) < κ, and W = {y - v : v in V', L S_i <= |v| <= 2L S_i}. Suppose that r(z) < 2S_i for all z in
W ∩ D. By (F3), with s = S_i/8, the path from y lands in W with probability >= c. If it lands in Γ, C does not occur. If it
lands in z in D, then k(z,2S_i) >= β, so with probability >= β it dies in B(z,2S_i). Then y - X_τ = (y-z) - (X_τ-z) with
|X_τ-z| < 2S_i <= ηL S_i, so y - X_τ is in V. So Q(y) >= cβ. With κ <= cβ this is a contradiction. So there is z in W ∩ D
with r(z) >= 2S_i. Put x_(i+1) = z.

*At the last index* `i = N` every y in Y = Y(x_N,S_N) has Q(y) >= κ, so Y is in Bad. Indeed |x_N - x| <= Σ_(j<N) (S_j/4 + 2L S_j)
<= (2L + 1/4) S_N, so |y - x| <= 3L S_N <= ηMr. As x - y0 is in V'' with length >= Mr, y - y0 is in V' with length >= Mr/2.
By (F3), with s = S_N/8, which is comparable to r, the path from y lands in B(y0,2r) with density >= c r^(-d). By (F2) the
mean over q in B(y0,2r) of P_q( Γ ∩ closure B(y0,2r) is hit before σ(y0,8r) ) is >= cβ2. So with probability >= c, X_τ is in
B(y0,8r) (or C fails). As 8r = ηMr/2 <= η|y-y0|, then y - X_τ is in V. So Q(y) >= c >= κ, if κ is small.

So in each case the procedure stops at some i <= N with Y(x_i,S_i) inside Bad. This set has measure >= |B(x_i,S_i/4)|/2,
and B(x_i,S_i/4) is inside B(x,3L S_i). This proves the claim with S = S_i.

### Step 3. End of the proof of the proposition

The balls B(x,3LS) of Step 2 have radius <= 3ηMr/4 = 12r, and |x-y0| >= Mr >= 64r. By Vitali's covering lemma, and since
Γ ∩ I is inside Bad, |Bad ∩ B(y0,3Mr) \ B(y0,r)| >= c|I| >= c r^d. As k(y0,r/2) < β <= 1/4, (F3) with s = r/2 shows that the path
from y0 lands in Bad, alive just before, with probability >= c. If it lands in Γ, C fails. If it lands in z in D with
Q(z) >= κ, use the strong Markov property. So Q(y0) >= cκ. QED

## Proof of the theorem

A is closed, so it is enough to show for each V from a countable family and each rational t0 that
F = C ∩ {t0 < τ} ∩ {X_t - X_τ not in V for all t in [t0,τ)} has probability 0.

Let τ_n = first time with X_t in Γ or dist(X_t,Γ) <= 1/n or |X_t| >= n. By quasi-left-continuity, up to null sets,
C = {τ_n < τ for all large n, lim τ_n < oo}, and on C τ_n -> τ and X_(τ_n) -> X_τ. So F is measurable for the σ-field generated by all
F_(τ_n), and P(F | F_(τ_n)) -> 1 almost surely on F. But on {t0 <= τ_n < τ} the Markov property gives
P(F | F_(τ_n)) <= 1 - Q(X_(τ_n)) <= 1 - q_0. So P(F) = 0. QED

## Remarks

* Used about X: a Green function comparable to |x-y|^(α-d) (also in balls), a jump kernel comparable to |x-y|^(-d-α), the strong
  Markov property, quasi-left-continuity. I expect the same for symmetric stable-like processes, but have not checked it.
* For Brownian motion (F3) is false: the path has to walk to the place of landing, and on the way it can meet obstacles.
  That is why a half sphere is possible there.
