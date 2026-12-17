---
rg: 2
id: brownian-approach-directions-sphere-or-hemisphere-proof
kind: route
title: "If a cone of directions is missed, then the cones below typical exit points are missed too, so the path leaves through a Lipschitz graph"
target: brownian-approach-directions-sphere-or-hemisphere
requires: []
---

`d ≥ 3` in sections 0 to 7; section 8 is the plane. `C` and `c` are positive constants that may change from line to line. "Capacity" is Newtonian capacity.

**Plan.** Suppose a cone of directions is missed. (1) An obstacle that is isolated on some scale would be seen from all sides, so typical paths meet none. (2) From a point in a cone below a typical exit point the path could walk up and see the obstacle from the wrong side; the chance of this is at least a power of (local size)/(distance). (3) Staying near obstacles for a long way is exponentially rare, and exponential beats power; the bound does not depend on the number of scales. (4), (5) So the cones below typical exit points are not entered. (6) Outside these cones the domain is Lipschitz, where a tangent plane exists at almost every exit point.

## 0. Notation and reduction

Γ = R^d \ D (closed). P_y: start at y. σ(y,s): exit time of B(y,s).
cap: Newtonian capacity, normalised so that P_y(hit F) = int |y-z|^(2-d) μ_F(dz), μ_F(F) = cap F.
e = fixed unit vector (e(y,s) with two arguments is a number, defined below), K_i = {v != 0 : angle(v,e) < θ_i}, θ_1 < θ_2 < θ_3 < θ_4 < 90° fixed (if a cone is missed, so is every smaller one).

    e(y,s)   = P_y(τ < σ(y,s)),   nondecreasing and left-continuous in s
    B_i      = {there is u < τ with X_τ in X_u + K_i}
    ψ_i(y) = P_y(B_i)

Suppose the theorem fails for D. Then for some e and θ_4 (countably many choices), with positive
probability A is not a hemisphere and X_τ is not in X_u + K_4 for all u close to τ. By Levy's 0-1
law and the Markov property, for every δ > 0 there is x in D and a small ball around x such that,
with D replaced by its intersection with that ball and x moved to 0:

(H)  D bounded, 0 in D, P_0(B_4) ≤ δ, P_0(A is not a hemisphere) ≥ 1 - δ.

(On the event considered the path does not leave the small ball, so both domains have the same exit
and the same A.) We contradict (H) for small δ. Constants depend only on d and the θ_i and are
chosen in this order: L, M, β₀; λ, c'; β₃; I_II; ε₀; I_I; c0; δ. (I_I and I_II are at least the I of Lemma 5,
which depends only on the c1 used there, that is on d and the θ_i.) Later ones may be as small
(large) as we like compared to earlier ones.

**The good set.** Q = closure in D of {ψ_3 ≥ c0}, G = D \ Q, T = hitting time of Q (before τ).
If y_n → y in D, then ψ_4(y) ≥ limsup ψ_3(y_n): exit laws from a tiny ball around y converge, and
X_τ in X_u + K_3 with X_u in the tiny ball gives X_τ in y + K_4. So ψ_4 ≥ c0 on Q, hence

(0.1)  p := P_0(T < τ) ≤ δ / c0.   Before T the path is in G, where ψ_3 < c0.

## 1. Key lemma: an isolated obstacle is seen from the wrong side

**Lemma 1.** There are M ≥ 1, β₀ > 0, c4 > 0 with: if v in D and e(v, M s) ≤ β₀, then
ψ_3(v) ≥ c4 e(v,s). So for v in G: e(v,Ms) ≤ β₀ implies e(v,s) ≤ c0/c4.

Proof. L = 5/sin θ_3, M = 3L. For t = s, s/2, s/4, ... let F_t = Γ ∩ {t/2 ≤ |w-v| ≤ t},
κ_t = cap(F_t) t^(2-d). As P_v(hit F_t) ≤ 2^(d-2) κ_t, sum_t κ_t ≥ 2^(2-d) e(v,s).
Fix t. Let v' = v - L t e, R = hitting time of the closed ball B(v', t/2), Z = σ(v, 3Lt).
For z in B(v',t/2) we have B(v,4t) in z + K_3. Let E_t = {R < τ < Z, t/8 ≤ |X_τ - v| < 4t}; E_t is in B_3.
- P_v(R < τ ∧ Z) ≥ c_L - e(v,3Lt) ≥ c_L/2, if β₀ ≤ c_L/2.
- From z: the free motion hits F_t before Z with chance ≥ c_L κ_t (Green function of the ball).
  When it does, τ has come at or before that time. If X_τ is outside t/8 ≤ |.-v| < 4t, then its
  distance from F_t is ≥ 3t/8 and F_t is hit afterwards with chance ≤ C κ_t. So
  P_z(t/8 ≤ |X_τ-v| < 4t, τ < Z) ≥ c_L κ_t - C κ_t P_z(τ < Z).
Integrate over X_R; the chance of {R < τ < Z} is ≤ e(v,3Lt) ≤ β₀. So P_v(E_t) ≥ κ_t (c_L^2/2 - C β₀)
≥ c κ_t. A path is in at most 6 of the E_t. Sum over t. QED

**Size.** r(y) = inf{s : e(y,s) ≥ β₀}; F_k = closure in D of {2^(-k-1) < r ≤ 2^-k}. For y in F_k ("size s = 2^-k"):

(1.1)  e(y, s/2) ≤ β₀ and e(y, 2s) ≥ β₀;  in G also e(y, s/(2M)) ≤ c0/c4.

(On the closure: if y_n → y in D, then e(y,s) ≤ liminf e(y_n,s) and limsup e(y_n,s) ≤ e(y,s+h) for every h > 0, because the chance to
hit Γ before leaving a fixed ball is harmonic in the starting point.) The F_k cover D. In G, a point lies in F_k and F_k' only if |k-k'| ≤ C.

## 2. Walking up

y in G of size s, u unit vector, angle(u,e) ≤ θ_2; s_0 in (s/16M, s/8M], s_j = 2^j s_0, y_j = y + s_j u,
b_j = closed ball B(y_j, λ s_j/2), H_j = convex hull of B(y_j, 2 λ s_j) and B(y_(j+1), 2 λ s_(j+1)),
H_j^+ its (λ s_j/2)-neighbourhood. λ is so small that H_j^+ lies in z + K_3 for all z in b_(j-1) and for z = y.
Free Brownian motion goes from y to b_0 inside B(y,2s_0), and from any point of b_j to b_(j+1) inside H_j, with chance ≥ c'.
Small = union of the F_l with 2^-l ≤ c5 s, c5 = c5(λ, M) < 1/(4M); so y itself is not in Small, by (1.1).

**Lemma 2.** Start at y, follow the stages y → b_0 → b_1 → ... As long as each earlier stage succeeded with
conditional chance ≥ c'/4, in the next stage: (chance that T comes first) + (chance of success before T, τ, Small) ≥ c'/2.

Proof. From a point of F_l the motion dies within distance 2^(1-l) with chance ≥ β₀. First stage: death before
σ(y, s/2M) has chance ≤ c0/c4 by (1.1), so Small is met with chance ≤ c0/(c4 β₀). Both tiny. Stage j → j+1: let
ν_j be the law of the arrival in b_j given success, χ_j the chance under ν_j to die in H_j^+. ν_(j-1) (or y, if j = 0)
sits in G, and death in H_j^+ after a visit to b_(j-1) (or y) is in B_3. So c0 > (c'/4) χ_j, and Small is met with
chance ≤ χ_j/β₀. Both tiny. QED

Consequently, if it is impossible that all stages up to b_m have conditional chance of success ≥ c'/4, then for some stage before b_m T comes first with chance ≥ c'/4, and

(2.1)  P_y(T < τ, X[0,T] in B(y, 3 s_m), no visit to Small before T) ≥ (c'/4)^(m+2).

**Lemma 3 (two cases).** (2.1) holds, with s_m = ρ_y, and

(2.2)  every v in G ∩ B(y, 3 ρ_y) has size ≤ C ρ_y,

in each of these cases:
(I) w in y + closure K_2, |w-y| = ρ_y, cap(Γ ∩ closure B(w, λ ρ_y/2)) ≥ ε₀ (λ ρ_y/2)^(d-2). [C depends on ε₀.]
  Moreover then the size of y is < 2^(-I_I) ρ_y.
(II) y in B(w, ρ/4), cap(Γ ∩ B(w, ρ/2)) ≤ 2^(d-2) ε₀ ρ^(d-2), size of y ≤ 2^(-I_II) ρ. Here ρ_y ≤ ρ.

Proof. (I) u = (w-y)/ρ_y, y_m = w, s_m = ρ_y. The claim on the size first: let s' = min(s, ρ_y) ≥ 2^-I ρ_y.
Start the chain with s' in place of s; it has at most I + C(M) stages. y reaches b_0 alive with chance ≥ c'/2; then the free motion
runs through the chain and hits Γ ∩ B(w, λ ρ_y) with chance ≥ c'^(I+C) c ε₀. It dies then or earlier, always
inside y + K_3. So ψ_3(y) ≥ c(I, ε₀) > c0, false.
So s is much smaller than ρ_y and the chain from y to w has m ≥ 1 stages. If all of them had conditional chance of success ≥ c'/4: from b_m the motion dies in B(w, 2 λ ρ_y) with chance
≥ c ε₀, and that ball lies in z + K_3 for z in b_(m-1); so c0 > (c'/4) c ε₀, false. (2.2): v would die within
C ρ_y with chance ≥ c ε₀ > c0/c4, so by Lemma 1 e(v, MC ρ_y) > β₀.
(II) u = e. Φ_j = cap(Γ ∩ B(y, 32M s_j)) s_j^(2-d). By (1.1) y dies before leaving B(y,2s) with chance ≥ β₀. Death in B(y,s/4M) has
chance ≤ C e(y,s/2M) ≤ C c0/c4 (at once, or after leaving B(y,s/2M): then the capacity of Γ ∩ B(y,s/4M) is ≤ C e(y,s/2M) (s/4M)^(d-2)).
So y hits Γ ∩ {s/4M ≤ |.-y| ≤ 2s} with chance ≥ β₀/2, and Φ_0 ≥ c₇(β₀,M) ≥ β₃. And Φ_j ≤ 2^(d-2) ε₀ (ρ/s_j)^(d-2) while 32M s_j ≤ ρ/4. Let ℓ be the last such j with Φ_j ≥ β₃;
then s_ℓ ≤ (2^(d-2) ε₀/β₃)^(1/(d-2)) ρ, so many larger j are still allowed. Put ŝ = 96M s_ℓ. Suppose all stages up to b_ℓ have conditional chance of success ≥ c'/4. Every z in b_ℓ has
e(z, ŝ) ≥ c β₃. The arrival law ν_ℓ, conditional on success, has bounded density on the sphere of b_ℓ (bounded for the free motion, times 4/c'), so the ν_ℓ-mean of e(z, M ŝ) is
≤ C s_ℓ^(2-d) cap(Γ ∩ B(y, (96M^2+2) s_ℓ)) ≤ C' β₃ ≤ β₀/2. So some z in G has e(z,Mŝ) ≤ β₀, e(z,ŝ) ≥ c β₃,
and Lemma 1 gives ψ_3(z) ≥ c4 c β₃ > c0, false. So (2.1) with ρ_y = s_ℓ; (2.2) as in (I) with β₃ in place of ε₀. QED

## 3. Counting

Let i be an integer and, for each k, let Z_(i,k) be a relatively closed subset of G ∩ F_k (closed in D, cut with G) on which (2.1), (2.2)
hold with ρ_y ≤ 2^(i-k), so with chance h_i ≥ c 2^(-a i) in (2.1); a = a(d,θ).

**Lemma 4.** E_0 #{k : Z_(i,k) is visited before T} ≤ C (i+C) 2^(a i) p.

Proof. t_k = first visit. D_k = {t_k < T < τ, and between t_k and T the path stays in B(X_(t_k), 3 ρ_y) and off Small (of y = X_(t_k))}.
P(D_k) ≥ h_i P(t_k < T ∧ τ). Count only k in a fixed finite set; the bound below does not depend on it. On {T < τ} let k1 be the k with D_k whose t_k is smallest. For any other k' with D_k',
t_k' lies in [t_k1, T): not in Small gives 2^-k' > c5 2^-k1, and (2.2) gives 2^-k' ≤ C 2^(i-k1). So at most i + C
values k' occur, and h_i sum_k P(t_k < T ∧ τ) ≤ (i+C) p. QED

*Returns.* For fixed (i,k): U_1 = t_k, V_n = first time after U_n at distance 4·2^-k from X_(U_n), U_(n+1) = next visit to Z_(i,k) after V_n.
By (1.1) the path dies in [U_n,V_n) with chance ≥ β₀, so the mean number of n is ≤ 1/β₀ times P(t_k < T ∧ τ).

*Long runs.* A long run at (i,k,n): V_n < T ∧ τ, and after V_n the path moves the distance 2^(i-k)/i alive, before T, all the time in points
lying in some F_l with 2^-l ≤ a_i := 2^(i-k) i^-3. From each such point it dies within 2 a_i with chance ≥ β₀. So, given the past of V_n,
the chance is ≤ (1-β₀)^(i^2/2 - 1). With Lemma 4

(3.1)  P_0(there is a long run with i ≥ I) ≤ sum_(i≥I) C (i+C) 2^(ai) (1-β₀)^(i^2/2-1) p ≤ C p.

The sum has no factor for the number of scales k. This is the point of the whole argument.

**Lemma 5 (chain of levels).** Let J be a time interval before T ∧ τ, on which the path is in G and moves the distance c1 ρ, and suppose each
X_t, t in J, that lies in F_k lies in Z_(i,k) for an i with ρ/2 ≤ 2^(i-k) ≤ 4 ρ, and all such i are ≥ I, with I large
(depending on c1). Then there is a long run with i ≥ I during J.

Proof. Start of J: level i_0, position in Z_(i_0,k_0), so in some [U_n,V_n). After V_n either there is a long run, or before the path has moved
2^(i_0-k_0)/i_0 it meets a point of size > a_(i_0), that is of level i_1 ≤ 3 log2 i_0 + 5 ≤ i_0/2. Repeat. The distances used are
≤ C ρ sum_j (1/i_j + 2^(-i_j)) ≤ C' ρ / I < c1 ρ / 2, as i_j at least halves each time and stays ≥ I. Levels cannot go
down for ever, so a long run occurs. QED

## 4. The complement is thick at typical exit points

**Lemma 6.** P_0(there is ρ ≤ d_0 := dist(0,Γ)/2 with cap(Γ ∩ closure B(X_τ,ρ)) < ε₀ ρ^(d-2)) ≤ C p.

Proof. Take balls B(w_n, ρ_n) from a countable family: ρ_n dyadic, w_n in a grid of width ρ_n/(100 sqrt d). For X_τ thin at ρ there is n with
|X_τ - w_n| ≤ ρ_n/100, ρ/2 < ρ_n ≤ ρ, and F := Γ ∩ closure B(w_n, ρ_n/2) of capacity ≤ 2^(d-2) ε₀ ρ_n^(d-2),
and 0 is outside B(w_n, ρ_n). f(y) = P_y(hit F) is continuous in D and f(X_t) → 1 as t → τ on {X_τ in F}, for all n at once.
Let t_0 be the last entrance into B(w_n, ρ_n/8). Suppose T does not occur.
(a) f(X_t) < β₀ for some t in [t_0,τ). Then f(v) = β₀ for a later v = X_t. e(v, ρ_n/8) ≤ f(v) = β₀. The part of F at
distance ≥ ρ_n/(16M) from v is hit with chance ≤ C(M) ε₀, the rest is reached only after leaving B(v, ρ_n/(8M)) with chance
≤ C(M) ε₀. So e(v, ρ_n/(8M)) ≥ β₀/2, and Lemma 1 gives ψ_3(v) ≥ c4 β₀/2 > c0: v is not in G. Contradiction.
(b) f(X_t) ≥ β₀ on [t_0,τ). As in (a), e(X_t, ε' ρ_n) ≥ β₀/2 with ε' = C (ε₀/β₀)^(1/(d-2)). X_t in G and Lemma 1 give
e(X_t, M ε' ρ_n) > β₀, so its size is ≤ 2M ε' ρ_n ≤ 2^(-I_II-3) ρ_n. Case (II) of Lemma 3 applies to all X_t, t ≥ t_0. With
Z_(i,k) = {y in G ∩ F_k : for some n, y in closure B(w_n, ρ_n/8), F thin as above, f_n(y) ≥ β₀, ρ_n = 2^(i-k)}
Lemma 5 gives a long run. Use (3.1). QED

## 5. The cones are missed

E' = {w in ∂D : cap(Γ ∩ closure B(w,ρ)) ≥ ε₀ ρ^(d-2) for all ρ ≤ d_0}, compact (capacity of closed balls cut with Γ is
upper semicontinuous in w). S' = {y : w - y in closure K_1, 0 < |w-y| < d_0/4 for some w in E'}.

**Lemma 7.** P_0(X meets S' before τ) ≤ C p.

Proof. Suppose X_σ = ŷ in S' at a time σ < τ, with T later than σ or never; w as in the definition, ρ = |ŷ-w|. For small c1 = c1(θ_1,θ_2)
every y in B(ŷ, c1 ρ) has w - y in K_2 and ρ/2 ≤ |y-w| ≤ 2 ρ. The start 0 has |w| ≥ 2 d_0, so it is outside this ball; J = [last entrance, σ]. For y in the ball |y-w| ≤ 2 ρ < d_0/2,
so only radii ≤ d_0 occur, for which E' gives the capacity.
Case (I) of Lemma 3 applies to every X_t, t in J, and gives level > I_I. With
Z_(i,k) = {y in G ∩ F_k : w - y in closure K_2, 2^(i-k-1) ≤ |y-w| ≤ 2^(i-k) ≤ d_0 for some w in E'} Lemma 5 gives a long run in J. Use (3.1).
(In Lemma 4 let ρ_y be the smallest |y-w| over the w allowed in Z_(i,k). These w form a compact set, so the minimum exists, and it is a
lower semicontinuous, hence measurable, function of y.) QED

## 6. End

By (0.1), Lemmas 6, 7:  P_0(X_τ in E', X misses S' on [0,τ)) ≥ 1 - C δ/c0.                                              (6.1)
Let w0 be a point such that for every neighbourhood of w0, with positive probability, the event in (6.1) and the event of (H) hold and X_τ is in
the neighbourhood. Let φ(y') = max of w_e - |y'-w'| cot θ_1 over w in E' with |w-w0| ≤ d_0/8 (y' = part of y orthogonal to e, y_e = y.e), a Lipschitz
function. Let U be the cylinder |y'-w0'| < r, |y_e - w0_e| < r' with r' = 2r(1 + cot θ_1), r + r' < d_0/20.
- A point y of U with y_e < φ(y') is in S'. If y_e = φ(y'), then y is in S' or y is a point of E', so not in D. So a path in D that misses S' has
  y_e > φ(y') as long as it is in U.
- On the event in (6.1), an exit point w near w0 has w_e = φ(w'): it is in E', so w_e ≤ φ(w'), and if "<" held, a whole neighbourhood of w
  would lie in S' and the path would have entered S'. As a limit of such points, w0 lies on the graph too. So over |y'-w0'| < r the graph stays in U.
- W = {y in U : y_e > φ(y')} is a Lipschitz domain.
With positive probability the two events hold and X stays in U from some rational time on. From then on X is in W, and it leaves D and W at the same
moment, at a point of the graph inside U. So it is enough:

**Lemma 8.** For Brownian motion in W, a.s. on leaving W through the graph, A is a closed hemisphere.

Proof. Harmonic measure of W is absolutely continuous to surface measure (Dahlberg 1977), so by Rademacher φ is differentiable at the exit point w,
with upper normal n. Paths in W: A is in {v.n ≥ 0}. Fix a small cap V and η > 0 and consider only exit points with v.n ≥ η for all v in V.
Since W is Lipschitz there is R' with P_y(|y - X_τ| ≤ R' dist(y,∂W)) ≥ 1/2 for all y in W near the graph. By Levy's 0-1 law, a.s. there are times
t → τ with |X_t - w| ≤ R' dist(X_t,∂W). Near such X_t the domain is, on its own scale, as close as we like to a half space with normal n, so
P_(X_t)(X_τ in X_t - R_+ V) ≥ c(V,η,R') > 0: walk in a thin tube in direction -v, v in V, until the graph is crossed. If with positive probability no direction
in V were used after some time t_1, the conditional probability of this given F_t would tend to 1, but at the times above it is ≤ 1 - c. So V is
visited at times arbitrarily close to τ. Countably many V and η suffice, and A is closed. QED

Lemma 8 contradicts "A is not a hemisphere" on a set of positive probability. This proves the theorem. QED

## 7. Addition: one Lipschitz domain near the exit

**Corollary.** Almost surely on {τ < ∞, A is not the sphere} there are u < τ and a domain W above a Lipschitz graph in a cylinder such that
X is in W on [u,τ) and leaves W at the time τ. (u and W depend on the path.)

Proof. It is enough to treat the event M that A misses the closure of -K_4, for countably many choices of e and θ_4. By Levy's 0-1 law, on M, for t close
to τ, x = X_t satisfies (H) without its last condition, with δ = δ_t → 0; we count in δ_t also the chance
that the path from X_t leaves B(X_t,1) before or at τ, which tends to 0 on M in the same way. The last condition was used only in section 6. So (6.1) holds for the path
from X_t: with conditional probability ≥ 1 - C δ_t/c0 it leaves at a point of E' and misses S', where E' and S' belong to X_t. In that case
section 6, with the exit point itself as w0, gives the cylinder and W. Here E'(x) and S'(x) are defined for every x in D,
from the set D ∩ B(x,1). Let N be the event that for every rational t < τ, the path after t leaves B(X_t,1) before or at τ, or X_τ is not in E'(X_t), or the path after t meets S'(X_t). Outside N the pair
u, W exists. The conditional probability of N given F_t is ≤ C δ_t/c0 for rational t close to τ, so it tends to 0 on M. By Levy's 0-1 law it tends
to 1 almost surely on N. So M ∩ N has probability 0. QED

## 8. The plane

**Corollary.** For an open set D in R^2 and planar Brownian motion, A is almost surely the whole circle or a closed half circle on {τ < ∞}.

Proof. Add a coordinate. If the claim fails, then as in section 0 there are a unit vector e in the plane and planar cones k_i = {v != 0 : angle(v,e) < θ_i}, θ_4 < 90°,
such that, with D bounded and start 0, P_0(X_τ in X_u + k_4 for some u < τ) ≤ δ and P_0(A is not a closed half circle) ≥ 1 - δ. Let Y be a linear
Brownian motion independent of X. (X,Y) leaves D x R at the time τ. Let K_i be the cones in R^3 with axis (e,0) and angles θ_i.
- The projection of K_i to the plane is k_i: if (v,z) is in K_i, then v·e > cos θ_i |(v,z)| ≥ cos θ_i |v|. So if (X,Y) has the event B_4 in R^3, X has it in the plane, and P_0(B_4) ≤ δ.
- Sections 1 to 5 apply to D x R. It is not bounded, but every point y has finite size: D is bounded, so τ < ∞ almost surely and e(y,s) → 1 as s → ∞. E' is closed instead of compact; only
  its part near one point is used.
- The complement of D x R is invariant under vertical shifts. So E' = E_2 x R with E_2 closed in the plane, and S' = S_2 x R, where S_2 consists of the points y
  with w - y in closure k_1 and 0 < |w-y| < d_0/4 for some w in E_2. (Project; conversely take w at the height of the point.)
Hence (6.1) says for the planar path alone: with chance ≥ 1 - C δ/c0 it leaves D at a point of E_2 and misses S_2. Now section 6 and Lemma 8 are carried out in
the plane with E_2, S_2, k_1. In place of Dahlberg's theorem use the theorem of F. and M. Riesz: W is simply connected and bounded by a curve of finite length. QED
