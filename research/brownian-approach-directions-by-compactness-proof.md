---
rg: 2
id: brownian-approach-directions-by-compactness-proof
kind: route
target: brownian-approach-directions-sphere-or-hemisphere
requires: []
title: "A second proof, by limits of domains and compactness, for the directions of approach to the exit point"
---

This is a second proof of the theorem with a different middle part, not an independent one. Different is how `D` is seen near the path: a compactness theorem for sequences of domains (Prop 1) gives the local picture, and the work is done with shells of free points below the path. No lemma of the first proof is used. Shared with the first proof are the start (a starting point chosen by Levy's 0-1 law), the end (one domain with a Lipschitz graph as boundary, then the theorems of Dahlberg and Rademacher), the count over scales (a long way close to the boundary costs exponentially, the chance to be caught costs only a power), and the idea of going round shell by shell when the killing is spread over many scales. The authors of the two proofs worked as partners and read each other's texts. Written by an AI agent. Everything was checked by hand; no human expert has read it, and there is no Lean proof.

## Statement

D open in R^d, d >= 3, X Brownian motion from a point of D, tau the exit time.
A = set of cluster points of (X_t - X_tau)/|X_t - X_tau| as t -> tau.

**Theorem.** Almost surely on {tau < oo}, A is the whole unit sphere or a closed
half sphere.

d >= 3 is used in Step 1 (section 3) and in (1c). The plane is treated on the page of the first proof.

## Notation

sigma(x,s) = exit time of B(x,s). Theta a unit vector, C(alpha) the open cone of
half-angle alpha around theta, C^-(alpha) = -C(alpha), C_r = C cut at radius r.
Angles alpha0 > alpha' > alpha1 > alpha2 > 0.

rho(x) = inf{ s : P_x(tau <= sigma(x,s)) >= 1/2 }, for x in D.

rho is lower semicontinuous on D: x' -> P_{x'}(tau <= sigma(x,s)) is harmonic,
hence continuous, in D near x, and balls around x and x' are nested up to |x-x'|.
In the same way: if P_x(tau <= sigma(x,s)) > 1/2 and s' > s, then rho <= s' near x.
P_x(tau <= sigma(x,s)) is right continuous in s, so it is >= 1/2 at s = rho(x) too.

G = all Omega = R^d minus closure(W + C(alpha0)), W closed, nonempty. Each is the
region under a Lipschitz graph, and x in Omega gives x + C^-(alpha0) in Omega.
(The arrival times G^i and the set G1 in Step 3 are something else.)

## Step 0. Reduction

Suppose the theorem fails. A is closed, so there are theta, alpha0, r such that
T = {tau < oo, A is not a closed half sphere, X_t not in X_tau + C_r(alpha0) for
all t < tau} has positive probability. (Avoiding near tau comes from theta not in
A; earlier times keep a positive distance from X_tau, so make r small.)

Q(x) = 1 - P_x(T). If T holds from time 0 it holds from time t, so
1 - Q(X_t) >= N_t := P(T | F_t), and N_t -> 1 on T. So there are points x1 in D
with Q(x1) and rho(x1)/r as small as we like, and by Doob, for kappa > 0,

(0) P_{x1}( Q(X_t) > kappa for some t < tau ) <= Q(x1)/kappa.

(rho(X_t) -> 0, because X_tau is a.s. a regular point of the complement.)
Q is lower semicontinuous (P_x(T) is a decreasing limit of continuous functions),
so BAD := {x in D : Q(x) > kappa} is open.

## Step 1. Where Q is small, D looks like a graph domain

**Prop 1.** For every delta there are kappa, M such that: if x in D,
Q(x) <= kappa and s = min(rho(x), r/M), there is Omega in G or Omega = R^d with
dist(x, boundary Omega) >= c0 s and
P_x( |tau ^ t1 - tau_Omega ^ t1| >= delta s^2 ) <= delta, t1 = s^2/delta.
If rho(x) <= r/M then Omega is in G and dist(x, boundary) <= rho(x).

**Proof.** Letters in this proof (I, T, S, K, U, W_i, A) are local to it. Used are:
Prokhorov, Rellich, Harnack, the strong Markov property, Blumenthal's 0-1 law, and
that Brownian motion killed outside an open set D has the L^2 semigroup of the form
(1/2) int |grad u|^2 on H^1_0(D).

d >= 3. D_j open, 0 in D_j, tau_j the exit time, sigma_s the exit time of B(0,s).
C = C(alpha0), C_r its part inside radius r.

(H1) P_0(tau_j <= sigma_s) < 1/2 for every s < 1.
(H2) q_j := P_0(tau_j < oo, X_u in X_{tau_j} + C_{r_j} for some u < tau_j) -> 0,
     with r_j -> oo.

**Prop 1'.** Along a subsequence tau_j -> T_F in P_0-probability (in [0,oo]), where
F is empty or F = S + C with S closed and nonempty, and 0 is not in closure(F).

Prop 1 follows: otherwise there is a sequence with Q_j -> 0, r_j -> oo, moved to
x = 0 and scaled to s = 1, for which no Omega works. (H2) holds there because the event
in (H2) is part of the complement of T, so q_j <= Q_j(0). The distance bounds:
P(T_F < sigma_s) <= 1/2 for s < 1 by (H1), and a point close to F enters it soon
because of the cone, so dist(0,F) >= c0. If also P_0(tau_j <= sigma_s) >= 1/2 for
all s > 1, then P(T_F <= sigma_1) >= 1/2, so F is not empty and dist(0,F) <= 1.

### 1.1 The limit

The laws of (X, tau_j) on C([0,oo)) x [0,oo] are tight: the first marginal is
fixed, the second space is compact. Pass to a weak limit (X, tau*).

(1.1) For t with P(tau* = t) = 0, the event {tau* <= t} is independent of
(X_{t+u} - X_t)_u given X up to t: true for tau_j, and it passes to the limit. So X
is a Brownian motion for the filtration enlarged by tau*, and the strong Markov
property holds at tau*.

(1.2) *Avoidance.* {(omega,t) : t < oo, omega(u) - omega(t) in C_R for some u < t}
is open. Its probability under (X, tau*) is <= liminf q_j = 0 for each R. So a.s. on
{tau* < oo}: X_u is not in X_{tau*} + C for all u < tau*.

Fix a set I = c Q, positive elements only, with c such that no element of I is an
atom of tau*. Let P^j_t be the killed semigroup, g^j_t(y) its density from 0.

(1.3) *Strong convergence.* For f in L^2, u_j = P^j_t f lies in H^1_0(D_j), and by
the spectral theorem int |grad u_j|^2 <= C ||f||^2 / t. Also |u_j| <= (heat
semigroup of |f|). By Rellich and this domination (u_j) is precompact in L^2(R^d).
A diagonal choice gives P^j_t f -> P_t f in L^2 for all f in L^2, t in I. The P_t
are symmetric, positive contractions, below the heat semigroup, and
P_{t+s} = P_t P_s, since products of strongly convergent contractions converge.
The g^j_s are below the heat kernel; take weak L^2 limits g_s. Since
g^j_{s+t} = P^j_t g^j_s is bounded in H^1 and dominated, the convergence is strong,
in L^2 and in L^1, and g_{s+t} = P_t g_s.

(1.4) For phi >= 0 continuous with compact support and T in I let
f^j(y) = E_y[phi(X_{tau_j}); tau_j <= T], bounded by max phi; take a weak* limit f in
L^oo. By the Markov property for tau_j and (1.3), for a ball O and s, t in I:
 E_0[phi(X_{tau*}); s < tau* <= s+T] = int g_s f,
 E_0[1_O(X_s) phi(X_{tau*}); s+t < tau* <= s+t+T] = int 1_O g_s P_t f,
 P_0(X_s in A, X_{s+t} in B, s+t < tau*) = int 1_A g_s P_t 1_B.

### 1.2 The live path never enters F

Let b = P(tau* = 0). In this section only b < 1 is used. Let nu be the law of
X_{tau*} on {0 < tau* < oo}, S = supp nu, F = S + C (empty if nu = 0).

**Claim.** A.s. X_u is not in F for 0 < u < tau*.

F is covered by countably many balls O such that for some w0 in S and some open
W' containing w0, O is inside w + C for all w in W'. Fix one, and phi supported in
W' with int phi d nu > 0. Suppose the live path visits O with positive probability.
By continuity there is s1 in I with int_O g_{s1} > 0. Put O' = O and {g_{s1} > 0},
Y' = {f > 0}, U = union over t in I of {P_t 1_{O'} > 0}.

(i) Suppose int 1_{O'} P_t f = 0 for all t in I. Then P_t 1_{O'} = 0 a.e. on Y' by
 symmetry, so Y' is in the complement U^c up to a null set.
(ii) P_t 1_U = 0 a.e. on U^c by the semigroup property, and P_t 1_{U^c} = 0 a.e. on U
 by symmetry. By the last line of (1.4) the live path stays in U, or stays in U^c,
 at all times of I before tau*.
(iii) "X_s in U for all small s in I" has probability 0 or 1 (Blumenthal), and the
 same for U^c. The two are disjoint and together contain {tau* > 0}. So exactly one
 of them has probability 1.
(iv) For s < s1 in I: int g_s P_{s1-s} 1_{O'} = int_{O'} g_{s1} > 0, so g_s charges U.
 For T in I large and s in I small: int g_s f = E_0[phi(X_{tau*}); s < tau* <= s+T] > 0, so
 g_s charges Y', hence U^c. This contradicts (iii).

So int 1_O g_{s1} P_t f > 0 for some t in I: with positive probability the path is in
O at time s1 < tau* and then X_{tau*} is in W'. Then X_{s1} is in X_{tau*} + C,
against (1.2). This proves the claim.

**Consequence.** On {tau* > 0}: tau* = T_F. First, tau* <= T_F by the claim (F is
open). If tau* = oo we are done. If 0 < tau* < oo, then X_{tau*} is in S, inside
closure(F), and not in F, which is open and was avoided before tau*. So it is on the
boundary of F. At every boundary point w, F contains the cone w + C (see the end),
so P_w(T_F = 0) = 1. By (1.1) T_F = tau*.

### 1.3 No mass at time 0

Suppose b > 0. By (H1) b <= 1/2. Let beta_j(s) = P_0(tau_j <= sigma_s). For fixed j,
beta_j(0+) = 0. Choose s_j -> 0 so slowly that beta_j(s_j) -> b along a subsequence.
For K > 1 let m_j(K) = sup over s <= s_j of beta_j(K s) - beta_j(s/K).

**(a1) limsup m_j(K) > 0 for some K.** There are s'_j <= s_j along a subsequence with
beta_j(K s'_j) - beta_j(s'_j/K) >= eta > 0. Scale by 1/s'_j. (H1), (H2) persist, now
with P_0(tau_j <= sigma_R) < 1/2 for each fixed R, for j large. Take a limit as in 1.1
and 1.2. P(sigma_{1/K} <= tau* <= sigma_K) >= eta, so nu is not 0 and F is not empty.
P(tau* >= sigma_R) >= 1/2 for all R, but P(tau* >= sigma_R) <= P(T_F >= sigma_R),
which tends to 0, because F contains a cone and Brownian motion hits every open cone
a.s. Contradiction. (Here b may again be positive; section 1.2 allows this.)

**(a2) m_j(K) -> 0 for every K.** Fix A = A(d) with (4 * 2^-A)^(d-2) <= 1/2, and let
eps_j be m_j(K) for a K large enough for A. For n with 2^(n+A) <= s_j:

(3.1) P_0(sigma_{2^(n-2)} < tau_j <= sigma_{2^(n+A)}) <= eps_j.

Up to eps_j, all of the probability beta_j(s_j) comes from X_{tau_j} in shells
2^n <= |w| < 2^(n+1) with 2^(n+A) <= s_j. Fix n and scale so that n = 0. Drop j.

Cut the shell into C(d, alpha0) pieces W_i of diameter <= gamma, take w_i in W_i,
W_i^+ = B(w_i, 2 gamma), O_i = B(w_i + theta, c), with c + 2 gamma < sin(alpha0) and
gamma < 1/16: then O_i is inside w + C for every w in W_i^+. K_i = W_i \ D.
u_i(z) = P_z(T_{K_i} < sigma_{2^A}), harmonic in B(0,2^A) off closure(W_i).
Constants below depend on d, gamma, A only. By Harnack u_i(z) <= C u_i(z') for all
z, z' in Z = {|z| = 1/2} + {|z| = 4} + closure(O_i) (union), and by the maximum
principle u_i(y) <= C u_i(z') for all y in B(0,2^A) outside W_i^+.

*Upper bound.* Let p be the maximum over |z| = 1/2 and |z| = 4 of P_z(T_{K_i} < oo).
From the boundary of B(0,2^A) the sphere |z| = 4 is reached with probability
<= 1/2, so p <= max u_i + p/2. Hence P_0(X_tau in W_i) <= p <= C u_i(z'), z' in Z.

*Lower bound.* h(z) = P_z(tau <= sigma_{2^A}). Let T be the first visit to
closure(B(w_i + theta, c/2)) after sigma_{1/4}. The path is alive at sigma_{1/4} with
probability >= 1/2 by (H1), and from there a free path makes T < sigma_{2^A} with
probability >= c1. By (3.1), P_0(T < tau ^ sigma_{2^A}) >= c1/2 - eps_j and
E_0[h(X_T); T < tau ^ sigma_{2^A}] <= eps_j. So with probability >= c1/4 the path is
alive at T < sigma_{2^A} with h(X_T) <= sqrt(eps_j). For such z = X_T: if
T_{K_i} < sigma_{2^A}, then either X_tau is in W_i^+, or X_tau = y is outside W_i^+
and K_i is hit after that, which has probability <= h(z) max u_i(y) <=
C sqrt(eps_j) u_i(z). So P_z(X_tau in W_i^+) >= u_i(z)/2 for j large, uniformly in n.

Together: P_0(X_u in O_i for some u < tau, X_tau in W_i^+) >= c2 P_0(X_tau in W_i).
On the left event X_u is in X_tau + C, within distance 2 (in the scale of n), below
r_j. Each value of X_tau lies in at most C3 of all the sets W_i^+, over all n. Sum:
q_j >= (c2/C3) (beta_j(s_j) - 2 eps_j) -> c2 b / C3 > 0, against (H2).

So b = 0.

### 1.4 End

tau* = T_F a.s., a function of X. For bounded continuous h on [0,oo] and bounded
measurable k, E[h(tau_j) k(X)] -> E[h(T_F) k(X)] (approximate k in L^1 by continuous
functions). With k = h(T_F), and with h^2 in place of h, E|h(tau_j) - h(T_F)|^2 -> 0.
So tau_j -> T_F in probability. Since T_F > 0 and boundary points of F are regular,
0 is not in closure(F). QED

Three remarks. F + C is inside F; if w = lim p_n with p_n in F, and v is in C, then
w + v = p_n + (v + w - p_n) is in F for n large, so w + C is inside F for every
boundary point w. P_t acts on indicator functions by monotone limits. The complement
of closure(F) is the region under a Lipschitz graph with constant depending on alpha0.

**Consequences**, for x in D \ BAD, rho = rho(x) <= r/M, range L fixed, delta small
depending on L and eps. delta' denotes quantities that vanish with delta.
*Fixed times.* Prop 1 compares exit times. It also compares the laws of the killed paths at
a fixed time t with s^2/C <= t <= C s^2, C fixed before delta: by the Gaussian bounds for
the killed heat kernel and its time derivative, |d/dt P_x(tau_Omega > t)| <= C/t, so
P_x(tau_Omega in [t - h, t + h]) <= C h/t for h <= t/2. With h = delta s^2 the events
{tau > t} and {tau_Omega > t} differ with probability <= delta'. Both motions are the same
path, so this stays true together with any condition on the path, for instance that it
stays in a given ball up to time t.
(1a) P_x(tau <= sigma(x, A' rho)) >= 7/8. Here A' = A'(d, alpha0) is chosen so that
 for every Omega in G: dist(q, boundary) <= 1.1 v gives
 P_q(tau_Omega <= sigma(q, A' v)) >= 15/16 (exterior cone).
(1b) Shell S(x,u) = {p in x + C^-(alpha1), u <= |p-x| <= 2u}, rho <= u <= L rho.
 Under Omega the density of X_{u^2} is >= c(L) u^-d on S(x,u), and all of S(x,u)
 has distance >= 4 c1 u from the boundary of Omega. So all but a fraction eps of
 p in S(x,u) have P_p(tau <= sigma(p, 2 c1 u)) <= eps ("p is free at depth u"),
 and a subset of S(x,u) of fraction g is reached before tau with probability >=
 c(L) g - delta'.
(1c) If V is a region with distance >= c rho from the boundary of Omega_x, inside
 B(x, L rho), then P_x(X_tau in V) <= delta'. (If Omega = R^d, then tau >= s^2/delta
 - delta s^2 with probability >= 1 - delta, and for d >= 3 the path does not come back to B(x, L s) after that
 time, up to delta'.)
Also (1b), (1c) hold with s = r/M in place of rho if rho(x) > r/M.

## Step 2. Free depth

p in S(x,u) is *fine* if p is in D \ BAD and free at depth u.
e(x) = inf{ u >= rho(x) : at least 3 eps of S(x,u) is not fine }.
a(x) = P_x(hit BAD before tau). BAD* = {a > c*}, c* small depending on L.

(2a) x not in BAD*, rho(x) <= r/M: then e(x) >= L rho(x). Otherwise at least
2 eps of a shell is in BAD, and it is reached with probability > c*.

**Chains.** Let x be outside BAD*, e(x) > 2u, u >= rho(x). Let c5 = c5(d, angles) > 0
be such that for every p in S(x,u) the points of S(x,2u) in p + C^-(alpha'), and the
points p' of S(x,u/2) with p in p' + C^-(alpha'), fill at least the fraction c5. A
subset of a shell is *nearly full* if it misses at most c5/4 of it. eps <= c5/40, so
the fine points of a shell are nearly full.
 *Down.* From every fine p in S(x,u) the live path is at time u^2 in any given nearly
 full subset of S(x,2u) with probability >= c4: Prop 1 at p, as Omega_p contains
 p + C^-(alpha0).
 *Up.* Let p^D be the killed density of D intersected with B(x, C2 u), C2 = C2(d, angles),
 and t = u^2. It is symmetric too. The lower bounds below come from tubes inside this
 ball, so in a step or a jump that starts at depth u the path stays in B(x, C2 u). For fine p' in S(x,u/2), Prop 1 at p'
 gives p^D_t(p',p) >= c u^-d for all p in S(x,u) with p in p' + C^-(alpha'), up to a
 set of measure delta' u^d. By symmetry and Fubini, all p in S(x,u) up to a fraction
 delta' have p^D_t(p,p') >= c u^-d for all these fine p' up to a fraction delta'.
 Such p are called *good for chains*. From them the live path is at time t in any
 given nearly full set of fine points of S(x,u/2) with probability >= c4.
 *Jump up by J levels or more.* The same with S(x,2^-j u), j >= J, in place of
 S(x,u/2): v'' - v' is in C(alpha') for all v', v'' in C(alpha1) with
 |v''| >= 2^J |v'|, so now every set of fine points of fraction g is reached with
 probability >= c(j) g - delta'.
In all three the target consists of fine points; in the last two this is needed.
Choosing the good sets backwards from the end of a chain, the exceptional fraction
does not grow with its length.
 *Points with large rho.* Prop 1 at a fine point p sees only time differences above
 delta s^2, s = min(rho(p), r/M). If s <= C u, this is delta' u^2, as used above. If
 s > C u with C = C(d, angles) large, use (1c) at p instead: up to probability delta' the
 path from p does not die in B(p, c0 s/2), and this ball contains the whole step. So up to
 delta' the killed motion is free Brownian motion there. The same holds at p'.

(2b) *Growth.* x not in BAD*, e(x) > L0, R L0 <= r/M. For rho(x) <= u <= L0/8 all
but 4 eps of S(x,u) has rho(p) <= R u. Proof: otherwise some fine p, good for
chains, has rho(p) > R u, so P_p(tau before leaving B(p, c0 R u/2)) <= delta'.
Jump up to depth u' = 2^-I u, where I >= J and 2^I >= 8/c0. Up to its time u^2 the path stays
in B(x, C2 u), which is inside B(p, c0 R u/4) if R >= 4 (C2 + 2)/c0; this condition does not
contain eps. If a fraction 4 eps at depth u' had rho < c0 R u/8, then a fraction eps of the
shell would be fine points of this kind, and that probability would be >= c(I) eps > delta'. So nearly all points at depth u' have
rho >= (c0 2^I/8) R u' >= R u'. Repeat down to depth comparable with rho(x). There
Omega_x has its boundary within rho(x) of x, so most points have rho <= R1(I)
times the depth. Contradiction for R > R1(I).

## Step 3. The path does not get behind a wall

x1 with Q(x1) tiny, rho1 = rho(x1), L0 = sqrt(L) rho1, everything << r/M.
c6 small, depending on J. By Prop 1 at x1,
P_{x1}(path leaves B(x1, c6 L0) before tau) <= 1/20.
t_h = first t < tau with X_t in BAD* or e(X_t) <= L0.

**Prop 2.** P_{x1}( t_h < tau, t_h < sigma(x1, c6 L0) ) <= C a(x1).

Proof. Hitting BAD* costs a(x1)/c*. BAD is open, so a is lower semicontinuous
and BAD* is open. If there are times just after t_h with X_t in BAD*, the path has hit
BAD*, and this is already paid for. Otherwise there are points x_n outside BAD*, on the
path at times decreasing to t_h (or x_n = X_{t_h}), x_n -> X_{t_h}, with
at least 3 eps of S(x_n, u_n) not fine, u_n <= 2 L0, u_n >= L rho(x_n) bounded
below; and x_- on the path just before t_h with e(x_-) > L0. The shells of x_- and
x_n nearly coincide, so for some u:

(3a) at least 2.5 eps of S(x_-,u) is not fine, although e(x_-) > L0.

By lower semicontinuity rho(X_{t_h}) <= u/L, and by (1a) rho(x_-) <= 2 A' u/L.

If u >= 2^(-J-4) L0, then S(x_-,u) is inside the region seen by x1 (c6 small),
and by (1b), (2a) at x1 at most 2 eps of it is not fine. So u < 2^(-J-4) L0.

(3c) *At most eps of S(x_-,u) is not free.* Fix K3 = K3(d, angles) such that
p1 + C^-(alpha0) contains S(x_-,u) with a margin 4 c1 u for every p1 in S(x_-,v),
v = 2^-K3 u. L >= 2^K3 2 A', so v >= rho(x_-), and as e(x_-) > L0 the shells at depth v
and at depth 2^J u are mostly fine. Take p fine and good for chains at depth 2^J u, with
rho(p) <= R 2^J u, by (2b).
By a jump the live path from p reaches every subset containing half of the fine points
p1 at depth v with probability >= c(J,K3). If half of them were outside Omega_p or within c1 v
of its boundary, then, p1 being free at depth v, tau and tau_Omega would differ by at
least c v^2 with probability >= c(J,K3)/C > delta'. So some p1 is in Omega_p, and
Omega_p contains S(x_-,u) with margin 4 c1 u. If more than eps of S(x_-,u) were not
free (points outside D included), the motion from p would be there before tau_Omega
with probability >= c eps, and tau and tau_Omega would differ with probability >=
c eps^2 > delta'. Contradiction.

So at least 1.5 eps of S(x_-,u) is free and in BAD. Call this set G1.

Let lambda = 2^-k in (u/(2 sqrt L), u/sqrt L]. Then rho(X_{t_h}) <= lambda.
Arrivals at level k: G^1 = first time rho(X) <= lambda, H^i = first time after G^i
with rho > 2 A' lambda, G^(i+1) = first time after H^i with rho <= lambda. By (1a)
rho(X_{G^i}) is in [lambda/A', lambda] as long as BAD is not hit. t_h lies in some
[G^i, H^i). There rho <= 2 A' lambda, so each move by 2 A' lambda is survived with
probability <= 1/2 (also when rho = 2 A' lambda, by right continuity). If t_h
comes after m such moves (probability <= 2^-m given G^i), then y = X_{G^i} and x_- are at distance <= C(m+1) lambda.

Here t_h is not G^i itself, since rho(X_{t_h}) <= u/L < lambda/A'. So e(y) > L0.
Both points are in B(x1, c6 L0), so m may be replaced by min(m, c6 L0/lambda) in
the distance.

*Lower bound from the same y.* Let C0 = C0(d, angles) be so large that at depths >=
C0 (m+1) lambda the shells of y and x_- coincide up to a small fraction. Let N lambda
be the smallest of the depths 2^J u 2^j, j >= 0, that is >= C0 (m+1) lambda. Then
N <= N_m := 2 C0 (m+1) + 2^(J+1) sqrt L, and N lambda <= L0/8, because 2^J u < L0/16 and c6 is
small against 1/C0.
(3b) P_y( BAD is hit before tau and before the next arrival G^(i+1), and at that
time lambda < rho(X) <= R' N_m lambda ) >= c7 (m+2)^-beta.
Route: from y down to depth K lambda, K = K(d, angles), where K is changed by a factor in
[1,2] so that K lambda is 2^J u times a power of 2 (the constants are uniform in this); then
down to depth N lambda, where the free cones of y and x_- overlap; then up to depth 2^J u below x_-;
then a jump to fine points v at depth u; then into G1. That is C + C log(m+2) steps.

*Two exceptional sets in the middle steps.* Take a step from a fine p, let v >= K lambda
be the smaller of the depths at its two ends. Up to a constant factor in its
probability it runs at distance >= c v from the boundary of Omega_p, c = c(d, angles).
Steps down: p + C^-(alpha0) is inside Omega_p, and p itself has distance >=
c0 rho(p) >= 2 c0 c1 v. Steps and jumps up: let g = min(c5, c'')/8, c'' from
(3e). All but a fraction g of the fine points p' at the upper depth that can be reached
from p in this step lie in Omega_p at distance >= c v from its boundary. For otherwise the
path from p would be at the others with probability >= c(J) g - delta', as in (3c), and as
they are free at depth v, tau and tau_Omega would differ by at least c v^2 with probability >=
c(J) g/C > delta'. Every target of the route keeps at least half of its points when this
fraction is taken away. For the remaining p', p' + C^-(alpha0) is inside Omega_p and p is in p' + C^-(alpha'), so a thin tube from p to
p' keeps this distance. It has to be measured by v and not by lambda: Prop 1 at p sees
only time differences above delta rho(p)^2, and rho(p) <= R (depth of p) can be far
above lambda. K is so large that c K > 4 A'. Each of the following has probability
<= 4 delta' < c4/4 during the step and can be excluded:
 - meeting {rho <= lambda}: such a meeting leads to an exit within lambda with
   probability >= 1/2, and then tau and tau_Omega differ;
 - meeting {rho > R' N lambda}: we use only p with rho(p) <= R (depth), by (2b) all but
   4 eps, so the boundary of Omega_p is within R C N lambda, and for R' large such a
   point makes tau and tau_Omega differ with probability >= 1/4.
If BAD is hit during such a step, the goal is reached, with the right value of rho.

(3d) *First step, from y.* rho(y) is in [lambda/A', lambda]. Let d(q) be the distance
to the boundary of Omega_y. Omega_y - v theta is inside Omega_y for v > 0, so
d(q - v theta) >= d(q). Consider the event that the path follows the segment from y to
y - 1.5 K lambda theta at constant speed with error <= eta lambda, where
eta = min(1/100, c0/(2A')). As d(y) >= c0 rho(y) >= c0 lambda/A', the path then keeps
distance >= c0 lambda/(2A') from the boundary of Omega_y. So if it died in D before the
end, tau and tau_Omega would differ; this has probability <= C delta'. The free motion
follows the segment in this way with probability >= cK > 0, cK = cK(d, angles) (eta
depends on these only), and ends with density
bounded below in a ball inside S(y, K lambda). On this event d(X_t2) >= d(X_t1) -
lambda/50 for t1 < t2. Up to probability C delta' the path meets no q with
 rho(q) <= lambda and d(q) >= 1.01 lambda, nor q with
 rho(q) > 2 A' lambda and d(q) <= 1.1 lambda,
because at each such q tau and tau_Omega differ with probability >= 1/4 (in the second
case by the choice of A'). So once rho > 2 A' lambda has occurred, d > 1.1 lambda, then
d >= 1.08 lambda, and rho > lambda from then on: there is no new arrival G^(i+1). BAD
is hit with probability at most a(y) <= c* <= cK/8. eps is small compared to the part
of S(y, K lambda) in which the path ends, and to cK. So with probability >= cK/2 the
path arrives at fine points, good for chains, with rho <= R (depth), at depth K lambda,
before tau, BAD and G^(i+1), and there rho > 2 A' lambda has occurred: these points are
free, so rho >= 2 c1 K lambda.

(3e) *Last step, into G1.* The points of G1 are in BAD, so Prop 1 is not available at
them; but they are free. Let D' = (D intersected with B(x_-, 4u)) minus {rho <= lambda};
D' is open, since rho is lower semicontinuous. Its killed density p' is symmetric. Let q be in G1 and
t = (c1 u)^2. The path from q leaves D before sigma(q, 2 c1 u) with probability <= eps,
and meets {rho <= lambda} before sigma(q, c1 u) with probability <= 2 eps. So
p'_t(q,v) >= c u^-d for all v in B(q, c1 u/2) up to a set of measure C eps u^d. Put
w(v) = int over q in G1 of p'_t(v,q). By symmetry the integral of w over S(x_-,u) is >=
c |G1|, while w <= C |G1| u^-d. So w >= c |G1| u^-d >= c eps on a fraction c'' of
S(x_-,u), and c'' does not depend on eps. As 7 eps < c''/2, half of these v are fine
with rho(v) <= R u. They are reached from depth 2^J u by a jump, with probability >=
c c'' - delta'. From them the path is in G1 at time t with probability >= c eps,
inside B(x_-, 4u) and without meeting {rho <= lambda}. Such a path stays within 8u of v,
and the boundary of Omega_v is within R u of v, while N lambda >= 2^J u. So for R' large it
meets {rho > R' N lambda} before with probability <= 4 delta' < c eps/2, as in the middle steps. So BAD is hit, with lambda < rho <= R' N lambda.

Multiplying the C + C log(m+2) probabilities gives (3b).

*Sum.* The existence of x_- as above within distance C(m+1) lambda of y depends
only on y. The set of all y at which (3b) holds is measurable and contains all y that
occur; so what follows bounds the outer probability. So P(t_h in this case) <= sum over k, i, m of
2^-m c7^-1 (m+2)^beta P( G_k^i < T_BAD < G_k^(i+1) ^ tau,
lambda_k < rho(X_{T_BAD}) <= R' N_m lambda_k ).
For a given path and m, the value rho(X_{T_BAD}) allows at most log2(R' N_m) + 1
values of k, and for each k only one i. So the sum is at most
sum_m 2^-m c7^-1 (m+2)^beta (log2(R' N_m) + 1) P(T_BAD < tau) = C a(x1). QED

By (0), a(x1) <= Q(x1)/kappa. Choose x1 so that with probability >= 9/10 the path
stays in Y until tau, where
Y = {x in D \ BAD* : |x - x1| < c6 L0, e(x) > L0}.

## Step 4. One Lipschitz domain

W = all boundary points of D that are limits of x_n in Y with rho(x_n) -> 0. On the
event above X_tau is in W a.s.

**Claim.** y in Y, w in W: y is not in w + C(alpha2).
Suppose it is, h = |y - w|. If h > L rho(y), replace y by a fine point z below y at
depth about h/2 with w in z + C^-(alpha'); then rho(z) >= c1 h. Else z = y. So z is
in D \ BAD, and with H = max(h, min(rho(z), L0)) the ball B(w, c9 H) is deep inside
Omega_z: by (1c) P_z(X_tau in B(w, c9 H/2)) <= delta'. (If rho(z) > L0, then H = L0, since
h <= 2 c6 L0, and s = min(rho(z), r/M) may be far above H. Then use (1c) with the ball
B(z, c0 s/2): it contains B(w, c9 H) and the way from z to the points p below, because c6 and
c9 are small against c0.) Take x_n -> w and u = z3 H,
z3 small: S(x_n,u) is inside B(w, c9 H/4), and by (2b) most p in it have
rho(p) <= R u <= c9 H/4. z reaches these p with probability >= c(z3, L), and from p
the path leaves D within c9 H/4 of p with probability >= 1/2. Contradiction. QED

F = union of w + C(alpha2), w in W; Omega* = R^d minus closure(F), the region under
a Lipschitz graph. On the event above the path avoids the open set F before tau and
X_tau is on the boundary of F, all of whose points are regular for F. So
tau = tau_{Omega*} on this event.

## Step 5. Lipschitz domains, end

Omega* Lipschitz: harmonic measure is absolutely continuous to surface measure
(Dahlberg 1977; stated for the region above a Lipschitz graph in arXiv:2501.18273,
Theorem 2.9), so by Rademacher there is a tangent plane at
X_tau a.s. Then A is inside the closed half sphere. It is all of it: let g_j = first time the distance
to the boundary is <= 2^-j. For every eta there is C with
P(|X_tau - X_{g_j}| <= C 2^-j) >= 1 - eta for all j, so a.s. this happens for
infinitely many j with some C. At such times the picture around X_{g_j} at scale
2^-j is nearly the half space, where every open cone of inward directions at the
exit point is visited with probability bounded below. If a cone were avoided near
tau with positive probability, this would contradict Levy's 0-1 law as in Step 0.

So with probability >= 9/10 under P_{x1}, A is a closed half sphere. But
P_{x1}(T) >= 1 - Q(x1) > 9/10, and on T it is not. Contradiction. QED

**By-product.** (Same proof, with "A is not a closed half sphere" left out of T, up to
the end of Step 4, for countably many theta, alpha0, r.) Up to probability 0, {A is not the whole sphere} is covered by countably
many events on each of which, from some time before tau on, D and one Lipschitz graph
domain have the same exit time. Countably many are enough: take a countable family of
such events that covers as much of the probability as possible. If a part of positive
probability were left, Step 0 would give a point x1 with P_{x1}(left part) > 9/10 and
Q(x1) tiny, and Steps 1 to 4 a further domain whose event meets the left part with
positive probability under P_{x1}. This probability is harmonic in the starting point,
so it is positive from the original starting point too, a contradiction.

## Order of the constants

1. d, alpha0, alpha', alpha1, alpha2.
2. c0, c1, A', eta, c5, c9 (against c0), C0, C2; then K, cK, J, K3, I, R, c'', z3. None depends on eps, L, delta.
3. eps (small against c5, c'', cK and the end ball in (3d)).
4. c6 (against c0, 2^-J and 1/C0); then L (against c6, 2^K3 A', K A', 2^I).
5. delta (against eps^2, c4, c(I) eps, c(J,K3), c(J) c5, c(J) c'', c(L) eps, c(z3,L),
   4^-(J+K3) R^-2, cK, eta, 1/K); then kappa, M.
6. c* (against c(L) eps in (2a) and cK/8).
7. R', C, c7, beta.
8. x1: Q(x1) and rho(x1)/r small.
c4 depends on 1 to 3 only. L does not depend on c*.

## Attempts at a counterexample, and why each one heals

- **Product with a line.** Planar domain times R: the free coordinate gives nothing
  that the plane does not have already.
- **Walls with holes, a new wall behind each.** Hope: a fraction p_k of the exits
  moves behind the wall at scale k, seeing the region above a point costs p_k^2, so
  sum p_k = oo with sum p_k^2 < oo would turn the normal for ever without filling
  the sphere. It heals: at the mouth of a hole the path sees wall on both sides, a
  BAD place, with a probability that does not depend on p_k. Going in without
  seeing it means hugging the wall, which is exponentially rare (Step 3).
- **Rough surfaces, normals turning at every scale** (Wolff snowballs). For graph
  domains the direction v of grad G gives a submartingale phi(v): the Laplacian of
  phi(grad G/|grad G|) is a trace against the square of the trace-free Hessian of
  G, and for a cap strictly inside a half sphere a convex phi makes it positive in
  every dimension. So the normal converges.
- **Dust** (small grains near the surface). Exits on the grains can be summable, q_k,
  while the direction of grad G is disturbed with probability about sqrt(q_k) in
  dimension 3. So the submartingale above is not a proof for general D. The path
  itself does not notice the grains, so A does not change.
- **Rare long tunnels at sparse scales.** Same mechanism as the holes.

## Other work

It is described on the page of the claim. We found no earlier answer for all open sets.
