---
rg: 2
id: fleming-viot-steep-lipschitz-domains-full-proof
kind: route
target: fleming-viot-particles-in-steep-lipschitz-domains
requires: [soft-periodic-killing-gives-particle-clouds-a-speed]
title: "Full proof: three or more Fleming-Viot particles can die infinitely often in finite time in a bounded Lipschitz domain with steep walls"
---

This is the full proof of the theorem on the page `fleming-viot-particles-in-steep-lipschitz-domains`. That page has the question, its source, an
outline, what was known, and what we tried. In the text below `c` and `C` change from line to line. AI agents wrote
this text, and no human expert has read it.

**The process.** N particles move as independent Brownian motions in a domain D of R^d. A particle that hits the boundary dies and
is reborn at once at the place of one of the other N-1 particles, chosen uniformly. τ_∞ = limit of the times of death. With
soft killing at rate k the deaths come at rate k(place) instead. FV = this process.

**Lemma 1 (current).** For every N ≥ 3 there is a smooth periodic rate k > 0 on the line with max k ≤ 4 min k for which the
FV process with soft killing k has speed v not 0. (Speed = limit of place/time, the same for all particles, from every start.)

This is a theorem of Lin and Lu, arXiv:2610.18802, Theorem 3.3, with (3.22) for the ratio max k / min k and Corollary 3.5 for the limit (a preprint; we have not checked their proof). The page `soft-periodic-killing-gives-particle-clouds-a-speed` has their statement and a
second proof that does not use their paper. This page is the step from Lemma 1 to the following theorem.

**Theorem.** Let N ≥ 3 and d ≥ 3. Then there is a bounded connected Lipschitz domain D in R^d
in which τ_∞ < ∞ with positive probability, from every start.

**What is quoted.** Lemma 1. Nothing else beyond textbook probability and analysis. Section 5 has a proof of the fact on many small holes that is needed there (Lemma A); the method is that of D. Cioranescu and F. Murat, *A strange term coming from nowhere* (Topics in the Mathematical Modelling of Composite Materials, Birkhäuser 1997, pages 45-93).
Lin and Lu also build, for each N ≥ 3, a bounded domain in R^3 in which τ_∞ < ∞ with positive probability: a ball without infinitely many small
balls that shrink to one boundary point. A bounded Lipschitz domain has only finitely many boundary components, so theirs is not one.
The construction below is a different one.

**In and out.** Reflect k if necessary, so that v > 0, and put k_out = k, k_in(s) = 4 k_out(-2s). Since -X(4t)/2 is the FV process with rate k_in
when X is the one with rate k_out, k_in has speed -2v; and k_in ≥ 4 min k ≥ max k ≥ k_out. So more killing can turn the current round. That
is all a Lipschitz graph {y > f(z)} asks for: more obstacles further down.

**Conventions.** N ≥ 3, m = d-1 ≥ 2, x = (z,y), z = (s,z'), ρ = 1/4, J = 4.
c, C: constants that depend on N, m and the fixed tubes, NOT on Λ, A.
Powers: "Λ^C" with C not depending on the exponent of A. A = Λ^(C0), C0 chosen last.
"Line" = ancestral line. "Frozen" = cross-section does not depend on y.

**The main constants, in the order in which they are chosen.** Each depends only on those above it. (Auxiliary ones are introduced where they are used: K1 and M' in section 2, before T; s0, and then n, t0, L and η of section 5 (not the η of section 1), before h; C_A in section 0, after A; c1 and c2 in section 6.)

| constant | choice | where |
|---|---|---|
| N, m, ρ, J | N ≥ 3, m = d-1 ≥ 2, ρ = 1/4, J = 4 | given |
| k_out, k_in | from Lemma 1, speeds v > 0 and -2v, k_in ≥ k_out | above |
| h, then W | mesh h so small, then side wall W so large, that the hard tubes still have an outward and an inward speed; then fixed | section 5 |
| r0, c0 | smoothness radius in (G1); smallest scale at heights above ρ^2 A, depends on ρ and J only | sections 0, 1 |
| κ, η | small, depend on N and r0; success of phase 2 with probability ≥ 0.29 - Cη/r0 ≥ 1/5 | section 1 |
| T, K, α, q | T large (vT - C ≥ 1), K = T^2, then α small, q = 1 - α/2 < 1 | section 2 |
| K' | large, after α: distance from the end of a piece after which D is used | sections 2, 3 |
| C1, p, C2, K", C3, C0 | C1, then p > max(C1, 4), C2 > 2p, then K" with α K" > 2 C2 and C3 large against C2 and K", then C0 above all exponents met before | next paragraph, section 3 |
| Λ, A | Λ large, A = Λ^(C0), h1 = ρ^(1/3) A, h2 = ρ^(2/3) A, T_b = Λ^p | sections 0, 3 |
| δ, r | after Λ and A: δ small, r^2 = δ | section 6 |
| n | after δ: number of deaths that are followed in step 3 | section 6 |
| ε | after δ and n: tilt, small; the Lipschitz constant is ≤ C/ε | section 6 |
| M, k0 | lid above the graph; first scale at which the bounded domain agrees with D_ε | section 7 |

The letters c and C change from place to place. They depend on N, m, the tubes and what has been chosen by then; before section 6 never on Λ or A.

The probabilities: one step goes down first (the size l falls by the factor ρ before it rises by 1/ρ) with probability ≥ 4/5 - 0.01 - o(1) ≥ 3/4 in D* (section 4) and ≥ 2/3 in D_ε (section 6); a walk that
goes up (the number k of the scale grows) with probability ≥ 2/3 and else down never falls below its start with probability ≥ 1 - (1/3)/(2/3) = 1/2 (section 7).

**Order of the exponents.** No fixed numbers. First C1 = C1(N,m): every "in time Λ^C" and "with
probability ≥ Λ^(-C)" in sections 1 and 2 (leaving the free ball is the expensive one: all N lines must be
near its entrance together). Then p > max(C1, 4) (4: the spread Λ^2 must be << T_b^(1/2); block length Λ^p, near zone Λ^(2p)). Then C2 > 2p (distance
reached in R). Then C3 (log steps in R) and the probability Λ^(-C) of R. Last C0, A = Λ^(C0). Nothing earlier
depends on anything later.

## 0. The ideal domain D*
**The horn.** Around the positive s-axis of R^m lies a horn that shrinks to 0: for each integer j the piece ρ^(j+1) Λ < s < ρ^j Λ is a tube
of scale ρ^j, that is ρ^j times a fixed tube of section 5 (side wall |z'| < W, small round obstacles with the same centres for both
patterns). The obstacles have the radii of the pattern "out" (current towards larger s) or "in" (towards 0); those of "in" are larger. At
the junctions s = ρ^j Λ there are funnels of length ≤ C ρ^j. s also denotes |z| in the free balls below; in the horn the two differ by
≤ C ρ^j/Λ, which changes nothing.
**The cross-sections.** μ = (1+ρ) Λ/2. Each is contained in the one before:
- E_0: "in" for s > Λ, "out" for s < Λ. One place where the currents meet, a SEAT: Λ.
- E_0': as E_0, but "in" also on (ρ Λ, μ). Two seats, Λ and ρ Λ, with a ridge at μ.
- E_1 = ρ E_0: "in" for s > ρ Λ, "out" below. One seat: ρ Λ.

In E_0 and E_0' the horn ends at s = ρ^J Λ in the FREE BALL |z| < ρ^J Λ, which has no obstacles; in E_1 the free ball is ρ times
smaller, and the shell between the two is filled up to the horn. E_j = ρ^j E_0, E_j' = ρ^j E_0'.
**The heights.** D* has the cross-section E_0 for h1 < y ≤ h_-1, E_0' for h2 < y ≤ h1, E_1 for ρ h1 < y ≤ h2, and so on, with
h1 = ρ^(1/3)A, h2 = ρ^(2/3)A, h_-1 = h2/ρ, h_-2 = h1/ρ, all multiplied by ρ^j for the other slabs. So ρ D* = D*, and the cross-sections
E(y) grow with y. Floor y = 0.
Zone changed at h1: s in (ρ Λ, μ). At h2: (μ, Λ) and the outermost shell of the free ball.
**Why this works (not used below).** A cloud in the seat Λ does not notice h1, a cloud in the seat ρ Λ does not notice h2. So the cloud is
pushed in y only while it changes its seat, and between two changes of seat y has to travel a distance of order A.
**Size.** l(x) = max( max y_i / A , ρ^2 max s_i / Λ ). l can jump down at a death, but never up.
**Smoothness, one construction for all steps.** Each of the slab sections is a smooth set E_a = {F_a < 0}, F_a smooth
at the local scale, grad F_a not 0 on {F_a = 0}, and F_low ≥ F_up for neighbouring slabs (nested). In a layer of
height ~w below a threshold put F(z,y) = F_up + (1-χ) (F_low - F_up), where χ is smooth, a function of y and w(z), equal to 0 below the
layer and to 1 above it, with d χ/dy > 0 inside. Here w(z) is a smooth version of the local scale, w(ρ z) = ρ w(z). The floor is
the same with F_low = 1 in the layer 0 < y < w(z). D* = {F < 0}. Then dF/dy ≤ 0, and grad F is not 0 on {F = 0}:
put g = F_low - F_up ≥ 0. Inside a layer dF/dy < 0 where g > 0. Outside the layers F is F_up or F_low. Where g = 0, also grad g = 0
(minimum), and the term with the z-derivative of χ contains the factor g, so grad F = grad F_up. By compactness and scaling
|grad F| ≥ c/w on the boundary. So:
(G1) at boundary points of local scale w the boundary is C^2 with balls of radius r0 w on both sides;
(G2) outside the free ball the boundary is within C w of every point; (G3) nearby points of D* of scale w are
joined in D* by tubes of width c w and length C w, outside the free ball also to a cross-section 2w lower or higher.
Boundary points have y ≤ C_A |z|.

## 1. Gathering and leaving the wall
d(x) = distance to the wall, w(x) = smoothness scale (G1) at the nearest boundary point. ξ stands for any variable with
P(ξ > u) ≤ C e^(-cu), also given the past. Only (G1), (G2) and N ≥ 3 are used in this section.

**One smooth piece of wall.** Let all labels be in B = B(p, r0 w/4), w = w(p), at wall distances ≤ κ w, κ small. S = sum d_i^2
has drift b with 11/4 ≤ b ≤ C and quadratic variation 4S; a death adds the square of the donor's distance.
(a) S^(-1/4) has drift -(1/4) S^(-5/4) (b - 5/2) ≤ 0 and falls at deaths. So S ever falls to a quarter of its starting value with
    probability ≤ 4^(-1/4) < 0.71.
(b) Lines move little. Cut the time into stages; a stage that starts with S = S0 ends at the next death or when S leaves
    [S0/4, 4 S0]. Its mean length is ≤ C S0, so labels move by ≤ S0^(1/2) ξ in it. S^(1/2) has drift (b-1)/(2 S^(1/2)) > 0, and at a
    death it rises by ≥ c S^(1/2) with probability ≥ 1/(N-1) (the farthest label is picked). So its mean gain in one stage is
    ≥ c S0^(1/2): either the stage lasts ≥ c S0 with probability ≥ 3/8 (drift), or it ends with a death before that with probability
    ≥ 3/8 (jump), as S leaves the interval so early with probability ≤ 1/4. Sum over all stages: the mean of sum S0^(1/2) is
    ≤ C κ w. So all lines together move by ≤ C κ w in mean, however many deaths there are.

**An attempt**, from any configuration, labels at any scales. Let i be the label with the largest wall distance σ, p its place.
Phase 1. I = {i}. A label that dies and picks a member of I joins I. The phase ends well when all labels are in I. It ends
    badly when a label picks somebody outside I, or a member of I dies or gets σ/4 away from p, or after time σ^2. It ends well
    with probability ≥ c: a label j has d_j ≤ σ, so it hits the wall within a small multiple of σ^2 with probability ≥ c (outer
    ball if σ < w_j; if not, (G2), or in a free ball its solid wall), and it picks a member of I with probability ≥ 1/(N-1). In this phase every label dies at most
    once more before the end. At a good end all are within σ/2 of each other, at wall distance ≥ 3 σ/4.
Phase 2, only if σ < η w(p), η small. All labels are near one smooth piece of wall. It ends well when S ≥ N η^2 w^2, badly when S has
    fallen to a quarter or somebody leaves B. By (a), (b) with κ = N^(1/2) η and Markov's inequality it ends well with probability
    ≥ 0.29 - C η/r0 ≥ 1/5. Its mean length is ≤ C η^2 w^2 (drift of S). Then the largest distance is ≥ η w: do phase 1 once more.
If all phases end well, the attempt succeeds, and we have a REGULAR GATHERING: all labels are within σ/2 of each other, at wall
distance ≥ σ/2, with σ ≥ (η/2) w. If a phase ends badly, the attempt has failed and the next one starts from there.

**G.** From every x an attempt succeeds with probability ≥ c, and it lasts C w^2 ξ, w the scale of the farthest label (C Λ^2 ξ if
it is in a free ball). Hence, if all scales are ≤ C: with probability ≥ c, within time C Λ^2 (C w^2 if nobody is in a free ball), all particles
descend from one particle of x, lie within σ/2 of each other and at distance ≥ σ/2 from the wall ("regular"), where
c w ≤ σ ≤ C w outside the free balls, and c w ≤ σ ≤ C Λ in them.

**M.** Lines move moderately.
(M1) *From every start, mixed scales or not:* until the first regular gathering every line moves by ≤ C ξ inside tubes of scale
    ≤ C (by ≤ C Λ ξ in a free ball). For the number of attempts is geometric, and in one attempt: in phase 1 a line consists of at most
    N free pieces, and a label in a tube dies in each unit of time with probability ≥ c; in phase 2 everybody stays in B.
(M2) *From one gathering to the next.* After a regular gathering at scale w wait until the first death or for a time w^2, then make attempts
    until the next regular gathering. The step lasts ≥ c w^2 with probability ≥ c, whatever the past, and in it lines move by ≤ C w ξ, as
    long as this is < Λ w (over such distances the scale changes by a bounded factor). Rare long steps: let L = max( s/Λ, y/A ) be
    the size of a place; the scale is comparable to L, up to constants of ρ and J (in a free ball: at least that). In a free ball
    L = y/A whatever s does there: at heights ρ^j h2 < y ≤ ρ^(j-1) h2 its radius is at most ρ^(j+J) Λ, so s/Λ ≤ ρ^(j+J) < y/A. In one
    attempt log L rises by ≤ C ξ/Λ: in tubes s and y move by ≤ C L ξ; in a free ball s stays below its edge and y moves by
    ≤ C Λ L ξ, small against A L. So one step from size L ≤ c0/C to size ≥ c0 has probability ≤ (L/c0)^(c Λ).
(M3) *Conclusion.* In time T ≥ 1, for every start: P( some line moves by more than CT + u inside the tubes of scale in [c0, C] )
    ≤ C e^(-cu) + C T e^(-c Λ). Proof: by (M2) at most CT + v gatherings happen at scales ≥ c0/C, except with probability e^(-cv);
    each step and the start (M1) move lines by ≤ C ξ. A line can be in these tubes between two gatherings at much smaller scale
    only by one of the rare steps in (M2); in the mean there are at most C (1 + T/L^2) steps at size ~L, and the sum of
    (1 + T L^(-2)) (L/c0)^(c Λ) over L = c0/C, c0/C^2, ... is ≤ C T e^(-c Λ). The extra term does not decay in u. So for MEANS (M3) is used only
    for bounded quantities: values of s up to C Λ (D, D'), where exp(α * move) ≤ e^(α C Λ) and α is small against c, and heights
    up to A/ρ, where the process is stopped (section 3).
    Heights: above ρ^2 A the scale is ≥ c0, and at places with s ≤ C Λ and y ≤ A/ρ it is at most C Λ. So in time Λ^C lines change their
    height by ≤ Λ^C there, except with probability e^(-c Λ) (C larger on the right), also when other particles sit in tiny tubes
    far below.
Copying never raises max y or max s.
(M4) *Finitely many deaths.* In D* and in the domain D_ε of section 6, from every start: in finite time, before l ≤ ρ for the first time, there are only
    finitely many deaths. Proof. (i) One attempt has finitely many deaths. Phase 1 has at most N. Phase 2 lasts a finite time, and S stays between two
    positive bounds in it. Between deaths log S has drift (b-2)/S ≥ 0 and a finite bracket. A death never lowers S, and with probability ≥ 1/(N-1) (the
    farthest label is picked) it multiplies S by at least 1 + 1/(N-1). So infinitely many deaths would send S to ∞, against the upper bound.
    (ii) The number of attempts until a regular gathering is geometric. (iii) If l > ρ at a regular gathering, then all particles are near one place of
    size L ≥ ρ, so its scale is ≥ c, and by (M2) the next step lasts ≥ c with probability ≥ c, whatever the past. So only finitely many gatherings
    happen in finite time before l ≤ ρ.

## 2. One-way drift
**D.** Let T_out be the tube with speed v > 0. There are K, T, α, q < 1, depending on the tubes, ρ and J only, such that the following holds. Let
the particle with the smallest s lie in an "out" piece (scaled to scale 1) at distance ≥ K from its ends, let e be the left end of the piece, let
ALL particles have s ≤ ρ^(-J-5) Λ at time 0, and let the heights stay in a frozen range. Put R = max( min s(T), e ) - min s(0). Then
E exp( -α R ) ≤ q, wherever the other particles are.
(The bound on s is needed: at scale w a gathering takes a time of about w^2. The cap from below is needed too: to the left of e there may be the
free ball, where lines move by C Λ ξ.)
Proof. R < -u forces some line to move by u inside the piece itself. So by (M3) P(R < -u) ≤ C e^(-c(u - CT)) + C T e^(-c Λ); as R ≥ -C Λ, the last
term costs at most C T e^(α C Λ - c Λ) in the mean below. Let K = T^2. Call it a MISHAP if before T somebody gets to the left of e, or to
a scale above a constant C(ρ,J). By (M3) this has probability ≤ C e^(-cK) + C T e^(-c Λ), since all particles start at s ≥ min s(0) ≥ e + K. By
Cauchy-Schwarz and the tail of R, mishaps change E min(R,K) by at most C K e^(-c T^2) + o(1), o(1) for Λ -> ∞. Without a mishap nobody is in
a free ball and all scales are bounded. So the first regular gathering time θ has a geometric tail, not
depending on T. If the cloud at time θ is at distance ≥ K/2 from the right end, then it sees
only the periodic tube until T, except with probability e^(-cT). By G the process in the periodic tube modulo
period is uniformly ergodic, so E min s(T) ≥ s(θ) + v(T-θ) - C. If the cloud is within K/2 of the right
end or beyond it, it is already K/2 to the right of min s(0) and loses at most CT in mean. In both cases
E min(R,K) ≥ vT - C ≥ 1 for T large. Now exp(-α R) ≤ 1 - α min(R,K) + α^2 (K^2 + R^2 1{R<0}) exp(α R^-);
the exponential lower tail of R bounds the mean of the last term, and α small gives q = 1 - α/2.
*How D is used.* Let min s(0) = e + x. The process exp( -α max(min s(nT), e) ) is a supermartingale as long as min s(nT) ≥ e + K and the cloud has not come
to within K of the right end, and when min s(nT) < e + K for the first time it is ≥ exp(-α(e + K)). So this happens before the right end is
reached with probability ≤ e^(-α(x-K)). Between two times nT somebody gets to the left of e with probability ≤ C e^(-c x_n) + C T e^(-c Λ), x_n = min s(nT) - e
(M3); with α ≤ c the sum over n of the means of e^(-c x_n) is ≤ C e^(-α x). So from x = K' large the cloud reaches the right end, and nobody enters the
ball before, with probability ≥ 1/2; from x = K" log Λ, for any constant K", except with probability C Λ^(-α K").

**D' (max s in an "in" piece).** Let max s(0) lie in an "in" piece (scaled to scale 1) at distance ≥ K from its ends. Then
E exp( α (min( max s(T), Λ/ρ ) - max s(0)) ) ≤ q. The proof is that of D. All scales are at most C from the start, as all particles have
s ≤ max s(0); so no further bound on s is needed. The cap Λ/ρ (beyond the end of the piece) makes the variable bounded by C Λ, as (M3) asks.
Below, max s(T) means the capped value. Two things are different.
(i) Other particles can sit in the free ball, and then gathering is slow. Make attempts as in section 1, from the label farthest from the wall. If it is in a
tube, then in bounded time and with probability ≥ c all gather outside the ball. If it is in the ball, then within time min(σ^2, 1), σ its wall distance, and with
probability ≥ c it stays in the ball, and every label in the tubes dies and every label that dies picks one near it; then all are in the ball. So up to
time T/2, except with probability e^(-cT), either the cloud has gathered outside the ball, or all particles were in
the ball at some time; then max s has fallen by ≥ c Λ >> K, and by M it does not regain more than CT.
(ii) D' is needed down to the floor: the piece s > Λ/ρ is "in" at every height below A/ρ. Near the floor
(height < K1) the s-part is not autonomous. From there, with probability ≥ c, the cloud gathers at height 2 K1; then V
(section 3) reaches height T^(1/2) M' before K1 with probability ≥ c/(M' T^(1/2)), and from there it stays away for a
time T with probability ≥ 1/2. So the number of visits near the floor in time T has mean ≤ C T^(1/2) with exponential
tail at this scale. Between two visits max s - v_in t + (bounded corrector of the
periodic process) is a martingale for the filtration of the z-parts, the genealogy and the y-noise together, since the z-parts do not feel the
y-noise there. The next visit is a stopping time of this filtration, so the martingale may be stopped there. Each visit, with
the following time of equilibration, moves the lines by O(1) in mean. The corrector is bounded only up to the spread of the cloud, whose maximum over
[0,T] has mean ≤ C log T. So E (max s(T) - max s(0)) ≤ -|v_in| T + C T^(1/2) log T ≤ -1 for T large, for
every start, on the floor or not. (Out pieces exist only at heights ≥ cA, so D needs no floor.)

**Seats.** Cross-section E_0 frozen, and all particles have s ≤ Λ/(2 ρ^3) at the start. (a) From every such start, all particles are within
Λ/100 of Λ (in s) at some time ≤ Λ^C, except with probability e^(-c Λ). (b) From there nobody leaves (Λ - Λ/10, Λ + Λ/10)
within time Λ^C, except with probability e^(-c Λ). The same for E_0' with the two seats Λ, ρ Λ in (a) and
(b), and for the copies E_1, E_-1', E_-1, with the same bound on s (these are all the slabs between the heights ρ A - Λ^C and A/ρ).
By D', no particle passes Λ/ρ^3 in time Λ^C, except with probability e^(-c Λ). Until then D may be used at every time nT; all
that follows is until then.
Proof. (a) It is enough to succeed with probability ≥ Λ^(-C) in time Λ^C from every start. Free ball: with
probability ≥ Λ^(-C) in time Λ^2 all N are outside at the same time and gathered K' beyond its edge (each one
is outside a fraction ≥ Λ^(-C) of the time). In an "out" piece use D as above:
from K' beyond the left end the cloud reaches the right end first with probability ≥ 1/2, in time C Λ. Funnels
and junctions: gather (G) and walk through (G3), probability ≥ c. There are at most J+4 pieces. Pieces to the
right of the seat: same with max s. Near the ridge μ: gather and step K' to one side.
Spread clouds: with particles on both sides of μ neither half of D applies, so every attempt starts with
a gathering. Outside the free ball this takes time O(1) with probability ≥ c from every start, and only then is
a direction used. Junctions: going inwards the cloud enters cells 4 times smaller, so the killing there is
16 times larger and selection works against the crossing. The contrast is a fixed number, the junction a fixed
finite piece, so gathering K' beyond it has probability ≥ c (depending on N and the junction, not on Λ), and
then D keeps the cloud there with probability ≥ 1/2. This is the only place where the current meets a large contrast.
(b) M_n = exp(-α(max(min s(nT), e) - Λ)), e the left end of the out piece next to the seat (it is not the innermost one, as J = 4), satisfies
E[M_(n+1)|.] ≤ q M_n + C as long as min s ≥ e + K;
so E M_n ≤ M_0 + C', and Markov's inequality with M_0 ≤ exp(α Λ/100) gives e^(-c Λ). Same for max s with D'.

## 3. The martingale and the pushes
**Stopping.** In sections 3 and 4 the process is stopped at the time τ* when some height reaches A/ρ or some particle has s > Λ/(2 ρ^3). The largest
height and the largest s are continuous between deaths and never jump up. From a start with l ≤ 1 + o(1), so s ≤ (1 + o(1)) Λ/ρ^2, the second
happens in time C A^2 with probability ≤ e^(-c Λ) only: "in" media fill everything right of Λ/ρ at all heights below A/ρ, and D' holds
there. "Every configuration" means every one before τ*.
Frozen cross-section: let m_i(z) be the probability that i is the ancestor of all particles far in the future.
V = sum_i m_i(z) y_i. The z-parts and the genealogy do not feel the y-noise, so V(t) = lim_T E[y_1(T)|F_t] is a
martingale, and |V - y_i| ≤ spread, with exponential tail at scale Λ^2 after the first gathering.
D*: use V with the cross-section of the slab where the cloud is; look at blocks of length T_b = Λ^p.
Judge a block by its START only. For a threshold h it is NEAR-WRONG if the cloud is within Λ^(2p) of h and not in the RIGHT SEAT of h, NEAR-RIGHT
if it is within Λ^(2p) of h and in the right seat; if it is near no threshold it is FAR. "In the seat" means: at the start of the block all particles are within Λ/100 of it (in s, at the scale of
the seat). At the start of the next block this holds again, except with probability e^(-c Λ), since by the inequality for M_n in Seats (b) the mean of
M_n is bounded after a time Λ^C.
Right seats: h1: Λ. h2: ρ Λ. h_-1: Λ. h_-2: Λ/ρ.
Far: nobody reaches a threshold in this block or the next, except with probability e^(-Λ^c), as T_b^(1/2) << Λ^(2p). Near-right: the zone changed
at h is visited in this block or the next with probability ≤ e^(-c Λ) (Seats (b), h does not change the seat), and until then the
frozen processes above and below h agree. In both cases |E[V_(n+1)|F_n] - V_n| ≤ C A e^(-Λ^c),
as 0 ≤ V ≤ A/ρ until τ*.
Near-wrong: |E[V_(n+1)|F_n] - V_n| ≤ Λ^C + (A/ρ) Λ^C e^(-c Λ) ≤ 2 Λ^C (M; the rare moves are bounded by A/ρ).

**R (leaving a threshold).** Take the side of h on which only the right seat exists (h1: above, h2: below, h_-1: below, h_-2: above). From every
configuration within Λ^(2p) of h: with
probability ≥ Λ^(-C), within time Λ^C, all heights are at distance ≥ Λ^(C2) from h on that side and stay
at distance ≥ Λ^(C2)/2 for a time long enough for "Seats (a)".
Proof. If the cloud is on the other side, V is a martingale there and comes back to h before going twice as far
with probability ≥ 1/3. At h: a cloud in the free ball first leaves it and gathers K' beyond its edge (probability
≥ Λ^(-C1) in time Λ^2, so heights move by about Λ only). It may now be about Λ away from h, perhaps on
the wrong side: let V come back to h once more (probability ≥ c in time C Λ^2; for K' large D keeps the cloud
out of the ball meanwhile with probability ≥ 1/2; both together, because the height along a line is Brownian given the z-parts
and the genealogy). Then gather and walk one unit in the wanted
direction (G, G3), C3 log Λ times in a row: probability ≥ Λ^(-C). At height C3 log Λ beyond h the
cross-section is frozen until somebody comes back to h. V reaches distance Λ^(C2) before (C3/2) log Λ with
probability ≥ c log Λ / Λ^(C2), and the event that a particle is (C3/4) log Λ away from V at some time in between
has probability ≤ Λ^(-2 C2) if C3 is large [the cloud is K" log Λ beyond the edge of the free ball, K" large, after the
log steps, sideways steps included, and D keeps it out for time Λ^(3 C2) except with probability
Λ^(-2 C2) (once it has reached the right end of the piece, each return costs e^(-c Λ)); outside the ball the spread has an exponential tail at scale 1]. Then a Brownian path of length Λ^(C2) - o() stays away for time Λ^(C2).

**B (few near-wrong blocks).** Horizon C A^2. b = number of near-wrong blocks, Z = number of times V goes from one threshold to
another. Then E b ≤ Λ^C (1 + E Z).
Proof. Fix h. On one side of h only the right seat exists: h1 above (E_0), h2 below (E_1), h_-1 below (E_0), h_-2 above
(E_-1). By R and "Seats", each near-h block in the wrong seat leads to the right seat within Λ^C blocks with
probability ≥ Λ^(-C), whatever happened before and also after long absences. So the expected number of such blocks
until the next right seat is ≤ Λ^C. The right seat of h is a seat in both slabs at h and in the next slab on
one side: it is lost only with probability e^(-c Λ) per block or after V has reached another threshold.
Doob's upcrossing inequality for V = martingale + pushes, thresholds at distance ≥ cA:
E Z ≤ C (1 + Λ^C E b / A). With A ≥ Λ^(2C+1) both together give E b ≤ Λ^C. Total push ≤ Λ^C in mean
(all other blocks together: ≤ C A^3 e^(-Λ^c), which is nothing, as A is a power of Λ).

## 4. Proposition A
For Λ large, A = Λ^(C0), every x with l(x) ≤ 1: P( l reaches ρ before 1/ρ, in time C A^2 ) ≥ 3/4.
Proof. First gathering: time Λ^(C1), max y rises by ≤ Λ^C.
*Low starts.* f = 0 on the open part of the horn, so a low cloud feels the floor and y is no martingale
there. Suppose the gathered cloud is at y ≤ ρ A. If s ≤ Λ/ρ for all, l ≤ ρ and we are done. If
not, l is decided by s alone. At s > Λ/ρ the medium is "in" at every height below A/ρ, and D' holds down to
the floor: exp(α max s) is a supermartingale at times nT while max s > Λ/ρ, except within K of a junction; the junctions are passed as in Seats (a). Below h2 the medium is even "in" for all s > ρ Λ. So max s
falls below Λ/(2 ρ) in time Λ^(C1), except with probability e^(-Λ^c), and never passes Λ/(2 ρ^3), except with probability
e^(-c Λ). In that time y rises by ≤ Λ^C (M), so it stays below ρ A + Λ^C < h2. So either
l ≤ ρ, or y is between ρ A and ρ A + Λ^C. Then V reaches ρ A - Λ^C before h2 with probability 1 - C Λ^C/A, and until then max s
stays below Λ/ρ, except with probability e^(-c Λ). So l ≤ ρ then.
Otherwise V starts at ≤ A + Λ^C; stop it at ρ A - Λ^C and A/ρ - Λ^C. The variance of V grows by ≥ T_b/2 per block
that is not near-wrong (y along a line is Brownian given the genealogy, V differs from it by the spread, which is ≤ Λ^2 except
with probability e^(-Λ^c), and T_b^(1/2) = Λ^(p/2) with p > 4), so the exit time has mean ≤ CA^2, and by Markov's inequality it is ≤ C A^2, with a larger C, except with probability ≤ 0.01.
Optional stopping: P(bottom first) ≥ (1/ρ - 1)/(1/ρ - ρ) - Λ^C/A = 4/5 - o(1). At the bottom the cloud has been
in E_1 for a time >> Λ^C, so it sits at ρ Λ ≤ Λ/ρ: l ≤ ρ. No height reaches A/ρ before V reaches
A/ρ - Λ^C, except with probability e^(-Λ^c), and max s never passes Λ/(2 ρ^3), except with probability e^(-c Λ) (section 3).

## 5. The tubes (Lemma 2)
**Lemma A (small holes act like a medium that kills).** Let 𝕋 be the torus R^m/(LZ)^m, let k > 0 be a C^1 function on 𝕋, and let h = L/n. Around each mesh point c in hZ^m put the closed ball B_c of
radius a_c, where log(1/a_c) = π/(k(c)h^2) for m = 2 and (1/2)(m-2) ω a_c^(m-2) = k(c) h^m for m ≥ 3, ω the area of the unit sphere; h is so small that a_c < h/4. Let P^h_t be the semigroup of Brownian motion killed at the balls
(P^h_t f = 0 on the balls), and P_t the one of Brownian motion killed at the rate k. Then P^h_t f -> P_t f in L^2(𝕋) as h -> 0, uniformly for t in compact subsets of (0,∞) and f in compact subsets of L^2(𝕋).

*Proof.* The method is that of Cioranescu and Murat. Let V_h be the set of v in H^1(𝕋) with v = 0 on all balls.
(A1) Let w = 0 on the balls, w = 1 outside all B(c,h/4), and between a_c and h/4 let w be the radial harmonic function with these boundary values. For v in V_h, integration by parts on the shells gives
(1/2) ∫ ∇w.∇v = ∫ v dλ_h, where λ_h has on each sphere |x-c| = h/4 a uniform mass m_c. For m = 2, m_c = π/log(h/(4a_c)); for m ≥ 3, m_c = (1/2)(m-2) ω / (a_c^(2-m) - (h/4)^(2-m)). In both cases
m_c = k(c) h^m (1+o(1)), uniformly in c.
(A2) 0 ≤ w ≤ 1; ∫ |∇w|^2 = 2 Σ m_c ≤ C, by (A1) with v = w; and ∫ (1-w)^2 ≤ ∫ (1-w) ≤ C h^2, since in one cell ∫ (1-w) ≤ C h^2 m_c. So w -> 1 in L^2 and ∇w -> 0 weakly in L^2.
(A3) Let Q be the unit cube with centre 0, σ the uniform probability on the sphere of radius 1/4, and φ_1 in H^1(Q) a solution of Δφ_1 = σ - 1 with zero normal derivative on the boundary of Q. Scaled to the cells Q_c of side h,
its gradient gives, for v in H^1(𝕋), | ∫ v dλ_h - Σ_c m_c h^(-m) ∫_(Q_c) v | ≤ C h ||∇v||.
(A4) Hence, if v_h -> v weakly in H^1(𝕋), then ∫ v_h dλ_h -> ∫ k v, because v_h -> v in L^2 and Σ m_c h^(-m) 1_(Q_c) -> k uniformly.

*Resolvents.* Let f be in L^2(𝕋), and let u_h in V_h solve ∫ u_h v + (1/2) ∫ ∇u_h.∇v = ∫ f v for all v in V_h. Then u_h is bounded in H^1(𝕋); take a subsequence with u_h -> u weakly in H^1 and strongly in L^2. For smooth φ
put v = wφ. Then ∫ u_h wφ -> ∫ uφ and ∫ f wφ -> ∫ fφ, and
(1/2) ∫ ∇u_h.∇(wφ) = (1/2) ∫ w ∇u_h.∇φ + ∫ φ u_h dλ_h - (1/2) ∫ u_h ∇φ.∇w,
by (A1) for φ u_h, which is in V_h. The three terms tend to (1/2) ∫ ∇u.∇φ, to ∫ k φ u by (A4), and to 0. So ∫ uφ + (1/2) ∫ ∇u.∇φ + ∫ k u φ = ∫ fφ for all smooth φ. This has only one solution, so the whole sequence
converges: R_h f -> R f in L^2(𝕋), where R_h f = u_h (it is 0 on the balls) and R = (1 - Δ/2 + k)^(-1).

*Semigroups.* R_h and R are self-adjoint with spectrum in [0,1]. Let G_t(r) = exp(-t(1/r - 1)) for 0 < r ≤ 1 and G_t(0) = 0. This is continuous on [0,1] for t > 0, and P^h_t = G_t(R_h), P_t = G_t(R). By induction
R_h^j f -> R^j f for j ≥ 1. Approximate G_t uniformly by polynomials without constant term; so G_t(R_h) f -> G_t(R) f. For t in a compact subset of (0,∞) the G_t form a compact set in C[0,1], and all operators are
contractions; this gives both uniformities. ∎

**(A5) The chance to be hit early.** Let x be at distance ≥ η h from all centres. Then, for the periodic medium in R^m, P_x(hit a ball before time t) ≤ e(h,η) + C (t + h^2), where e(h,η) = C h^2 log(1/η) for m = 2 and C h^2 η^(2-m) for m ≥ 3.
*Proof.* Let A_t be the additive functional of λ_h. By (A1), w(X_t) + A_t is a martingale until the first hit, where w = 0. As w ≤ 1, the chance is at most 1 - w(x) + E_x A_t, and 1 - w(x) ≤ e(h,η). For times s ≥ h^2 the Gaussian density averages λ_h
over the cells, which gives at most C t. For times s ≤ h^2 only the nearest spheres count, and they give at most C h^m h^(2-m) = C h^2. ∎

**Soft to hard.** Mesh h, which divides the periods of k_out and k_in, balls of radius a_c around the mesh points c with capacity per cell k(c)h^m
as in Lemma A, k = k_out or k_in, functions of s only. Same centres, k_in ≥ k_out: nested.
Claim: speed_h -> speed as h -> 0.
1. Uniformly in the start and in h: after time sqrt(h) all particles are at distance ≥ η h from the centres, with
   probability -> 1 (h -> 0, then η -> 0). Let S = sum_i ( |z_i - c_i|^2 - a_(c_i)^2 ), c_i = nearest centre, cut off
   smoothly at distance h/3. A victim contributes 0 and a donor something ≥ 0, so a death never lowers S, also with
   several centres. While all |z_i - c_i| < η h, S has drift mN and stays below N η^2 h^2, so by optional stopping
   P(this lasts for a time t) ≤ C η^2 h^2 / t: by time h^2 somebody is at distance ≥ η h. It then survives for a time sqrt(h)
   with probability -> 1, by (A5) with t = sqrt(h). Every other particle near a centre dies or leaves within ~h^2, and
   each death picks the far one with probability 1/(N-1).
2. From points at distance ≥ η h the process converges in law to the soft one: the whole record of deaths up to a fixed time T, with the places of the survivors, and the places of all particles at time T.
   *One particle.* Let p^h_t(z,.) be the density at time t of a living particle that started at z, and p_t the one of the soft process; γ_z is the free Gaussian density at a small time t0.
   By (A5) the particle dies before time 2 t0 with probability at most e(h,η) + C (t0 + h^2). So p^h_(t0)(z,.) differs from γ_z in L^1 by at most this, and p_(t0)(z,.) by at most (max k) t0. The torus: each particle has its own, between two deaths
   only. There its path is Brownian, so it moves by L/2 before time T with probability at most C e^(-c L^2/T), for all h and all starts. The side L is a multiple of the period of k; it depends on T and the error, not on h. So the medium on 𝕋 lifts to
   the periodic one, and the torus only serves to read the displacement. The starts can be shifted by periods of k, for each particle separately and again after each death, into one period cell of k. There the γ_z form a compact set in L^2(𝕋). Lemma A gives
   P^h_(t-t0) γ_z -> P_(t-t0) γ_z in L^2(𝕋), so in L^1(𝕋), uniformly for t in [2 t0, T] and in z; and t -> P_(t-t0) γ_z is continuous in L^1. Hence p^h_t(z,.) and p_t(z,.) differ in L^1 by at most e(h,η) + C t0 + o(1), uniformly for t in [2 t0, T] and in z.
   *The first death.* So the survival functions S^h come uniformly close to S on [0,T], and S is continuous. Until the first death the particles are independent. So the mean of φ(τ) ∏_(j≠i) ψ_j(Z_j(τ)) on "i dies first, at
   time τ" is -∫ φ(t) ∏_(j≠i) ( ∫ p^h_t(z_j,.) ψ_j ) dS^h_i(t), for continuous φ and ψ_j. It comes close to the same expression for the soft process, since the products do so uniformly for t ≥ 2 t0, the limit is a continuous function of t, and
   dS^h_i is close to dS_i weakly. The same holds for "nobody dies before T" and the places at time T. The place where the victim dies does not enter, two deaths never coincide, and the donor is chosen uniformly in both processes.
   *All deaths.* The balls of radius η h fill a share C η^m of the space, evenly spread, and p^h_t is at most the free density. So for h -> 0 each survivor of this death is in one of them with probability at most C η^m + o(1), and otherwise
   the next stage starts well. The law of the soft process depends continuously on the start. So each stage adds an error of at most C t0 + C η^m + o(1) for h -> 0, with C not depending on t0 or η. The order: for a given error choose n so that the soft process has
   more than n deaths before T with small probability, then t0, L and η, and last h -> 0.
3. G and M hold with constants not depending on h. An attempt now runs for the time sqrt(h) first; by 1. all are then at
   distance ≥ η h from the centres and lines have moved o(1), with probability -> 1. Then it runs for a short time s0. It succeeds if in this time all labels but one die exactly once and pick that one, and no driving Brownian motion moves by
   more than 1/(4N). In the soft process the first event has probability ≥ c s0^(N-1), so by 2. it has probability ≥ (c/2) s0^(N-1) for small h, from every such start. On it there are at most 2N driving motions, two for each label, and each of them
   moves by more than 1/(4N) in time s0 with probability ≤ C e^(-c/s0) only. So for s0 small an attempt succeeds with probability ≥ (c/4) s0^(N-1). Fix such an s0, then let h be small. On success every line has at most two pieces after the time
   sqrt(h), so it has moved by less than 1. An attempt is broken off (failure) when a line has moved by 1.
   So the number of attempts is geometric and each moves lines by ≤ 1. Hence the periodic processes are uniformly
   ergodic, uniformly in h (from two starts the laws after a gathering are close in L^1 to the soft ones, so they overlap as those do), and T speed_h = stationary mean displacement -> T speed. Fix h.

**Side wall.** Cylinder |z'| < W, balls near the wall removed. Speed_(h,W) -> speed_h as W -> ∞: the mesh is symmetric
under z_i' -> -z_i', so the lateral position is a martingale up to bounded terms away from the wall. Near the wall
(distance < T) a stay lasts C(T) in mean and leads to distance T^2 with probability ≥ c(T); from there the
return takes a mean time ≥ c T^2 W. So the share of time near the wall is ≤ C(T)/W. Away from it a block of
length T moves the cloud by speed_h T - C or more in mean, near it by -CT at worst. Fix W, smooth the edges.

## 6. Finite slope
Λ, A are fixed now; constants may depend on them, but not on ε or on the start.
**The domain D_ε: move, do not cut.** Let n(z) be the outer unit normal (into the obstacles) of the slab sections E_a at z.
If z lies on the boundary of two of them, the normals agree, because the sets are nested and smooth. So n is well
defined and continuous on the closed union of these boundaries (without 0), and it has a smooth extension X, |X| ≤ 1,
X(ρ z) = X(z), with X.n ≥ 1/2 there. Put Ψ_ε(z,y) = (z + ε H X(z), y), H = |z| H0(y/|z|), H0(t) = t for
t ≤ 2C_A, H0(t) = 0 for t ≥ 3C_A, H0 smooth (so nothing moves near the axis z = 0, where X has no limit). D_ε = Ψ_ε(D*). For ε small:
(a) Ψ_ε is a diffeomorphism, commutes with x -> ρ x, and is within C ε of the identity in C^2 at every local scale. So
    ρ D_ε = D_ε, and (G1)-(G3) hold in D_ε with constants not depending on ε. Hence G and M hold too.
(b) D_ε = {y > f_ε(z)} with f_ε Lipschitz. Proof. F_ε = F o Ψ_ε^(-1) has dF_ε/dy = dF/dy - ε X.grad_z F + O(ε^2)
    at the local scale. On the boundary, where dF/dy = 0 we have grad_z F = |grad F| n, so X.grad_z F ≥ c; by compactness
    X.grad_z F ≥ c/2 wherever dF/dy ≥ -c'. So dF_ε/dy ≤ -c ε on {F_ε = 0}: every vertical line crosses the boundary
    exactly once, and the slope is ≤ C/ε, at all scales the same.

**Statement.** For ε small and every x in D_ε^N with l(x) ≤ 1: P( l reaches ρ before 1/ρ in time C A^2 ) ≥ 2/3.
Comparing D_ε and D* from the SAME x near the wall is hopeless: two particles near different walls at distances
η and η^(1/2) << ε have a clear order of dying in D_ε and none in D*. So the process first runs until a random
time U, uniform on I = [T_b, 2T_b] and independent of everything. A random time makes it enough to bound the mean TIME
spent near the wall; nothing has to be shown at a fixed time.
K_δ = starts with l ≤ 2 and all distances to the boundary of D* ≥ δ: compact in (D*)^N, and in D_ε^N for ε < ε(δ).

*Step 1. P( x(U) not in K_δ and l has not been ≤ ρ before U ) ≤ e^(-Λ^c) + C δ log(1/δ).* (l ≤ 2 is step 2.)
1a. *Scales.* By (M4) the process exists until U, unless l ≤ ρ comes before. Except with probability e^(-Λ^c), at all times in I before l ≤ ρ every particle is at local scale
    ≥ c0 = c0(ρ,J). Proof. Until U we have l ≤ 2, except with probability e^(-Λ^c) (step 2, which does
    not use step 1), so all scales are bounded and (M3) and G apply. Let t be such a time. If max y > ρ A: by G all particles descend from one particle at some
    time in [t - Λ^3, t]; by M heights along lines change by ≤ Λ^C since, so all heights are ≥ ρ A/2, and no
    smaller tubes exist there. If max y ≤ ρ A, then max s > Λ/ρ. By (i) of D' at some time t0 in [t - c2 Λ, t], c2 small,
    either all particles were in a free ball (s ≤ Λ/2) or they were gathered. By M lines move by less than Λ/4
    since. The first case contradicts max s > Λ/ρ; in the second all have s ≥ Λ/(2 ρ), where the scale is ≥ 1.
    Let τ be the first time in I with l ≤ ρ or a particle at scale < c0. All that follows is up to τ.
1b. *All near the wall together.* d_i = distance to the boundary of D_ε, G(d) = d^2 for d ≤ c1, smooth, constant for
    d ≥ 2c1, S = sum G(d_i), c1 small against r0 c0. If all d_i ≤ c1, S has drift b ≥ N - 1/4 ≥ 11/4 and quadratic variation
    4S dt; otherwise S ≥ c1^2 and the drift is ≥ -C. A death only adds to S (the victim has d = 0). For a = 4N r^2 let
    Φ(0) = 0, Φ' = 1 on [0,a], Φ'(u) = a/u for u > a. The generator on Φ(S) is ≥ 11/4 for S ≤ a; it is (a/S)(b-2) ≥ 0
    for a < S ≤ c1^2; it is ≥ -C a for S > c1^2; jumps raise Φ(S). As 0 ≤ Φ(S) ≤ C r^2 log(1/r),
      E | {t in I, t < τ : all d_i ≤ 2r} | ≤ C r^2 log(1/r).
    (N ≥ 3 is used: b > 2.) Also S^(-1/4) has drift ≤ C and falls at deaths, so S does not reach 0: no explosion before τ.
1c. *One life.* A life of a label runs from a jump (or from T_b) to its next death. From distance ≤ δ it dies before
    reaching 2 δ with probability ≥ c, and such a stay lasts C δ^2 in mean. So the mean time of one life within δ
    of the wall is ≤ C δ^2, from every start.
1d. *Counting lives.* r_n = largest distance just after the n-th death. A death with r_n ≥ r gives a newborn at distance r_n with
    probability ≥ 1/(N-1), which lives longer than c r^2 with probability ≥ c. A label has at most C/r^2 such long lives in
    I, so the mean number of deaths with r_n ≥ r is ≤ C/r^2. The largest distance is continuous between deaths and never
    jumps up; after each rise from r to 2r it stays ≥ r for a time c r^2 with probability ≥ c. So the mean number of such
    rises is ≤ C/r^2.
1e. *Sum.* Let label i be within δ of the wall at time t while some particle is farther than 2r. Its life began at a
    death with r_n ≥ r, or at T_b, or the largest distance has risen from r to 2r since the life began (it does not
    jump at deaths); then charge the time to the last such rise before t. Each rise is a stopping time. By 1c (strong Markov) each of
    these events costs ≤ C δ^2 in mean per label. With 1b: mean time in I before τ with some d_i < δ is
    ≤ C r^2 log(1/r) + C δ^2/r^2. Take r^2 = δ. Divide by |I| = T_b.

*Step 2. l stays ≤ 1 + o(1) until U.* Heights: M, rise ≤ Λ^C except with probability e^(-c Λ), so max y/A ≤ 1 + Λ^C/A. For max s, M is not enough
    (it allows C T_b >> Λ); D' (with its cap) is needed in D_ε. Its proof uses the exact tube only after a regular gathering. Regular
    starts with Λ/ρ ≤ s ≤ Λ/ρ^3 and height ≤ A/ρ have distance ≥ c to the wall, so they form a compact set in (D*)^N; there
    E max s(T) - max s(0) ≤ -|v_in| T + C T^(1/2) log T in D* for the fixed T of D', and by step 3 below (coupling, and M for the
    tails) the same + 1 in D_ε for ε small. The time before the gathering costs O(1) by G and M, not depending on T. So
    D' holds in D_ε, along the times "gathering + T" (s = Λ/ρ^2 is a junction; D' takes over K beyond it), and max s rises by more than Λ^(1/2) above Λ/ρ^2 before U with
    probability ≤ e^(-c Λ^(1/2)) only.

*Step 3. From K_δ.* Let p_n(x; D) be the probability that l gets below ρ before it reaches 1/ρ, in time C A^2 and after at
    most n deaths. Drive the processes in D* and D_ε by the same Brownian motions and the same choices. If x_ε -> x in K_δ,
    then almost surely the first exit times converge (Brownian motion crosses a smooth boundary at once), the first victim is
    the same, the survivors sit strictly inside, and the new configurations converge to one in (D*)^N. Repeat n times: the event
    is open, so liminf p_n(x_ε; D_ε) ≥ p_n(x; D*), and p_n(.; D*) is lower semicontinuous. For x in K_δ with l(x) ≤ 1 + o(1),
    p_n(x; D*) increases to a limit ≥ 3/4 (Prop. A holds for such starts too, and its proof goes down to
    ρ A - Λ^C, so strictly below ρ). By compactness one n gives p_n ≥ 3/4 - o(1) on all of them, and then ε small
    gives the same in D_ε. (D* does not explode before l ≤ ρ, by (M4).) Only a lower bound is needed; the number of deaths in D_ε need not be controlled.

*Step 4.* If l ≤ ρ before U, the step has succeeded. Otherwise use the Markov property at U: total probability
    ≥ 3/4 - e^(-Λ^c) - C δ log(1/δ) - o(1) ≥ 2/3, for Λ large, then δ small, then ε small. Time ≤ C A^2 + 2T_b.

## 7. End of the proof
**The domain.** f = f_ε from section 6, D = {|z| < 1, f(z) < y < M}, M > max f on the ball. D is bounded and connected. It is Lipschitz: near the graph and
the lid clear, and at |z| = 1 the direction "up and slightly inwards" is an inner one for the graph and the cylinder ("down and slightly
inwards" at the lid). Choose k0 such that D and D_ε agree where l ≤ ρ^(k0-1).
**One step.** The step starts with l ≤ ρ^k, k ≥ k0, and ends when l ≤ ρ^(k+1) or l ≥ ρ^(k-1). By the Statement and scaling it ends below with
probability ≥ 2/3, whatever the past. Its mean length is ≤ C A^2 ρ^(2k). Proof for k = 0: a step that is not finished after time C A^2 has
ρ < l < 1/ρ. If l > 1, the Statement scaled by 1/ρ says that l reaches 1 (or leaves through 1/ρ first) in time C A^2/ρ^2 with
probability ≥ 2/3; from l ≤ 1 the step ends in time C A^2 with probability ≥ 2/3. So each period of length C' A^2 ends the step with probability ≥ 4/9.
**If τ_∞ comes during a step,** it is finite, which is what we want. To keep the count simple, let k go on after that with independent
fictitious steps, up by 1 with probability 2/3 and else down by 1.
**All steps.** The number k rises by at least 1 with probability ≥ 2/3 and else falls by 1. So with probability ≥ 1/2 it never falls below its first value,
and then it tends to ∞. Each value of k is the starting value of at most C steps in mean, so the total time of all steps is, in
mean, at most sum over k ≥ k0 of C A^2 ρ^(2k) on this event: finite. Call it σ. At time σ l has gone to 0: all particles
have come to the point 0.
**Infinitely many deaths.** On this event, if τ_∞ has not come during a step, σ is a time of the process itself. If there were only finitely many deaths before σ, then after the last one some Brownian motion in R^d, d ≥ 3, would
hit the point 0. This has probability 0. So τ_∞ ≤ σ < ∞ with probability ≥ 1/2 from every start with l ≤ ρ^k0.
**Every start.** D is open and connected, so from any start the N independent Brownian motions reach places with l ≤ ρ^k0 at time 1
without touching the boundary before, with positive probability. This proves the Theorem.

## Where the argument is most delicate
1. Section 1: (b), the attempt, (M2) and (M3). Labels copy each other, so ways of single labels must never be counted by their time.
2. Section 6: 1a (scales), 1b and 1e (mean time near the wall), step 2 (D' in D_ε), and (b) before the Statement.
3. Bounds that must be there before D, D' and (M3) are used for means: scales bounded in D, the cap from below in D and from above in D', the stop at height A/ρ.
4. Section 2, D' (ii): the cost of each visit near the floor. Section 3: R and B.
5. N ≥ 3 is used twice: in Lemma 1, and as b > 2 in sections 1 and 6.

## Remark, not used in the proof
**Consistency with known "yes" results.** N = 2: the speed in Lemma 1 is then 0, as it must be, since τ_∞ = ∞ in every bounded domain (Kwaśnicki). Small Lipschitz constant (Bieniek-Burdzy-Finch): our constant is large. Integrable
Martin kernel (Grigorescu-Kang, Theorem 1, any N): in D* a Brownian motion that starts at size ρ (size: see (M2)) reaches size 1
before it dies with probability ≤ C e^(-c Λ), since it has to go about Λ units through tubes or about A upwards in a ball of radius
≤ Λ, and A ≥ Λ^2. So a positive harmonic function that vanishes on the wall and satisfies u(ρ x) = ρ^p u(x) has p ≥ c Λ. The same
holds in the domain D_ε of section 6. There the Green function satisfies G(ρ x, ρ y) = ρ^(2-d) G(x,y), and G(x,y) is comparable to u(x) K(y) for x near 0,
K the Martin kernel with pole 0. So K(ρ y) = ρ^(2-d-p) K(y): a shell of size r contributes about r^(2-p) to the integral of K, and K is integrable near 0
only for p < 2. Take Λ so large that C e^(-cΛ) < ρ^2 = 1/16; the proof asks only that Λ is large. Then p > 2, and K is not integrable.
**Slope.** By Theorem 3 and Remark 2 of the same paper the hypothesis holds if the Lipschitz constant is below (d-1)^(-1/2). Near 0 ours is larger, in all
coordinates. For (d-1)y^2 - |z|^2 is harmonic, for any orthogonal coordinates (z,y) with the tip at 0, so in the cone y > k|z| with a slope
k ≤ (d-1)^(-1/2) a Brownian motion from the axis at distance ρ^n from the tip reaches a fixed distance before it leaves the cone with probability ≥ c ρ^(2n). If D contained such a cone near 0, this would be at most C' (C e^(-cΛ))^n, by the
bound above, used n times, with C' not depending on n. For large n this is impossible.
