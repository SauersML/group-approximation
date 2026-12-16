---
rg: 2
id: in-heisenberg-groups-one-person-always-decides-proof
kind: route
title: The derivatives of the rule commute, so at most one person counts at each point; a conservation law makes it the same person everywhere, and a volume count shows that this person counts fully
target: in-heisenberg-groups-one-person-always-decides
requires: []
artifacts: []
---
## What is used from the case of small influence

This paragraph repeats steps from the proof of part 4 (called C) of `groups-where-a-crowd-can-meet-with-nobody-in-charge`.

Let V be the first layer of N. It has no central vector except 0. By Pansu, M has almost everywhere a derivative D(u_1,...,u_K) = α_1(u_1)···α_K(u_K), with graded homomorphisms α_i: N -> N. **The images of different α_i commute.** Suppose that D is onto. Let I_i = α_i(V). The I_i span V. A vector of I_i that is also in the span of the other I_j commutes with all I_j, j ≠ i, and with I_i. So it is central, and it is 0. So V is the direct sum of the I_i. If I_i = 0, then α_i is trivial.

For h in N^K let φ_h(x) = M(h_1 x,...,h_K x). By Fubini, for almost all h its derivative at almost every x is δ(u) = α_1(u)···α_K(u). For h -> 1 the maps φ_h tend to the identity uniformly on every ball.

## Proof

**E.** M has derivatives as in C, with finite Lipschitz constants. *If D is onto, one α_i is an automorphism and the others are trivial:* some α_i is not trivial on the centre, so it is injective on V, I_i = V, and the other images are central in V. So the pullback of the volume form is Σ J_i vol_i with J_i J_j = 0 for i ≠ j. (If D is not onto, the pullback is 0 and all J_i are 0.) By the pullback theorem of Kleiner, Müller and Xie (arXiv 2004.09271, Theorem 4.2) this form is closed in the sense needed here. The test form and the next two steps are those of their proof of product rigidity (Section 7 there), where the derivative is assumed to be an isomorphism. Tested with φ·ι_Y vol_j times the volume forms of the other factors except i, with Y a left-invariant horizontal field in factor j (then ι_Y vol_j is closed, and the weights add up to exactly what the theorem allows), it shows that J_i does not change in the direction of x_j. So J_i depends only on x_i, and at most one J_i, say J_1, is not 0 almost everywhere. Regard J_1 as a function on N. The argument with φ_h, now on every ball, gives vol φ_h(B) <= ∫_{h_1 B} |J_1|, and h -> 1 gives ∫_B |J_1| >= vol(B) for all balls B, so |J_1| >= 1 almost everywhere. So α_1 is an automorphism and α_2,...,α_K are trivial almost everywhere. So M does not change when x_2,...,x_K move along horizontal curves, and M(x_1,...,x_K) = M(x_1,...,x_1) = x_1.

*Discrete groups.* For every ε there is R_ε such that on every ball of radius R >= R_ε some person i has d(m(x), x_i) <= εR. Otherwise move the centres of bad balls with R -> ∞ to 1 and rescale; a subsequence converges to a Lipschitz M with M(x,...,x) = x that is no dictator. (The limit metric may come from another norm on the first layer. It is bi-Lipschitz to the Carnot metric, and E does not depend on the constants.) For ε = 1/10 two balls with the same centre and radii R <= R' <= 2R, or with the same radius R and centres at most R/2 apart, have the same i: otherwise put i and i' at two common points at distance at least 0.4R, and 0.4R <= 0.3R. So i is the same everywhere. For ε < 1/10 a person who is good for ε is also good for 1/10, so it is the same i again. ∎
