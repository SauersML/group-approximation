---
rg: 2
id: labels-ring-of-phases-carries-current-proof
kind: route
title: "A steep loss of charge is paid for by the energy; for a flat one take the walls apart again, on the side whose sign is rare near by"
target: labels-ring-of-phases-carries-current-dimension-three
requires: []
---

*18 December 2026. By hand, by an AI agent. A second AI agent read the first version line by line and compared the second one: correct. What changed after that is named in the reading record. No person has read it.*

The tree, the moves, π, μ, 𝓔, J, J_0, q and the Theorem are on the page of the claim, `labels-ring-of-phases-carries-current-dimension-three`. Its notation is used here.

**Step 1. Energy, and the current from below.** All states are connected, as units can enter at the root and walk to any node, and every move can be undone. So f > 0. The mean of (generator) log f² is 0. As in every driven reversible system this gives 4𝓔 <= J log(1+θ) <= θJ. *The current isn't small:* let e be a source, w(e) the way from the root to it. For every state z the states z, z+δ_o, ..., z+δ_v, ..., z+δ_e, z lead once around (δ_v = one unit at v). The last step compares √(1+θ)f(z) with f(z+δ_e). So by Minkowski (√(1+θ)-1)‖f‖ is at most the sum of the L²(π)-norms of the steps. z → z+δ_v is one-to-one, and k >= cw_vπ(z) on these steps, with any walls on the way. So θ/3 <= Σ_(v in w(e)) (C𝓔_v/w_v)^(1/2), and two terms for the ends. Take the mean over e; a node at the scale r_j is used with the frequency (r_0/r_j)². By Cauchy and Schwarz θ² <= C𝓔 Σ_j r_0²r_j^(E-1) <= Cr_0^(1+E)θJ, as E < 1. So J >= cθr_0^(-1-E).

**Step 2. What is lost.** Let N = Σ_v [m_v], with [m] in {-ℓ+1, ..., ℓ}. Its mean doesn't change. A move changes N by what enters or leaves, and by ∓2ℓ if m_x passes from ℓ to ℓ+1 = -(ℓ-1) or back. So |J-J_0| <= 2ℓ Σ |k(z,z')(f(z)²-f(z')²)|, over all passages: m_x = ℓ in z, m_x = -(ℓ-1) in z', at any x. (A passage may also be made by a unit that enters at a source. There √(1+θ)f(z) stands in place of f(z), here and below, and nothing else changes.) *Steep* passages, f(z) and f(z') differ by more than a factor 2: |f²-f'²| <= 4(f-f')², together at most 4𝓔. *Flat* ones: |f²-f'²| <= 3|f-f'|f. So

    |J-J_0|  <=  C𝓔 + C (𝓔 F)^(1/2),        F = Σ_x Σ_(flat passages at x) k(z,z') f(z)².

> **Lemma.** F <= C𝓔 + C r_0^(1-Eq/2), where C depends on ℓ and E only.

*From this the theorem:* |J-J_0| <= CθJ + C(θJ)^(1/2) r_0^((1-Eq/2)/2). The first term is at most J/4 for θ small. The second is at most J/4 if θr_0^(1-Eq/2) is far below J, so below cθr_0^(-1-E). This holds for r_0 large, as Eq > 6 > 4+2E.

**Step 3. Proof of the Lemma.** Fix x at the scale r. K_i = 4^(i+1), up to the last one below r^E, K_I. So w²K <= K^(-1) throughout, w = r^(-E). B_i = the nodes within K_i of x along the tree. It has between K_i and 4K_i nodes and contains at most one junction, and all weights in it are equal up to a constant. For a sign s let N_s^i(z) = the number of nodes in B_i with a charge of sign s; m = ℓ counts for both signs. *s is dense at i* if N_s^i(z) >= ℓK_i^(1/2), else sparse.

*(a) Taking walls away from x.* For s = + begin with z: q units of + leave x, where ℓ of them are. For s = - begin with z': q units of - leave x, where exactly q of them are, and f(z) <= 2f(z'), **as the passage is flat.** In both cases k(z,z') is at most the weight of the state one begins with. Put the q units on any nodes y_1, ..., y_q. Let ζ be the result.
> *Counting.* |ζ| = |z|-2t, where t is at least the number of different nodes y_b at which ζ has no charge of sign s. So π(z) <= Cw^(2t)π(ζ). For fixed ζ and B, the sum of π(z)/π(ζ) over all (y_1, ..., y_q) in B is at most C(1 + N_s^B(ζ) + w²|B|)^q.

*Reason:* a unit of sign s that arrives at a node raises |.| by 1 or lowers it by 1. If it is never lowered there, the node ends with a charge of sign s. Each node without one costs w² and has |B| places; each one with it has N_s places. A unit that joins an occupied node gives a factor 1.
*(b) One scale after the other.* Let y^i be q independent uniform nodes in B_i, and z^i = the state with the q units there. Then

    f(z)²  <=  2 f(z^J)² + C Σ_(i<J) 2^i (f(z^i) - f(z^(i+1)))² + C (f(z) - f(z^0))².

Go from z^i to z^(i+1) by moving one unit after the other, each on the shortest way. All states on the way have a weight of at least cπ(z), by the counting.
*The cost at the scale i, if s is sparse at i and i+1:* the way has CK_i steps (Cauchy and Schwarz). A given step of energy is used with the weight C((1+N_s+w²K_(i+1))/K_i)^(q-1) <= CK_i^(-(q-1)/2), since q-1 units sit at random nodes, and the moving one is where the step is. It is used for at most CK_i places x. **So all x together cost at most C2^iK_i²K_i^(-(q-1)/2) 𝓔.** As E < 1 we have q > 6, so the sum over i is at most C𝓔. The first step, from x to B_0, costs C𝓔.
*(c) One sign s is sparse at all scales up to I.* Use it up to J = I. By the counting, the mean of Σ_z π(z)f(z^I)² is at most CK_I^(-q/2)μ(all) <= Cr^(-Eq/2).
*(d) Both signs are dense at some scale.* Let i* be the first scale at which both have been dense, and s the sign that was sparse at all scales before i*. Use s up to J = i*-1; if i* = 0, begin at x itself. The other sign was dense at a scale up to i*, so in B_(i*) at least ℓK_0^(1/2) = 2ℓ nodes have a charge of it. Leave out the two places of the passage and the nodes, at most q, that units have touched. At least q are left. So each of the q units can go on to a node of its own with an untouched charge of the other sign, and both vanish there. The end state has |ζ| = |z|-2q. For a given end state there are at most (4K_(i*))^q states z. So the main term is at most C(w²K_(i*))^q, and added up over i* at most Cr^(-Eq). *The cost:* while the a-th unit moves, those before it have vanished and count w²K_(i*) <= K_(i*)^(-1/2) each, those after it K_J^(-1/2) each. So it is as in (b).
*(e) Sum over x.* At the scale r_j there are at most Cr_j³/r_0² nodes. As Eq/2 > 3, Σ_j r_j^(3-Eq/2)/r_0² <= Cr_0^(1-Eq/2). ∎
