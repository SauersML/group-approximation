---
rg: 2
id: polygon-reflections-rounding-step-proof
kind: route
title: Move the error to one pair of generators, round the rotation next to it to finite spectrum, and average
target: polygon-reflections-rounding-step
requires: []
---
C denotes constants depending only on n. Let D_0 = def_2(S) <= h^40.

**1. One bad pair.** *If s, t are reflections there is a reflection t' commuting with s with ||t' - t||_2 <= C ||[s,t]||_2.* Let y = (t + sts)/2 and t' = sgn(y), with sgn(0) = 1. Then t' commutes with s. As ||y|| <= 1, ||t' - y||_2 <= ||1 - y^2||_2 = ||t^2 - y^2||_2 <= 2||y - t||_2 = ||[s,t]||_2.

Keep S_3. Replace S_4 by a reflection commuting with S_3, then S_5 by one commuting with the new S_4, and so on in the cyclic order S_4, S_5,...,S_n, S_1, S_2. By induction each new S_j differs from the old one by at most C D_0 in ||.||_2. We obtain S^1 with ||S^1_j - S_j||_2 <= C D_0 for which all pairs of neighbours commute exactly, except possibly the pair (S^1_2,S^1_3), and ||[S^1_2,S^1_3]||_2 <= C D_0. Write S for S^1 from now on, and let D = C h^40 (this C depends only on n and is fixed before h is taken small), so D > 0 and ||[S_2,S_3]||_2 <= D.

**2. Rounding the rotation.** Let u = S_1 S_3. Then S_3 u S_3 = S_3 S_1 = u^*. As S_2 commutes with S_1, [S_2,u] = S_1 [S_2,S_3], so ||[S_2,u]||_2 <= D. Let N = ceil(1/h), h' = pi/N, and for w in (h'/4, 3h'/4) let b_j = w + j h', j = 0,...,N-1, and define a function p = p_w on the unit circle by

- p = 1 on the arc {e^{ia}: |a| <= b_0};
- p = exp(i (b_{j-1}+b_j)/2) on {e^{ia}: b_{j-1} < a <= b_j} for j = 1,...,N-1;
- p = -1 on {e^{ia}: b_{N-1} < a <= pi};
- p(conj z) = conj p(z) for the remaining points.

Then |p(z) - z| <= C h, and different values of p have distance at least ch. The *breakpoints* are the points exp(+-i b_j). Let r = D^(1/2), which is smaller than h'/16. Then the r-neighbourhoods of the breakpoints are pairwise disjoint and do not contain 1 or -1, because b_0 = w >= h'/4 and pi - b_{N-1} = h' - w >= h'/4. Distances to breakpoints are measured in the angle. Each eigenvalue of u is within r of a breakpoint only for a set of w of measure at most C r. So we can choose w such that the part of the spectrum of u within r of the breakpoints has normalised multiplicity at most C r/h. Let p^ be the function that agrees with p outside the r-neighbourhoods of the breakpoints and interpolates linearly (in the angle) inside. Its Lipschitz constant is at most C/r. In an eigenbasis of u the entries of [S_2,p^(u)] are (p^(l_j) - p^(l_i)) (S_2)_ij. So

||[S_2,p(u)]||_2 <= ||[S_2,p^(u)]||_2 + 2||p(u) - p^(u)||_2 <= C D/r + C (r/h)^(1/2) <= C D^(1/4) h^(-1/2).

**3. The new tuple.** Put S'_1 = p(u) S_3. Since S_3 p(u) S_3 = p(u^*) = p(u)^*, this is a reflection, and ||S'_1 - S_1|| = ||p(u) - u|| <= C h. The rotation S'_1 S_3 is p(u). Let q_v be the spectral projections of p(u) and y_0 = sum_v q_v S_2 q_v. As different values of p have distance at least ch,

||S_2 - y_0||_2^2 = sum_{v not v'} ||q_v S_2 q_{v'}||_2^2 <= (ch)^-2 ||[S_2,p(u)]||_2^2.

y_0 commutes with p(u), and so does S_3 y_0 S_3, because conjugation by S_3 permutes the q_v. Let y = (y_0 + S_3 y_0 S_3)/2. It is self-adjoint with ||y|| <= 1 and commutes with p(u) and S_3, and

||S_2 - y||_2 <= ||S_2 - y_0||_2 + ||[S_2,S_3]||_2 <= C D^(1/4) h^(-3/2).

Let S'_2 = sgn(y), sgn(0) = 1. It is a reflection commuting with S_3 and with p(u), hence with S'_1 = p(u)S_3. As in step 1, ||S'_2 - S_2||_2 <= C ||S_2 - y||_2 <= C D^(1/4) h^(-3/2) <= C h^(8.5) <= h^8/2. For j = 3,...,n let S'_j = S_j.

Now [S'_1,S'_2] = [S'_2,S'_3] = 0 and [S'_j,S'_{j+1}] = 0 for j = 3,...,n-1, and ||[S'_n,S'_1]|| <= 2||S'_1 - S_1|| <= C h because [S_n,S_1] = 0. This is 1. The difference to the original tuple is at most C D_0 in ||.||_2 from step 1, plus S'_1 - S_1 (operator norm at most C h) for j = 1, plus S'_2 - S_2 (at most h^8/2 in ||.||_2) for j = 2. This is 2. QED
