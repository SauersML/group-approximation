VERDICT: correct
REVIEWER: op-convex-referee-15
PROVER: op-convex

A fresh reader saw only the statement and the proof, and was given no opinion about them. One round. The remarks E1 to E6 below, on wording and omitted short reasons, are repaired in the present version, and some of the double names of E7 are changed. The reader did not see the repaired text.

The proof establishes the statement as given (same hypotheses, same count: nonempty faces, P included). I found no serious error. The remarks E1-E7 below are wording or one-line omissions; none affects the argument.

Everything was checked by reading and by hand calculation. No program was run.

## What I checked and how

**Conventions and (2).** Recomputed (1): min(j,k) - jk/m. Verified -w_0 ω_k = ω_{m-k}. Distinct faces have disjoint relative interiors, so faces correspond one to one to their centroids, equivariantly; each W-orbit meets D exactly once; the stabiliser of b in D is the block group cut out by N. P has centroid 0 and is counted in c_∅. (2) is right.

**Lemma 1.** The identity <v,x> - <v,sx> = v_k x_k is correct. The case x_k < 0 contradicts uniqueness of the nearest point; the two cases for y_k are complete. The consequence z_k = 0 => x_k = y_k = 0 is right, so for z in Δ only ω_k, ω_j occur in x and y.

**Lemma 2.** Correct: y is constant on F_z, so a point p of the relative interior with p_i = 0 would force x_i y_i = 0. The sign of p_i is constant on the (connected) relative interior, which contains b. F_z is proper because y != 0.

**Cases for K_k ∩ K_j.** The four combinations of vanishing factors reduce to the four listed kinds. The kinds with x_k = x_j = 0 or y_k = y_j = 0 have x_0 = ±t with the sign of y_0. E_± are closed and disjoint and contain p_±.

**Lemma 3.** Correct. x_0 = t on E_+ means x lies in F_+; the standard representation of S_m is irreducible over R (also for m = 2, dimension 1), so F_+ is {t1} or a facet with centroid t1.

**Lemma 4.** φ is well defined on Σ_+ (values 1, 1) and Σ_- (values -1, -1). The boundary loop has winding number 1/2 + 1/2 = 1. In the two cases the pairs (f, g) and (f, g+1) agree on the part of K_k ∩ K_j that lies in cl(U). Tietze and the gluing over finitely many closed sets work (see E3). O empty is covered by the same argument. The deduction "c_N = 0 => p_+ and p_- lie in one component" is right, since in compact spaces components and quasi-components coincide.

**Lemma 5.** Recomputed both averaging factors, k/j and (m-j)/(m-k), and both inequalities from the normal y: j f_j <= k f_k in state (k,j), and (m-k) f_k <= (m-j) f_j in state (j,k). Together with (a) they give equality, and monotonicity gives constancy for all i between k and j.

**Lemma 6.** The part of the path between the last visit to E_+ and the next visit to E_- is nonempty and connected and contains only states. The two states are relatively closed and disjoint, so one state holds throughout, and x_0 runs through (-t,t). The profiles are continuous up to s = ±t because they are upper boundaries of polygons lying over [-t,t].

**Lemma 7.** Recomputed: the difference is min(k,l)(m - 2max(k,l))/m > 0, in both states. Hence x_0 y_0 > 0 on all of K_k ∩ K_{m-l}, and Σ_± are closed and disjoint.

**Lemma 8.** The order k < j <= m-j < m-l holds, also for j = m/2 and for k = l. I recomputed all four exclusions in (4), including the change s -> -s from (3); each gives k = j or l = j if violated. In (a), the three bullets cover all cases: a point in E_±, both points in the same state (the signs of the two equations do conflict), or both states. In (b), (A1) with (B2) fails for k <= l and for k > l, and (A2) with (B1) fails by exchanging k and l; for k = l this is just (A1) against (A2). Hence neither state occurs and Σ_± = E_±. The argument with at most two faces is right: F' ⊂ F, N(F) ⊂ N(F'), and both alternatives of Lemma 3 lead to a contradiction.

**Lemma 9.** The section of F by the plane is a face of Q with x and b in its relative interior, so it equals e, and different e give different F. Both cases, ±(t,0) vertices or interior points of edges, give at least three such e.

**Final count.** 3 + 3 Σ_k C(m,k) + Σ M(p,q,r) = 3^m. At most one of p, q, r is >= m/2. For k != l the six triples are distinct and the sum of c is >= 6; for k = l the three triples give >= 3. The value r = m/2 is allowed by Lemma 8 (k + l = m/2). m = 2: no triples, bound 3 + 3·2 = 9. m = 3: only (1,1,1), a cross pair, bound 3 + 18 + 6 = 27. m = 4: only the collection of (1,1,2), with k = l = 1.

**Attempts at counterexamples (by hand).**
- Cube: all c_{{k}} = 3 and c(p,q,r) = 1. From f_k(s) = min((1-s)m/(m-k), (1+s)m/k), state (k,m-l) can occur only for s < 0 and state (m-l,k) only for s > 0. This agrees with Lemma 7 and with the proof of 8(a), where a single face forces both states.
- Cross-polytope: again all c(p,q,r) = 1.
- m = 4, prism over the projection A of the cross-polytope to "sum = 0" (A is a 3-cube): c_{{1,2}} = c_{{2,3}} = 0 and c_{{1,3}} = 3, total 81. This is the extreme case of Lemma 8(b) with k = l and j = m/2; (A1) holds, as f_1 = 2 f_2.
- m = 4, double pyramid over the same A: the same three values, total 81.
- m = 5, prism over the projection of the cross-polytope: c_{{1,2}} = 0 and c_{{1,4}} = 3, as 8(b) predicts.
- m = 3, prism over the hexagon conv(±Wω_1): c_{{1,2}} = 3, total 39 >= 27.

No lemma failed in any of these.

## Remarks (all wording, none serious)

**E1** (section 1, choice of R). "P lies inside the ball of radius R" must mean the open ball, so that every z in Δ is outside P. Repair: say "open ball".

**E2** (Lemma 4, first sentence). The nearest point map is affine, not linear, on each piece. The conclusion (semialgebraic, finitely many components) is unchanged.

**E3** (Lemma 4, second paragraph). Not said: a component U of O is open in Δ, since O is open in Δ and Δ is locally connected. Hence cl(U) \ U is closed and lies in K_k ∪ K_j, and closures of different components meet only in K_k ∪ K_j. This is what makes Tietze applicable and the extensions fit together. Repair: add this sentence.

**E4** (Lemma 8(b), "proper faces F' ⊂ F"). The reason for "proper" is not given. Repair: every F_z is proper because y(z) != 0 is constant on F_z and 0 is an interior point of P.

**E5** (Lemma 6). It is used without comment that the component Q of a semialgebraic set is semialgebraic and therefore path connected. Standard; one half-sentence is enough.

**E6** (Lemma 9). It is used without comment that the relative interior of F ∩ L is (relint F) ∩ L when the plane L meets relint F. Standard.

**E7** (notation). Several letters have two meanings: Q (component in Lemma 6, polygon in Lemma 9), s (exchange of coordinates, height), φ (circle map, 0/1 number in the count), F and F_+ next to f_k, and 1 (vector and number). Renaming would help the reader; there is no ambiguity in the logic.
