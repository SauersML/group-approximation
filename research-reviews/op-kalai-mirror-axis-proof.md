VERDICT: correct
REVIEWER: op-convex-referee-16
PROVER: op-convex

A fresh reader saw only the statement, the two cited statements and the proof, and was given no opinion about them. One round. The remarks E1 to E6 below, all on wording, are repaired in the present version. The reader did not see the repaired text.

I checked every step by hand, without computer calculation and without other sources. I found no serious error. The remarks E1 to E6 at the end concern wording only. The two quoted statements were taken as known and not checked.

## What was checked and how

**Orbit formula (1).** W permutes the faces. The centroid map is equivariant, and it is injective because relative interiors are disjoint. Each W-orbit of points meets D once, and the stabiliser of the centroid is W_{S\N}. Correct, also for the face P itself.

**Lemma 1.** The identity <v,x> - <v,s_a x> = 2 v_a x_a/|α_a|² is right. The case x_a < 0 contradicts uniqueness of the nearest point (|s_a x| = |x|, z_a >= 0). The case v = y uses only s_a x in P. The points z in Δ are outside P because |z| = R, so the lemma applies to them. The conclusion "z_a = 0 implies x_a = y_a = 0" follows from x_a, y_a >= 0.

**Lemma 2.** y is constant on F_z because x is in the relative interior and maximises <y,.>. F_z is proper because y != 0 and P has interior points. s_a preserves F_z whenever it fixes a point of the relative interior. The sign argument is right (the relative interior is connected, and x_a > 0 on O). Different faces F_z are different faces counted by c_N, which Lemma 4 needs.

**Lemma 3.**
- Finiteness of the number of components: O is semialgebraic. Components are open because Δ is locally connected.
- A and B may meet, but only at points outside O ∪ Z (some but not all x_a y_a zero). The proof claims h != 0 only on O ∪ Z, and that is true: a component in A is open and disjoint from every other component, hence from their closures, and it is disjoint from Σ_- because O ∩ Z is empty for N nonempty.
- G has no zero. On the boundary the segment avoids 0: its N-coordinates are sums of non-negative numbers, so a zero at a parameter t < 1 forces all z_a = 0, hence z = p_±, where z_0 and h have the same sign. The parameter t = 1 is excluded by G != 0.
- The homotopy stays in the boundary of Δ_0, because G(z)_a = 0 if z_a = 0. Δ and Δ_0 are balls of dimension |N| (the cone R × R_{>=0}^N contains (0,1,...,1) in its interior but not the opposite point), with boundary "some coordinate a in N is zero". A map of a ball that has degree ±1 on the boundary hits every interior point, and (0,1,...,1)/|.| is an interior point.
- |N| = 1: Δ and Δ_0 are arcs, the boundary is two points, G sends p_± to (±1,0), and surjectivity is the intermediate value theorem. Correct.
- The remark after the lemma is right: in a compact space components and quasi-components agree, and c_N = 0 makes O empty by Lemma 2.

**Lemma 4.**
- x_0 y_0 = <y,x> > 0 on Z gives the splitting into closed sets, and p_± lie in the right parts.
- With exactly two faces, connectedness of U gives a limit of one relative interior in the other, so the faces are nested. N(F) ⊂ N(F') is the right direction. The pairs in the closure of U lie in F × N(F) or F' × N(F'), as these are finitely many closed sets. Both alternatives of (2) follow; with one face both hold.
- Normalisation is possible as <y,x>, <y',x'> > 0, and gives x_0 y_0 = x'_0 y'_0 = 1 by the hypothesis on Z.
- a, a' > 0 and aa' = 1. The inequality a - <y_H,wx'_H> <= 1 uses P = -P and W-invariance. The average over W of a vector of H is 0 because W has no fixed vector in H. So a = a' = 1, all terms <y_H,wx'_H> vanish, <y,x'> = <y',x> = -1, against (2). Correct.

**Part (a).** x_H and y_H only involve ω_a with a in N, and these are pairwise orthogonal, so Lemma 4 applies. c_∅ >= 3: P, the top face and the bottom face are different and W-invariant. The product formula follows from W_{S\N} = product of the W_{S_i \ N}. The orbit of the ray of ω_a has length |W_i|/|W_{S_i\{a}}|, and the rays of the arrangement are exactly these images because chambers are simplicial cones. For A_1 the count is r = 2, which agrees with the definition.

**Part (b), cases.** The irreducible types without -1 are A_n (n >= 2), D_n (n odd), E_6, I_2(p) (p odd); with D_3 = A_3 and I_2(3) = A_2 the list in the proof is complete. n = 1 falls under -1_H in W.
- If -1_H in W, then -(-1_H) is the reflection in H, and L ∩ H = 0, so the first known statement applies.
- A_n: P becomes a centrally symmetric polytope in R^{n+1} invariant under all permutations, m = n+1 >= 3.
- E_6: 51840 divided by 1920, 1920, 720, 240, 240, 72 gives 27, 27, 72, 216, 216, 720, with sum 1278. 3·1279 = 3837 > 2187, with d = 7.
- I_2(p): 3(1+2p) >= 33 > 27, with d = 3.

**Type D_n, n >= 5 odd.**
- The ω_k are dual to the α_i. Orbit lengths 2^k C(n,k) for k <= n-2 (there is a zero coordinate, so all signs occur) and 2^{n-1} twice. Formula (3) is right.
- The three stabilisers are of type A_{n-2}, so of order (n-1)!, and the orbit length is n 2^{n-1}. The sample points have the stated stabilisers.
- (4) suffices: 3(3^n - n2^{n-1}) + 3n2^{n-1} = 3^{n+1}.
- θ preserves P because n-1 is even; it maps D to itself, fixes ω_k for k <= n-2 and exchanges ω_{n-1}, ω_n. So c_{1,n} = c_{1,n-1}. The inner products (5) are right.
- Step 1: a point of Z with x_H, y_H != 0 is one of the two states. The inequality gives 2x_0y_0 >= uv/2, so x_0y_0 >= uv/4. Lemma 3 then applies.
- Step 2: t is the maximum of v_0 by averaging. f_k is the upper boundary of a polygon over [-t,t], so it is continuous including the ends. (6) is right. On E one has x_0 = ±t, with the sign of y_0. The path has a part with interior in Z \ E, going from x_0 = t to x_0 = -t. (i) and (ii) are closed in Z \ E and exclude each other, so one holds on the whole interior, and every s in (-t,t) occurs.
- Case (i): f_n <= (2/n) f_1 from the maximality of x, and f_n >= (2/n) f_1 because the average of e_1 over S_n is (2/n)ω_n. Case (ii): f_1 <= f_n/2, and f_1 >= f_n/2 because the average of ω_n over the stabiliser of e_1 (type D_{n-1}) is e_1/2.
- So f_n is even and f_{n-1} = f_n on all of [-t,t]. A state would give f_n < f_{n-1} (or the reverse) at some s in [-t,t]; the ends s = ±t are covered by continuity. So Lemma 4 applies to {n-1,n}.
- The final count is right in both cases.

**Attempts at counterexamples (all agree with the proof).**
- Cube in R^3 with W = S_3 around (1,1,1): c_∅ = 3, c_{1} = c_{2} = 3, c_{1,2} = 1; total 3 + 9 + 9 + 6 = 27. The octahedron with the same W also has c_{1} = 3.
- Square and rhombus in R^2; cube, octahedron and the cube turned by 45 degrees in R^3 with W = A_1 × A_1: always c_N = 3 for the sets N of part (a).
- Cube in R^{n+1} with W = D_n: f_1 = 1, f_n = 2, case (ii), c_{1,n} = 0 and c_{n-1,n} = 3. Cross-polytope: f_1 = 1-|s|, f_n = (2/n)f_1, case (i), again 0 and 3. Prisms over a centrally symmetric base give 3 times the count of the base.
- Convex hull of the ±1 vectors with an even number of minus signs in R^6, W = D_5: c_{1,5} = c_{1,4} = 2 (centroids (-1;1,1/2,1/2,1/2,1/2) and (-3/5;1,3/5,3/5,3/5,3/5) for {1,5}) and c_{4,5} = 1 (centroid (0;1,1,1,1,0)). Sum 5 >= 3. Here f_5(1) = 2, f_5(0) = 8/5, f_5(-1) = 6/5 is not even, as it must be when c_{1,5} != 0. This example shows that c_{n-1,n} >= 3 is false in general, so the case distinction in the proof is needed.

## Remarks (wording only, none serious)

**E1** (Section 3, Step 1, last sentence). It is not said that p_± lie in the two closed sets, which Lemma 3 requires. Repair: at p_± one has x_H = y_H = 0, x_0y_0 > 0 and x_0 + y_0 = ±R, as in the proof of Lemma 4. The same remark gives p_± in E_± in Step 2.

**E2** (remark after Lemma 3). Add the reason: in a compact set two points in different components are separated by a splitting into two disjoint closed sets.

**E3** (Lemma 3). "Therefore it is onto" uses that Δ and Δ_0 are balls with the stated boundary and that a map of degree ±1 on the boundary is onto. Standard, but a half sentence would help, with the note that for |N| = 1 this is the intermediate value theorem.

**E4** (Lemma 4, statement). "x_H = 0, or y_H = 0, or at least <y_H,x_H> = 0, for all z in Z" should read "for every z in Z one has <y_H,x_H> = 0 (for instance because x_H = 0 or y_H = 0)".

**E5** (Section 3, type D_n). The identification H = R^n should be an isometry, because the inner products (5) are used. This is no restriction: the type determines W up to an isometry of H, and the numbers c_N do not depend on the lengths chosen for the simple roots.

**E6** (Section 3, Step 2). "The other state is excluded in the same way" is right, with the point se + f_{n-1}(s)ω_{n-1}; it could be named. For E_6 and I_2(p) the values d = 7 and d = 3 could be stated.
