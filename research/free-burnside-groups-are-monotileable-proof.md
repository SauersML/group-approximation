---
rg: 2
id: free-burnside-groups-are-monotileable-proof
kind: route
title: Go to a late stage of Coulon's construction, where the finite set hardly moves the base point, and steer the walk away from high powers
target: free-burnside-groups-are-monotileable
requires: [peelable-tiles-survive-random-sections]
---
Notation. |x − y| is the distance, (x|y)_z = ½(|x − z| + |y − z| − |x − y|) the Gromov product, [x, y] a geodesic. For an isometry g let [g] = inf |gx − x| and [g]^∞ = lim |g^k x − x|/k; A_g is the set of x with |gx − x| ≤ max([g], 8δ). A loxodromic g has a cylinder Y_g: a g-invariant 2δ-quasi-convex set within bounded distance of every geodesic between the two fixed points of g. For Y ⊂ X, D({x, y}, Y) measures how long [x, y] runs along Y; up to 100δ it is the distance between the projections of x and y to Y.

## 0. The facts we use

Let G_0 be a torsion-free hyperbolic group that is not cyclic, acting properly and cocompactly on a proper geodesic hyperbolic space X_0 with base point x_0, for example on a Cayley graph. Coulon's construction has a constant δ = δ_1, and X_0 is rescaled once. For every odd n larger than a bound that depends on (G_0, X_0) only, there are groups G_0 → G_1 → G_2 → … with surjective maps, and pointed spaces X_j on which they act, with equivariant maps X_j → X_{j+1}, such that the following holds. The numbers r_0 > 0, A_0, D_0, ξ depend on (G_0, X_0) only, **not on j and not on n**.

- **(a)** X_j is proper, geodesic and δ-hyperbolic. G_j acts properly and cocompactly and is not virtually cyclic. Every virtually cyclic subgroup of G_j is cyclic, and the finite ones have order dividing n.
- **(b)** [g]^∞ ≥ r_0 for every loxodromic g in G_j.
- **(c)** If g, h in G_j generate a subgroup that is not virtually cyclic, then the 17δ-neighbourhoods of A_g and A_h have an intersection of diameter at most 3 max([g], [h]) + A_0.
- **(d)** Every point of X_j has distance at most D_0 from the orbit G_j x_0.
- **(e)** The maps X_j → X_{j+1} are λ-Lipschitz with λ ≤ 1/12.
- **(f)** The direct limit of the G_j is G_0/G_0ⁿ.
- **(g)** Let W in G_j be trivial in G_0/G_0ⁿ, with W x_0 ≠ x_0 in X_j. Then there are a loxodromic g in G_j and an integer m ≥ n/2 − ξ with D({x_0, W x_0}, Y_g) ≥ [g^m], measured in X_j.

*Where they come from.* (a), (b), (e), (f) are the induction hypotheses of Coulon's construction (*On the geometry …*, Proposition 7.1 and the proof of Theorem 7.7; *Detecting …*, Section 4.1). For (b): the bound is a constant times n_1^{−1/2}, where n_1 is chosen from (G_0, X_0) before n. (c) is Proposition 2.41 of the first paper; it holds for all g and h, also for those of finite order. It contains the number A(G_j, X_j), as defined in the first paper. By Corollary 6.15 there, A(G_{j+1}, X_{j+1}) ≤ λA(G_j, X_j) + π sinh(10⁴δ), so A(G_j, X_j) ≤ A(G_0, X_0) + 2π sinh(10⁴δ) for all j. This is a uniform bound. (d): X_{j+1} is the quotient of λX_j with cones of a fixed radius ρ attached, so if d_j is the smallest possible D_0 for X_j, then d_{j+1} ≤ λd_j + ρ, and all d_j are at most d_0 + 2ρ.

*(g)* is stated by Coulon for j = 0. An *elementary move* replaces a point y by gⁿy, where g is loxodromic and D({x_0, y}, Y_g) ≥ [g^m] for some m ≥ n/2 − ξ. His Proposition 4.6 says for every k: (A) every y has an image under elementary moves, by an element of the kernel N_k of G_0 → G_k, that is *close to x_0 of rank k*; (B) if y and z are both close to x_0 of rank k and equal in X_k, then z is obtained from y by elementary moves; (C) a statement that lifts long overlaps. The proof is an induction on k.

We need the same statement with (G_j, X_j) in the place of (G_0, X_0). For this we do not need a new proof, only the right reading of the old one and one larger constant. Call a pair (G, X) *suitable* if it satisfies the induction hypotheses for exponent n with the given n_1 and with the constants of *Detecting …*, Section 4.1. (They are those of Proposition 7.1 of *On the geometry …* with other numbers.) Every suitable pair (G, X) has a next pair (Ḡ, X̄), which is again suitable, by the induction step as it is stated there. So every suitable pair is the beginning of a sequence, and the sequence that begins with (G_j, X_j) is G_j → G_{j+1} → …, the old one without its first j terms. The constants δ_1 and ρ are universal, and λ and ξ depend only on n_1. After the choice of n_1 and n, Section 4 of *Detecting …* uses about (G_0, X_0) only that it is suitable, and about the numbers only his condition (18) and n ≥ 50n_1. No property of the base point is used. That G_0 has no torsion is used to see that it is suitable, and once more at the end of the proof of his Theorem 4.13, which we do not use. So Proposition 4.6, and Proposition 4.4 on which it rests, hold for the sequence that begins with any suitable pair. For (G_j, X_j) this means: N_k is the kernel of G_j → G_k, the conditions "for all i < k" in the definitions of *close* and *reduced* are conditions for j ≤ i < k, and the overlap in the definition of an elementary move is measured in X_j.

*One constant.* We take ξ = 2n_1 + 1, where the printed text has ξ = n_1 + 1. The reason is the proof of Lemma 4.9. There the overlap is at least [gⁿ]/2 − 6π sinh ρ, and it has to be at least [g^m] + π sinh ρ, with m = ⌈n/2 − ξ⌉. So one needs [gⁿ] ≥ 2[g^m] + 14π sinh ρ. As n ≥ 2m + 2(ξ − 1), and as the injectivity radius of G_k on λX_k is at least 4π sinh ρ / n_1, the choice ξ = n_1 + 1 gives only about 8π sinh ρ, but ξ = 2n_1 + 1 gives about 16π sinh ρ. The other places where ξ is used still work: Lemma 4.7 needs less, and Lemma 4.12 needs that [g^m] is at least 10(n_1ρL_Sδ_1)^{1/2} (L_S is Coulon's constant for the stability of quasi-geodesics), which holds since m ≥ n/2 − ξ ≥ 22n_1. For us it matters only that ξ depends on n_1 alone.

Now let W be as in (g). By (f) W is trivial in G_k for some k ≥ j. By (A) the point y = W x_0 is moved by elementary moves to a point y′ close to x_0 of rank k, and y′ = y = x_0 in X_k. The point x_0 is close to itself. By (B) elementary moves lead from y′ to x_0. As y ≠ x_0, there is at least one move, and the first one is made at y itself. This is (g).

*Free groups.* For the free group of rank m let X_0 be its Cayley tree, with edges of length 2Lδ, where Lδ is the larger of the two bounds 1000δ and L_Sδ for [g] and [h] in the definitions of A(G, X) in the two papers. Then no nontrivial element has [g] ≤ Lδ, so A(G_0, X_0) = 0; [g]^∞ ≥ 2Lδ for g ≠ 1; and d_0 = Lδ. The commutator of two free generators moves x_0 by 8Lδ, which is less than ρ/20, as Coulon requires, since ρ is very large compared with Lδ. So all constants above can be chosen independent of m. This gives the uniform n_0 in part 1; the rest of the proof is the same for both parts. For m = 1 the group is finite.

A constant is called *uniform* if it depends only on δ, r_0, A_0, D_0, ξ and ρ. The letter C stands for uniform constants, different ones at different places. "n is large" means larger than a uniform constant. We fix (G_0, X_0) and an odd large n, and write P for G_0/G_0ⁿ.

**Fact 1.** For every uniform K there is a uniform L_1(K) with the following property. If p, q in X_j have distance at least L_1(K), then at most max(n, 2K/r_0 + 1) elements u of G_j satisfy |up − p| ≤ K and |uq − q| ≤ K.

*Proof.* Let U be the set of these u. By |ux − x| ≥ 2d(x, A_u) + [u] − 14δ the points p, q have distance at most K/2 + 7δ from A_u. A_u is 14δ-quasi-convex, so the points of [p, q] at distance at least K + 100δ from both ends lie in the 17δ-neighbourhood of A_u. Also [u] ≤ K. So by (c), if |p − q| ≥ 5K + A_0 + 300δ, any two elements of U generate a cyclic group. If U contains a loxodromic u_0, then all of U lies in the maximal virtually cyclic subgroup that contains u_0. It is infinite cyclic, generated by some h, and h^k in U implies |k| r_0 ≤ K. Otherwise let u_0 ≠ 1 be in U (if there is none, we are done). U lies in the centralizer Z of u_0. Z contains no loxodromic h, because ⟨h, u_0⟩ would be virtually cyclic, so infinite cyclic, but u_0 ≠ 1 has finite order. A subgroup of a hyperbolic group without elements of infinite order is finite. So Z is finite, and by (a) it has at most n elements. ∎

(The constant 17δ is not lost here: points deep inside [p, q] have distance at most 2δ + 14δ from A_u.)

**Fact 2.** Let u ≠ 1 in G_j have finite order, and K ≥ 0. Then {x : |ux − x| ≤ K} is bounded.

*Proof.* If not, there are points x_i → ∞ in this set and v_i in G_j with v_i x_i in a fixed compact set. The elements v_i u v_i^{−1} move v_i x_i by at most K, so there are only finitely many of them. So infinitely many v_i^{−1}v_1 (after renumbering) lie in the centralizer of u, which is finite by the proof of Fact 1. A contradiction. ∎

## 1. Three directions

∂X_j has more than two points. Take three of them, ω_1, ω_2, ω_3. There is a point at distance at most C from the three geodesics between them; by (d) we may assume, after a translation, that x_0 has distance at most D_0 + C from them. Let ℓ be a large uniform number, to be fixed below. For a = 1, 2, 3 let y_a be the point at distance ℓ from x_0 on a ray from x_0 to ω_a, and choose g_a in G_j with |g_a x_0 − y_a| ≤ D_0. Then, with D_1 = 3D_0 + C,

- | |g_a x_0 − x_0| − ℓ | ≤ D_0, and (g_a x_0 | g_b x_0)_{x_0} ≤ D_1 for a ≠ b.

So for every point y at most one a has (y | g_a x_0)_{x_0} > D_2 := D_1 + δ. For every a choose a set S(a) of two letters b with (g_a^{−1}x_0 | g_b x_0)_{x_0} ≤ D_2. A word a_1 a_2 … a_M in the letters 1, 2, 3 is *admissible* if a_{i+1} is in S(a_i) for all i. There are 3 · 2^{M−1} admissible words of length M. For such a word let h_i = g_{a_1} ⋯ g_{a_i} and v_i = h_i x_0, 0 ≤ i ≤ M. Then (v_{i−1} | v_{i+1})_{v_i} ≤ D_2. If ℓ is large enough, the stability of discrete quasi-geodesics gives, with D_3 = D_2 + 5δ,

- (1.1) (v_s | v_t)_{v_i} ≤ D_3 for s ≤ i ≤ t, and 0.99(t − s)ℓ ≤ |v_s − v_t| ≤ 1.01(t − s)ℓ.
- (1.2) The letter a_{i+1} is determined by h_i and any point y with (v_{i+1} | y)_{v_i} ≥ ℓ/2.

(1.2) holds because two different letters give two points v_{i+1} whose Gromov product at v_i is at most D_1, and ℓ/2 > D_1 + δ.

We now fix ℓ so large that this holds and that ℓ is at least 1000 times each of the finitely many uniform constants that occur below and do not depend on ℓ. In particular ℓ ≥ r_0.

## 2. Many words without high powers

Let K_1 = D_3 + 2000δ. We say that an admissible word of length M *has a long axis* if there are 0 ≤ s < t ≤ M and a loxodromic h in G_j such that v_s and v_t have distance at most K_1 from Y_h, and (t − s)ℓ ≥ Q · max(ℓ, [h]^∞). Here Q = ⌈C_1 log n⌉ with a large uniform C_1. Let a_M be the number of admissible words of length M without a long axis.

**Lemma 1.** If n is large, then a_{M+1} ≥ (2 − n^{−2}) a_M for all M ≥ 1. So a_M ≥ (2 − n^{−2})^M.

*Proof.* Induction on M. Each word w counted in a_M has two admissible extensions. We have to show that at most n^{−2}a_M extensions have a long axis. Consider an extension with a long axis, given by s, t, h. As w has none, t = M + 1. Let b = t − s.

*The shift.* Let k_0 ≥ 1 be the smallest number with k_0[h]^∞ ≥ 10ℓ, and τ = k_0[h]^∞. Then 10ℓ ≤ τ ≤ 20 max(ℓ, [h]^∞), so bℓ ≥ Qτ/20. Let f = h^{k_0} or h^{−k_0}, such that f moves Y_h in the direction from v_s to v_t. By (1.1) and quasi-convexity all v_i with s ≤ i ≤ t have distance at most K_2 = K_1 + D_3 + 10δ from Y_h, and they lie along Y_h in their natural order. As [f] ≥ 10ℓ is large compared with δ, Y_h has distance at most C from a line γ on which f acts as a translation by T, with τ ≤ T ≤ τ + C, and which is up to C a geodesic on every segment of length T. So for s ≤ i ≤ t the point f v_i lies at distance at most C from γ, and it is T further along γ than v_i, up to C. If f v_i is not beyond v_t, let i* be an index for which v_{i*} is closest to f v_i. The steps of the path have length between 0.99ℓ and 1.01ℓ, so

- |f v_i − v_{i*}| ≤ ℓ, and 8 ≤ i* − i ≤ 1.2T/ℓ.

Let q = s* − s. Then q ≥ 8, and b ≥ Qτ/(20ℓ) ≥ Qq/26.

*Few choices for f.* Let c_0 be a uniform integer with 0.99c_0ℓ ≥ L_1(2ℓ). For i = s and i = s + c_0 the point f v_i is not beyond v_t, because |v_s − v_t| ≥ 0.99bℓ ≥ 0.049Qτ, and Q is large compared with c_0. Then f maps v_s to a point at distance at most ℓ from v_{s*}, and v_{s+c_0} to a point at distance at most ℓ from v_{(s+c_0)*}, and s* < (s + c_0)* ≤ s* + 2c_0. Suppose we know s, s*, (s + c_0)* and the letters of the word up to index e = s* + 2c_0. If f_1, f_2 are two possible values of f, then f_1^{−1}f_2 moves v_s and v_{s+c_0} by at most 2ℓ. By Fact 1 there are at most n possible values of f (n is larger than 4ℓ/r_0 + 1).

*The other letters are determined.* Suppose we know f and h_i, where e ≤ i < t. Then we know y = f v_i. Along γ the points v_i, v_{i+1}, f v_i lie in this order, with v_{i+1} at distance about ℓ and f v_i at distance at least 10ℓ − C from v_i. So (v_{i+1} | y)_{v_i} ≥ ℓ/2, and by (1.2) we know the letter a_{i+1}.

*Counting.* So the extended word is determined by q, b, the number (s + c_0)* (at most 2c_0 choices), f (at most n choices) and the first e = M + 1 − b + q + 2c_0 letters, which form a word without a long axis. If Q ≥ 52(2c_0 + 2), then b ≥ Qq/26 implies k := b − q − 2c_0 − 1 ≥ Qq/52. In particular e = M − k < M, and by induction a_{M−k} ≤ 1.5^{−k}a_M. The number of extensions with a long axis is therefore at most

Σ_{q ≥ 8} Σ_{k ≥ Qq/52} 2c_0 n · 1.5^{−k} a_M ≤ 12c_0 n · 1.5^{−8Q/52} a_M ≤ n^{−2} a_M,

if C_1 and n are large. The last sentence of the lemma follows, since a_1 = 3. ∎

**Consequence (S1).** Let w be admissible of length M without a long axis, z = h_M and γ = [x_0, z x_0]. If h is loxodromic, v is in G_j, and p, p′ are two points of vγ at distance at most 1000δ from Y_h, then |p − p′| ≤ R[h]^∞, where R = ⌈C_2 log n⌉ with a uniform C_2.

*Proof.* We may take v = 1 (replace h by v^{−1}hv). By (1.1) every v_i has distance at most D_3 + 4δ from γ. The v_i whose nearest points on γ lie between p and p′ have distance at most K_1 from Y_h. If |p − p′| > 4ℓ, let v_s and v_t be the first and the last of them; then |p − p′| ≤ 1.01(t − s)ℓ + 3ℓ. There is no long axis, so |p − p′| ≤ (1.01Q + 4) max(ℓ, [h]^∞) ≤ (1.01Q + 4)(ℓ/r_0)[h]^∞. ∎

Let κ = 1/(1000R).

## 3. Three words that have little in common

**Lemma 2.** Let n be large, and let j be fixed. For all large M there are admissible words w_1, w_2, w_3 of length M without a long axis such that the elements z_i = h_M(w_i) and the geodesics γ_i = [x_0, z_i x_0] satisfy:

(S2) if u is in G_j, and p, p′ are points of γ_i with |p − p′| ≥ κMℓ such that up and up′ have distance at most 1000δ from γ_k, then i = k and u = 1.

*Proof.* We count the triples (w_1, w_2, w_3) of admissible words, without a long axis, for which (S2) fails. Suppose it fails for i, k, u. Write v_a and v′_a for the points of w_i and w_k. By (1.1) and quasi-convexity there is an interval I of at least 0.9κM indices such that for a in I the point uv_a has distance at most C from γ_k. Let a* be an index such that v′_{a*} is closest to uv_a; the distance is at most ℓ. The path a ↦ uv_a runs along γ_k in one direction. So a ↦ a* is increasing or decreasing on I, up to indices that differ by at most 1, and it changes distances of indices by a factor between 0.95 and 1.05, up to an error of 2.

Let N be the number of v in G_j with |vx_0 − x_0| ≤ 2ℓ. It is finite, and it does not depend on M (but on j).

*(i) i ≠ k.* Let w_i be known. Let a_0 be the end of I for which a_0* is smallest, and a_1 the other end. Suppose we know a_0, a_1, a_0*, a_1* and the letters of w_k up to index a_0*. The element v = (h′_{a_0*})^{−1} u h_{a_0} moves x_0 by at most ℓ. So there are at most N possible values for v, and v determines u. Now suppose h′_e is known, with a_0* ≤ e < a_1* − 2. The point y = uv_{a_1} is known. The points v′_e, v′_{e+1}, y lie at distance at most C from γ_k or at most ℓ from a point there, in this order, and y is at distance at least 0.9ℓ from v′_{e+1}, on the far side. So (v′_{e+1} | y)_{v′_e} ≥ ℓ/2, and by (1.2) the next letter is determined. So at least 0.8κM letters of w_k are determined by the other data. The number of such triples is at most C N M⁴ 2^{3M − 0.8κM}.

*(ii) i = k, a ↦ a* increasing, and |a_0* − a_0| ≤ 8 for the first index a_0 of I.* Here u ≠ 1. Let a_1 be the last index of I. The points uv_a and v_a both run along γ_i in the same direction, and |uv_{a_0} − v_{a_0}| ≤ 10ℓ. As u is an isometry, |uv_a − v_a| ≤ 11ℓ for all a in I. The element v = h_{a_0}^{−1}uh_{a_0} ≠ 1 moves x_0 and the point h_{a_0}^{−1}v_{a_1} by at most 11ℓ, and these two points have distance at least 0.8κMℓ. There are only finitely many v ≠ 1 that move x_0 by at most 11ℓ, and their number does not depend on M. By Fact 2 those of finite order are excluded if M is large. So u is loxodromic, and [u]^∞ ≤ 11ℓ. Let c be a uniform integer such that cr_0 is large compared with δ. Then u^c moves the points v_a, a in I, by at most 11cℓ, and [u^c] is large compared with δ, so these points have uniformly bounded distance from Y_u. By quasi-convexity those v_a with a in I that are not among the first or last C indices of I have distance at most K_1 from Y_u. So w_i has a long axis if M is large. This was excluded. So case (ii) does not occur for large M.

*(iii) i = k, increasing, and |a_0* − a_0| > 8.* We may assume a_0* ≥ a_0 + 8; otherwise replace u by u^{−1} and exchange the roles of the two intervals (rounding may change the difference by 1). Then uv_a is further along γ_i than v_a, by at least 7ℓ, for all a in I. Suppose we know a_0, a_1, a_0*, a_1* and the letters up to index a_0*. As in (i) there are at most N possible values of u. Suppose h_e is known, a_0* ≤ e < a_1* − 2. Then y = uv_{min(e, a_1)} is known, since min(e, a_1) ≤ e and e ≥ a_0. If e ≤ a_1, then y is at least 7ℓ further along γ_i than v_e. If e > a_1, then y is within ℓ of v_{a_1*}, so also further along than v_{e+1}, by at least 0.9ℓ. In both cases (v_{e+1} | y)_{v_e} ≥ ℓ/2, and the next letter is determined. So the number of such triples is at most C N M⁴ 2^{3M − 0.8κM}.

*(iv) i = k, decreasing.* On one part of I we have a < a*, on the other part a ≥ a*. If the first part has at least 0.4κM indices, let it be [a_0, a_2]. Then a_2 ≤ a_2* < a_0*, up to an error of 2 in the indices. The letters with indices between a_2* + 2 and a_0* − 2 are determined by the letters up to a_2* + 2, by the indices and by one of at most N values of (h_{a_2*})^{−1}uh_{a_2}: the point y = uv_{a_0} is known and lies beyond all of them. If the second part is the longer one, replace u by u^{−1}. So the number of such triples is at most C N M⁴ 2^{3M − 0.3κM}.

*Conclusion.* By Lemma 1 there are at least (2 − n^{−2})^{3M} ≥ 2^{3M − 3Mn^{−2}} triples of admissible words without a long axis. As κ = 1/(1000R) and R is at most a constant times log n, we have 0.3κ > 4n^{−2} for large n. So for large M there are more triples than those for which (S2) fails. ∎

## 4. The walk

Let F ⊂ P be finite and not empty. We may assume 1 ∈ F: otherwise take f in F and treat f^{−1}F. If T′ = f^{−1}F ∪ {z_1, z_2, z_3} is a tile, then so is fT′ = F ∪ {fz_1, fz_2, fz_3}, because cT′ = (cf^{−1})(fT′). Choose for each f in F an element f̂_0 of G_0 that is mapped to f, with 1̂_0 = 1. By (e) we can choose j so large that the images f̂ of these elements in G_j satisfy |f̂x_0 − x_0| ≤ δ/2 in X_j. We fix this j. Let F̂ be the set of all f̂. Let E be the set of all f̂, f̂^{−1} and f̂f̂′^{−1} with f, f′ in F. Then |gx_0 − x_0| ≤ δ for all g in E. If f ≠ f′, then f̂f̂′^{−1} ≠ 1, because its image in P is not 1.

For this j take M large and z_1, z_2, z_3 in G_j as in Lemma 2. We denote their images in P by the same letters. Let Z = {z_1, z_2, z_3} ⊂ P, T = F ∪ Z and Q_i = (z_i^{−1}T ∖ {1})T^{−1}Z. By part 1 of `peelable-tiles-survive-random-sections` T is a tile of P if every nonempty finite B ⊂ P has a *free* element: an x in B such that for some i the set xQ_i contains no element of B except possibly x.

Suppose that B is finite, not empty, and has no free element. Then for every x in B and every i there is q in Q_i with xq in B and xq ≠ x, so q ≠ 1. Write q = z_i^{−1} t t′^{−1} z_k with t, t′ in T and z_i^{−1}t ≠ 1. Replace t and t′ by their representatives in F̂ ∪ {z_1, z_2, z_3} ⊂ G_j. Then t is not z_i, and we get a representative q̂ of q in G_j. After cancelling equal neighbours, q̂ is one of the following, where f, f′ are in F, g = f̂f̂′^{−1}, and l ≠ i:

| t | t′ | q̂ | |
|---|---|---|---|
| f̂ | z_k | z_i^{−1} f̂ | |
| f̂ | z_l′, l′ ≠ k | z_i^{−1} f̂ z_{l′}^{−1} z_k | |
| f̂ | f̂′ | z_i^{−1} g z_k | f ≠ f′ or i ≠ k, as q ≠ 1 |
| z_l | z_k | z_i^{−1} z_l | |
| z_l | z_l, l ≠ k | z_i^{−1} z_k | i ≠ k, as q ≠ 1 |
| z_l | z_l′, l′ ≠ k, l | z_i^{−1} z_l z_{l′}^{−1} z_k | |
| z_l | f̂′ | z_i^{−1} z_l f̂′^{−1} z_k | |

So q̂ is a product of one to four *chunks* z_i^{±1}, with elements of E between them. The first chunk is z_i^{−1}. The last one is some z_k, or q̂ = z_i^{−1}f̂. The *type* of a chunk z_i^ε is the pair (i, ε).

*The walk.* Start at any point x_1 of B. At the point x_k choose i, take q as above for this i, and let x_{k+1} = x_k q. The rule: if the last chunk before was z_l, then i ≠ l. If the last step was z_l^{−1}f̂, or at the start, every i is allowed. So there are always at least two choices. Which q is used is not up to us. We make the choices as in the following lemma.

**Lemma 3.** In the walk one can choose the indices i such that the sequence θ_1, θ_2, … of the types of all chunks never contains a 65th power of a nonempty word.

(This is Lemma 3 of `burnside-groups-of-infinite-rank-are-monotileable-proof`; we repeat its proof.)

*Proof.* We choose some of the θ's: a *choice* is made for the first chunk of each step, there are at least two different possible symbols, and between two choices the opponent adds at most three symbols.

For a finite sequence θ_1 … θ_N and p ≥ 1 let r_p be the length of the longest suffix that has period p, where r_p ≥ p if p ≤ N. Let the weight of p be w_p = 2^{−(65p − r_p)/8} if r_p > p, and w_p = 0 otherwise. Let Φ be the sum of all weights. If the sequence ends with a 65th power of a word of length p, then r_p ≥ 65p, so Φ ≥ 1. We show that we can keep Φ < 1.

Add a symbol s. If s is equal to the symbol p places before, then r_p grows by 1: a positive weight is multiplied by 2^{1/8}, and a weight 0 becomes at most 2^{−(64p − 1)/8}. If not, the new weight is 0. The new positive weights that come from weights 0 have sum at most η = Σ_{p ≥ 1} 2^{1/8} 2^{−8p} < 0.005. So Φ becomes at most 2^{1/8}Φ + η.

At a choice, two different symbols s and s' continue the periods of disjoint sets of numbers p. So for one of them the old positive weights that survive have sum at most Φ/2. We take this one; then Φ becomes at most 2^{1/8}Φ/2 + η.

Let Φ_k be the value before the k-th choice, Φ_1 = 0. After the choice and at most three more symbols, Φ_{k+1} ≤ 2^{4/8}Φ_k/2 + 4 · 2^{3/8}η ≤ 0.71Φ_k + 5.2η. So Φ_k ≤ 18η for all k, and at every moment Φ ≤ 2^{1/2} · 18η + 5.2η < 32η < 1. ∎

As B is finite, x_k = x_l for some k < l. Let W in G_j be the product of the elements q̂ of the steps from x_k to x_l. Then W = 1 in P. We write

W = c_1 g_1 c_2 g_2 ⋯ c_r g_r, with chunks c_t of type (i_t, ε_t) and g_t in E. (4.1)

By the table and the rule, at every *junction* c_t g_t c_{t+1} we have:

- if ε_t = −1 and ε_{t+1} = 1, then g_t ≠ 1 or i_t ≠ i_{t+1};
- if ε_t = 1 and ε_{t+1} = −1, then g_t = 1 and i_t ≠ i_{t+1}.

## 5. The shape of W in X_j

Let P_t = c_1 g_1 ⋯ c_{t−1} g_{t−1}, a_t = P_t x_0, b_t = P_t c_t x_0 and ζ_t = P_t[x_0, c_t x_0] = [a_t, b_t]. Then |b_t − a_{t+1}| ≤ δ. We have [x_0, z_i^{−1}x_0] = z_i^{−1}γ_i, so ζ_t = u_t γ_{i_t} with u_t = P_t if ε_t = 1, and u_t = P_t c_t if ε_t = −1. All ζ_t have length between 0.99Mℓ and 1.01Mℓ.

**Junctions.** (a_t | b_{t+1})_{b_t} ≤ κMℓ + C. Otherwise subsegments of ζ_t and ζ_{t+1} of length at least κMℓ, which begin near b_t, have distance at most 1000δ from each other. By (S2) then i_t = i_{t+1} and u_t = u_{t+1}. We compute u_t^{−1}u_{t+1}. It is g_t for the signs (−, +); z_{i_t}g_tz_{i_{t+1}}^{−1} for (+, −); z_{i_t}g_t for (+, +); g_tz_{i_{t+1}}^{−1} for (−, −). In the first two cases, with i_t = i_{t+1}, it is 1 only if g_t = 1, and this is excluded by the list in Section 4. In the last two cases it is not 1, because |g_tx_0 − x_0| ≤ δ and |z_ix_0 − x_0| is large.

As κ is small if n is large, the stability of discrete quasi-geodesics applies to the points x_0, b_1, b_2, …, b_r, whose consecutive distances are at least 0.98Mℓ, with Gromov products at most 2κMℓ. (The constant in this statement scales with the space: for products at most Θ ≥ C the distances have to be at least CΘ.) So the b_t have distance at most 3κMℓ from the geodesic σ = [x_0, Wx_0], and they lie along σ in their natural order. In particular Wx_0 ≠ x_0. The middle points of ζ_t and ζ_{t+1} are far from the ends, so they have distance at most C from σ. Between these two points σ runs near the geodesic that joins them, and by thin triangles this one runs first near ζ_t and then near ζ_{t+1}. With hyperbolicity constants written out, this gives

- (5.1) σ is the union of consecutive segments σ_1, …, σ_r with lengths between 0.9Mℓ and 1.1Mℓ, and every point of σ_t has distance at most 100δ from ζ_t.

(Here the first and the last segment may be shorter or longer by at most δ.)

## 6. W has no high powers

By (g) there are a loxodromic g in G_j and m ≥ n/2 − ξ ≥ 0.4n with D({x_0, Wx_0}, Y_g) ≥ [g^m] ≥ m[g]^∞. Let τ = [g]^∞. As nr_0 is large, σ contains a segment [p, q] of length at least 0.3nτ, all of whose points have distance at most 200δ from Y_g. We show that this is impossible.

**Case τ ≤ 10κMℓ.** Take a segment J ⊂ [p, q] of length 3Rτ. This is possible because 3R ≤ 0.3n for large n. Its length is at most 30RκMℓ = 0.03Mℓ. So J meets at most two of the segments σ_t, and it has a part of length at least 1.5Rτ in one of them. By (5.1) there are two points of ζ_t at distance at most 300δ from Y_g whose distance is at least 1.5Rτ − 200δ > Rτ. (R is large and τ ≥ r_0.) This contradicts (S1).

**Case τ > 10κMℓ.** Let p be the end of [p, q] nearer to x_0. Replacing g by g^{−1}, which changes neither Y_g nor τ, we may assume that g moves Y_g in the direction from p to q. For x in [p, q] at distance at least τ + C from q, the point gx has distance at most 500δ from a point of [p, q] that is τ further along, up to C. Let σ_t ⊂ [p, q] have distance at least τ + 2Mℓ from q. Such t exist: |p − q| − τ − 2Mℓ ≥ 0.2nτ − 2Mℓ ≥ (2nκ − 2)Mℓ ≥ 8Mℓ for large n, because nκ → ∞. Then gσ_t runs near a segment of [p, q] of length at most 1.1Mℓ + C, which meets at most three of the segments σ_{t′}. So for some t′ there are two points of ζ_t at distance at least 0.25Mℓ whose images under g have distance at most 1000δ from ζ_{t′}. By (S2), i_t = i_{t′} and u_{t′}^{−1}gu_t = 1. So gζ_t = ζ_{t′}. As g preserves the direction along [p, q], also ε_t = ε_{t′}. We write t′ = φ(t). The middle point of ζ_t is mapped to the middle point of ζ_{t′}. So φ(t) > t, and as different middle points have distance at least 0.8Mℓ, we get τ ≥ 0.7Mℓ. Also φ preserves the order. In the same way, g^{−1} maps ζ_s to some ζ_{s′} if σ_s ⊂ [p, q] has distance at least τ + 2Mℓ from p.

Let α be the smallest index such that σ_α ⊂ [p, q] has distance at least 3Mℓ from p. For t ≥ α, with t + 1 still in the range where φ is defined, φ(t + 1) = φ(t) + 1: otherwise there is s with φ(t) < s < φ(t + 1); σ_s has distance at least τ + 2Mℓ from p; so g^{−1}ζ_s = ζ_{s′} with t < s′ < t + 1, a contradiction. So φ(t) = t + d for a fixed d ≥ 1, and the types satisfy type(t + d) = type(t), for all t ≥ α such that σ_t has distance at least τ + 2Mℓ from q.

Let m_t be a point of σ_t at distance at most C from the middle point of ζ_t; it exists by (5.1). Then m_α has distance at most 6Mℓ ≤ 9τ from p. By induction on k ≤ 64, the index α + (k − 1)d is in the range, and m_{α+kd} is kτ further along than m_α, up to kC. So for all t with α ≤ t < α + 64d the segment σ_t ends at distance at most 9τ + 64(τ + C) + 2Mℓ ≤ 78τ from p. As |p − q| ≥ 0.3nτ ≥ 90τ for large n, all these t are in the range. So the types of the chunks number α, …, α + 65d − 1 form a 65th power of a word of length d. This contradicts the choice of the walk.

So every nonempty finite B ⊂ P has a free element, and T = F ∪ Z is a tile of P. As T has at most three elements outside F, this also proves part 3. ∎
