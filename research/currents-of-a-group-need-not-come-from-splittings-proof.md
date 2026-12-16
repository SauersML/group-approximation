---
rg: 2
id: currents-of-a-group-need-not-come-from-splittings-proof
kind: route
title: Exchanges and Følner cochains, and a loop folded in two ways in turn
target: currents-of-a-group-need-not-come-from-splittings
requires: []
---
Notation as on the claim page. G has a finite generating set, and the Cayley graph has edges x → xt. *Rooms*: the people in the house x have the places (x, 0), …, (x, K). In part 1 the person who moves from x to xs starts in room 0. For a hyperbolic group and its quasiconvex subsets we use the words of the papers that are quoted.

**Flows.** For a permutation π of G × {0, …, K} that moves everybody by a bounded distance choose paths of bounded length from x to π(x). Let n_π(e) be the net number of paths over the edge e. This is a bounded integral 1-cycle. Let P_r be the complex with all triangles of diameter at most r. Up to boundaries of bounded integral 2-chains in some P_r the cycle does not depend on the choices, and n_{πσ} = n_π + n_σ.

**Part 1.** *Only if.* A round has cycles of bounded diameter and bounded overlap, so its flow is a boundary of a bounded integral 2-chain. *If.* Let π move only the people in room 0, and let n_π = ∂b with b a bounded integral 2-chain on P_r.

*Step 1, rotations; they need no extra people.* For a triangle T = (x, y, z) let ρ_T be the 3-cycle of the places (x, 0), (y, 0), (z, 0). It is a product of two exchanges at distance at most r, and each of these is a product of at most 2r − 1 exchanges between neighbours along a path. Each triangle meets a bounded number of others, also after thickening by r. So the triangles can be coloured with finitely many colours such that those of one colour, with their paths, are disjoint. For each colour, and for k = 1, …, ‖b‖_∞, turn all T of this colour with |b(T)| ≥ k at the same time, in the direction given by the sign. The product ρ takes finitely many rounds and moves only room 0. For the flow we do not count the exchanges by which ρ is carried out, but let each person who is turned from x to y go along one fixed path from x to y, the same path as from y to x, and the edge itself if x and y are neighbours. With these paths ρ has flow ± ∂b. Take the sign such that π′ = πρ has flow 0 on every edge, with the paths put together from those of π and of the turns. These paths have length at most some R. Rotations and R depend on b and r, not on K.

*Step 2, the choice of K.* Only people in room 0 move under π′. So at most K := R·|B_R| passages go through one house, where B_R is the ball of radius R. This number does not depend on the number of rooms, so now we can take K extra rooms and give every passage its own room in the house that it reaches.

*Step 3, walking.* The person p with path x_0, x_1, …, x_L has the places (x_0, 0), (x_1, k_1), …, (x_L, k_L), all different, also for different p. In round j every p changes places with the person in (x_j, k_j). After R rounds p is in the house x_L. The person who lived in (x_j, k_j) is now in the house x_{j−1}: pushed over one edge, against the path, once.

*Step 4, back home.* The flow of π′ is 0 on every edge. So over each edge equally many people were pushed in both directions. Pair them and exchange each pair, in one round. Now everybody is in the right house. Order the rooms inside each house, in finitely many rounds. ∎

So s ↦ class of the flow is a homomorphism from G to an abelian group, with kernel S(G).

**Test functions.** If c is a finitely supported 1-cochain and n = ∂b, then |⟨n, c⟩| ≤ ‖b‖_∞ ‖δc‖_1. So (T): *if there are finitely supported c_k on each P_r with |⟨n, c_k⟩|/‖δc_k‖_1 → ∞, then no multiple of n is the boundary of a bounded 2-chain.*

**Part 2.** The number φ_e(s) does not depend on p: for another vertex q the paths q → p and sp → sq cancel, since the second is the image of the first under s, traversed backwards. Let 𝒯 be the tree, A the stabilizer of e, and choose a G-map f from G to the vertices of 𝒯. For an edge (x, y) of P_r let c_e(x, y) be the number of times, with sign, that the path from f(x) to f(y) crosses e. Then δc_e = 0, c_e is A-invariant, and its support is finite modulo A. So c_e = Σ_{a∈A} a·c_0 with c_0 of finite support. For finite A_k ⊂ A put c_k = Σ_{a∈A_k} a·c_0. The value of δc_k on a triangle is a sum over those a in A_k for which a·c_0 meets the triangle, and it is 0 if all such a in A are in A_k. There are finitely many triangles modulo A to look at, so ‖δc_k‖_1 ≤ C|∂A_k|, where ∂A_k is the boundary for a fixed finite subset of A. Since the flow n_s is invariant under G from the left, ⟨n_s, c_k⟩ = |A_k|⟨n_s, c_0⟩. And ⟨n_s, c_0⟩ is the sum over x in A\G of the signed number of crossings of e by the path from f(x) to f(xs), that is, of x⁻¹e by the path from f(1) to f(s). So it is φ_e(s), up to a sign that depends only on conventions. (This also shows that φ_e is a homomorphism: the sum of the crossings along the paths p → sp → ss′p does not change when backtracking is removed.) Take Følner sets A_k in the amenable group A and use (T). (c_0, C and the sets A_k depend on r; this does no harm, since (T) is used for each r separately.) ∎

**Part 3.** Let H be the subgroup. G is a disjoint union of left cosets of H⟨s⟩, and we treat all in the same way. The element s is central in H⟨s⟩, and Q = H⟨s⟩/⟨s⟩ is not amenable. By Block and Weinberger there is a bounded integral function u on the edges q → qt of Q such that at every point one more unit comes in than goes out. Pull u back to H⟨s⟩; there it is invariant under x ↦ xs. Let b be the sum of the squares (x, xt, xts, xs) with multiplicity u(x → xt). In ∂b the edges x → xt cancel, because u is invariant under s. The edge x → xs gets the multiplicity (in − out) = 1. So ∂b is the flow of s. ∎

**Part 4.** Let v be a vertex and N the set of its neighbours. A_Γ is an HNN extension with stable letter v and edge group A_N; the homomorphism φ_e of part 2 is the exponent sum of v. If the vertices in N are pairwise joined, then A_N is free abelian, and part 2 applies. If not, then v commutes with two vertices that generate a free group, and v is in S(G) by part 3. So if the exponent sums of s at all vertices of the first kind are 0, then s is a product of elements of [G, G] and vertices of the second kind. ∎

**Part 5.** Let φ(x) = t⁻¹xt, and let 𝓑 be the sets A ⊂ N with finite boundary in the Cayley tree. This does not depend on the basis. Put v(A) = (χ(A) − |∂A|/2)/(1 − n), where χ(A) is the number of components and |∂A| the number of boundary edges. If m edges join two disjoint sets, then their union has m components less than the sum and 2m boundary edges less; so v is additive. It is invariant under N, v(N) = 1/(1 − n), and v(A) = |A| for finite A. The function φ_*v has the same properties. So d = φ_*v − v is additive, invariant under N, and 0 on N and on finite sets. Hence d is the flow of a class ζ in H_1(N; ℝ), and 2(n − 1)ζ is integral. For an end ξ of N let δ_ξ(A) be 1 if A contains a neighbourhood of ξ, and 0 otherwise. Then u_ξ = v + δ_ξ/(n − 1) is 0 on N. It is a bounded flow on the tree for which one more unit comes in than goes out at each vertex, and φ_*u_ξ = u_φ(ξ) + d. On the coset t^j N take the flow u_ξ with ξ = φ^j(ξ_0), and let b be the sum of the squares (x, xx_i, xx_i t, xt) with these multiplicities. As in part 3, the edges x → xt get multiplicity 1 in ∂b, and on each coset of N the flow ± d is left. So the flow of t is ± the flow of ζ, up to ∂b. Multiply by 2(n − 1). If b_1(G) = 1, then a power of z is in [G, G]. ∎

**Part 6.** Suppose sⁿ is in S(G) with n ≥ 1. Take a word w for s_1ⁿ in the generators of G_1. It gives s_iⁿ in every G_i, and sⁿ in G. There are r, at least the length of w, and a bounded integral 2-chain b on P_r(G) whose boundary is the flow of sⁿ, with the path w from x to xsⁿ. If i is large, then G_i → G is injective on the ball of radius 2r, so P_r(G_i) → P_r(G) is a covering. The pulled back chain is bounded, and its boundary is the flow of s_iⁿ. So s_iⁿ is in S(G_i) for all large i, and s_i is not a current. ∎

**Part 7.** *Step 1, the base group.* The idea comes from A. Minasyan's group with property (FA) that acts on a real tree ([arXiv 1403.1149](https://arxiv.org/abs/1403.1149)). We need a finitely generated group M with property (FA), finite subgroups G_0 < G_1 < … (not the groups G_i of part 6) and elements a_1, a_2, … of M with

- (P1) a_i commutes with every element of G_{i−1},
- (P2) M is generated by G_i and a_i G_i a_i⁻¹,
- (P3) M contains a free group Φ of rank 2.

The theorem in his section "Construction of a suitable group M" gives all of this except (P3); the numbering is ours. M is there the limit of hyperbolic groups K_0 → K_1 → …. In step n one forms F_n, the fundamental group of a graph of groups with vertex groups K_{n−1} and G_n and edge groups G_{n−1}, and takes a hyperbolic quotient K_n of F_n that is injective on a quasiconvex set W_n and onto on K_{n−1} and on H = ⟨G_n, t_n G_n t_n⁻¹⟩. To get (P3) add to W_0 a quasiconvex free subgroup Φ of rank 2 of K_0. The quotient theorem ([arXiv math/0406126](https://arxiv.org/abs/math/0406126), main theorem, part 2) keeps quasiconvex subsets of W_n quasiconvex. So if Φ is quasiconvex in F_n, then it stays free and is quasiconvex in K_n. And if Φ is quasiconvex in K_{n−1}, then also in F_n: the edge groups of F_n are finite, so there is a coarsely Lipschitz retraction of F_n to K_{n−1}, and K_{n−1} is not distorted in F_n. The theorem needs that W_n is quasiconvex and small relative to K_{n−1} and H. It is quasiconvex as a finite union of quasiconvex subgroups. Its members other than Φ are elementary, as in Minasyan's paper, and K_{n−1} and H are not; so for them the criterion there holds. For Φ it is enough that K_{n−1} ∩ fΦf⁻¹ has infinite index in K_{n−1}, and H ∩ fΦf⁻¹ in H, for all f in F_n.

- For K_{n−1} and f in K_{n−1}: otherwise K_{n−1} is virtually free and infinite, so it does not have (FA); but it is a quotient of K_0, which is hyperbolic, not elementary, and has (FA).
- For K_{n−1} and other f: the intersection fixes an edge of the Bass–Serre tree of F_n, so it is finite.
- For H: the intersection fixes a vertex. If it had finite index, then H would fix a vertex. But G_n and t_n G_n t_n⁻¹ each fix exactly one vertex, and these are different.

*Step 2, the groups Q_i.* Let β_i : M → M_i be a copy of M, and

Q_i = ⟨M, M_i, s | g = β_i(g) and sg = gs for all g in G_{i−1}⟩.

This is an HNN extension of M *_{G_{i−1}} M_i with stable letter s and edge group G_{i−1}. Put x = β_{i+1}(a_i) in Q_{i+1}. Let φ_i : Q_i → Q_{i+1} be the identity on M, φ_i(s) = s, and

- for odd i: φ_i(β_i(g)) = x g x⁻¹,
- for even i: φ_i(β_i(g)) = x s⁻¹ g s x⁻¹.

For g in G_{i−1} both are g, by (P1) and since s commutes with G_i in Q_{i+1}. So φ_i is well defined. Its image contains M, s, G_i = β_{i+1}(G_i) and in both cases x G_i x⁻¹ = β_{i+1}(a_i G_i a_i⁻¹). By (P2) it contains M_{i+1}. So φ_i is onto. Let Q be the limit. M embeds in Q, and there is ψ : Q → ℤ with ψ(s) = 1 and ψ = 0 on M and all M_i. Since M is finitely generated with (FA), its abelianization is finite, and b_1(Q) = 1.

*Step 3, s is a current.* In Q_i the edge group is finite and φ_e(s) = ±1, so s is a current of Q_i by part 2. By part 6 it is a current of Q, and c(Q) = 1.

*Step 4, fixed vertices.* Let Q act on a tree without inversions and with amenable edge stabilizers. M has (FA) and is not amenable, so it fixes exactly one vertex u. The image of M_i is conjugate to M, so it fixes exactly one vertex w_i. With x as above, x fixes w_{i+1}, and w_i = xu for odd i, w_i = x s⁻¹u for even i. Now G_i fixes w_{i+1} and all sᵏu, and x G_i x⁻¹ fixes w_{i+1} and all x sˡu. The median of sᵏu, x sˡu and w_{i+1} is fixed by both groups, so by M_{i+1}, so it is w_{i+1}. Hence w_{i+1} lies between sᵏu and x sˡu for all k and l. Put p_i = d(u, w_i) and q_i = d(u, s w_i). Then

- for odd i: p_i = 2p_{i+1} and q_i = p_{i+1} + q_{i+1},
- for even i: p_i = p_{i+1} + q_{i+1} and q_i = 2q_{i+1}.

So p_i + q_i is p_{i+1} + q_{i+1} plus 2p_{i+1} or 2q_{i+1}. These are non-negative integers and the sums do not increase, so from some i on they are constant. Then p_{i+1} = 0 for odd i and q_{i+1} = 0 for even i. For large odd i we get p_{i+1} = 0, and since i + 1 is even, 0 = p_{i+1} = p_{i+2} + q_{i+2}. So for j = i + 2 we have w_j = u and su = u. M, M_j and s generate Q, so Q fixes u. ∎

*Why two kinds of steps.* In every case s commutes with the union G_∞ of all G_i. With odd steps only, Q would be the HNN extension with stable letter s and edge group G_∞ of the limit of the groups M *_{G_{i−1}} M_i. So it would split over G_∞, which is locally finite, so amenable.

**Amenable groups.** Let G be amenable and let no power of s be in [G, G]. Then there is φ : G → ℤ with φ(s) ≠ 0. G acts on the line through φ, all edge stabilizers are amenable, and s crosses the orbit of an edge a non-zero number of times. So s is a current by part 2, and it comes from a splitting. ∎

**Surface groups.** Let G be the group of a closed orientable surface of genus g ≥ 1. The intersection form on H_1 is unimodular, so an element s with non-zero class in H_1 has non-zero intersection number with one of the 2g standard simple closed curves. The lifts of this curve to the plane are dual to a tree on which G acts with cyclic edge stabilizers, and φ_e(s) is the intersection number up to sign. So s is a current, and S(G) = [G, G]. ∎

**Thompson's group.** F/[F, F] ≅ ℤ² by the logarithms of the slopes at 0 and 1. If F is amenable, then every s with no power in [F, F] is a current, as above. Since ℤ² has no torsion, S(F) = [F, F]. If F is not amenable, let s have support in [0, 1/2]. It commutes with the copy of F with support in [1/2, 1], so it is in S(F) by part 3. The same holds with the halves exchanged, and these elements generate F modulo [F, F]. ∎

**Q is not finitely presented.** Otherwise the kernel of Q_1 → Q would be the normal closure of finitely many elements, so Q = Q_i for some i. But Q_i acts without a fixed vertex on the tree of its HNN extension, with finite edge stabilizers. ∎
