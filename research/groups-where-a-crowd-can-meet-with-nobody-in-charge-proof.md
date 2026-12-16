---
rg: 2
id: groups-where-a-crowd-can-meet-with-nobody-in-charge-proof
kind: route
title: Nest the rule until every influence is small, let the people walk around a sphere one after the other, and look at the rule under a microscope in the nilpotent case
target: groups-where-a-crowd-can-meet-with-nobody-in-charge
requires: []
artifacts: []
---
The letters are those of the statement: A is part 1, B part 2, B+ part 3, C part 4, D part 5 and F part 6. E is the theorem of `in-heisenberg-groups-one-person-always-decides`. It is not used here.

## A, B and the cones

**A.** *Nesting:* K groups of K people each find a place, then the K places do. The influences are at most the products of two old ones. So λ < 1 becomes λ², λ⁴, ... *Quasi-isometry:* if f: X -> Y has constants L and quasi-inverse f', then f(m(f'x_1,...,f'x_K)) has influences at most L²λ; first make λ < 1/L². This works for all metric spaces. *Retracts:* inclusion and retraction in place of f' and f. *Products:* use both rules side by side; if the numbers of people differ, add people whose position is ignored. ∎

**B.** Let γ be a loop of length n in the Cayley graph through 1. Let γ_i wait at 1, run through γ in the i-th of K equal parts of the time, and wait again. A straight change of parameters moves (γ,...,γ) to (γ_1,...,γ_K). So m(γ,...,γ), which is near γ, moves to m(γ_1,...,γ_K) through O(n²) cells of bounded size. The end is a chain of K loops m(1,..,γ,..,1). Choose λ' < λ above all influences and s so large that they stay below λ' + C/s =: λ'' < λ. Join every s-th point of such a loop by geodesics: this costs O(n) bounded cells and gives a loop of length at most λ''n + C'. So long loops are cut into shorter ones, G is finitely presented, and A(n) <= Cn² + K A(λ''n + C'). This gives the bound.

*Cones.* Here m becomes a map with m(x,...,x) = x that is λ-Lipschitz in each variable. Let σ: I^k -> X send the boundary to p and have diameter D. Let σ_i run through σ in the i-th of K slabs and be p elsewhere. The straight homotopy ends, on the i-th slab, with m(p,..,σ,..,p), a sphere through p of diameter at most λD, and stays within KλD of p. Repeat this on all slabs. In the j-th round everything stays within Kλ^j D of p, so the homotopies fit together to a continuous one that ends in p. ∎

## B+: conventions

*Exact agreement.* We may change a rule on the diagonal so that m(x,...,x) = x. This moves values by a bounded amount and changes no influence. We do this first and choose C afterwards.

*Coarse cubes.* A map f: {0,...,N}^k -> G has mesh D if points of the same unit cube go to points at distance at most D. N is its size. If we repeat values, a map of size N becomes a map of size R for any R >= N, with the same mesh up to a factor that depends only on k. We call this rescaling.

## B+: proof

By A there is a rule m for K people with influences below 1/4: if one person moves by d, the meeting place moves by at most d/4 + C. Let D >= 2C.

**Step 1 (spheres).** *For every k >= 1 there are D' and e such that every f: {0,...,N}^k -> G of mesh D that sends the boundary to one point p extends to a map F: {0,...,R}^(k+1) -> G of mesh D' with R <= D'N^e. Here F is f, rescaled, on the bottom, and p on all other faces. D' depends only on D, k and the rule, and e = log_2(2K).*

Proof. Let N = 2^j (rescale). Think of f as a map of the cube [0,1]^k, by rounding. For i = 1,...,K let φ_i: [0,1]^k -> [0,1]^k stretch the i-th of K slabs in the first coordinate over the whole cube and push the rest to the two end faces: φ_i(u) = (min(1, max(0, K u_1 - i + 1)), u_2, ..., u_k). Consider

    H(u,t) = m( f((1-t)u + tφ_1(u)), ..., f((1-t)u + tφ_K(u)) ).

At t = 0 this is m(f(u),...,f(u)) = f(u). If u is in the boundary, then all the points are in the boundary, because φ_i maps every face into itself, and H = m(p,...,p) = p. At t = 1, on the i-th slab, all but the i-th entry are p. So there H is

    f^i(v) = m(p,...,f(v),...,p),  v in the cube,

and f^i is p on the boundary. On a grid with O(N) steps in every direction, H has a mesh that depends only on K, k and D: each of the K entries moves by at most a constant times D.

Now look at f^i only at every second point. Two points of a cube of side 2 have f-values at distance at most 2D. So the values of f^i differ by at most 2D/4 + C <= D. **So f^i has size N/2 and again mesh D.** Between f^i and its values at every second point the distance is at most D, so one layer of thickness 1 leads from the one to the other.

Repeat this with each of the K maps f^i. After j rounds the size is 1, all points are boundary points, and the map is constant. Every round has the same constants, so the mesh of the whole does not grow. To put everything into one cube, take below the layer H, for the K maps f^i, K disjoint cubes of side R(N/2), and p outside of them. This is possible if R(N) >= C'N + 2K R(N/2) (straight changes of parameters move the slabs to the cubes). So R(N) <= D'N^e. ∎

*Spheres with no base point.* A map of mesh D of the boundary of {0,...,N}^(k+1) becomes a map as in Step 1 of size O(N) by opening the sphere at one point; the difference between the two is a homotopy inside the sphere, that is a collar of size O(N). So it extends to a cube of size polynomial in N, with bounded mesh.

**Step 2 (F_∞).** Let P_D be the Rips complex: the vertices are the elements of G, the simplices are the finite sets of diameter at most D. A map of a k-sphere into P_D is, after subdivision, a map of bounded mesh on the vertices of a grid, and by Step 1 it is homotopic to a constant in P_D'' for some D'' that depends on D and k only. (For k = 0 take geodesics.) So the system of the P_D is essentially k-connected for all k. G acts on every P_D with finite stabilizers and finitely many orbits of simplices. By Brown's criterion G is of type F_∞. ∎

**Step 3 (cycles).** Let X be the universal cover of a classifying space with finite skeleta. We may take X to be simplicial: two such covers are equivariantly chain homotopy equivalent, and in each degree the maps and homotopies are bounded, so a polynomial bound for one gives a polynomial bound for the other. Identify the vertices of X with points of G by an equivariant map; in every dimension the cells become sets of bounded diameter. Let z be a cellular k-cycle with r cells, k >= 1. If the support has several components, treat each one separately; the bounds add up. So let it be connected; then it lies in a ball of radius ℓ <= C r around a vertex p of the support. For each cell c in the support, also of lower dimension, we choose a coarse prism h_c on c x [0,1] with h_c = c at one end and p at the other, with bounded mesh and with size polynomial in ℓ, so that on each face c' of c it is h_c', rescaled. For a vertex this is a geodesic. If h is chosen on all cells of dimension below j, and c is a j-cell, then the bottom c, the top p and the prisms over the faces of c form a coarse j-sphere of polynomial size and bounded mesh. Step 1 fills it.

The prisms over the k-cells of z, with their signs, have boundary z, since those over the (k-1)-cells cancel. They consist of at most r times a polynomial in ℓ coarse unit cubes of bounded diameter. Send each vertex of a coarse cube to a vertex of X, and then, by induction over the dimension, each coarse unit cube to a cellular chain with the right boundary; cubes that do not depend on one of their coordinates go to 0. Up to translation there are only finitely many coarse unit cubes of a given mesh, so these chains have bounded size. The top gives 0. The bottom gives a cycle z', and z - z' is, by the same induction, the boundary of a chain with at most r times a polynomial in ℓ cells. So z bounds a chain with at most r·poly(r) cells. ∎

**What was known.** That the group is of type F_∞, and that spheres have polynomial fillings, also follows from the statement on cones in B and a theorem of Riley (Topology 42, 2003, Theorem D; seen only as quoted in arXiv 1702.02269). For groups with a polynomial combing B+ is known (Alonso; Epstein and others; Ji and Ramsey, arXiv 0808.3762; Behrstock and Druţu, arXiv 1507.01518). We do not know whether every democratic group has a combing.

## C: nilpotent groups

**C.** Z^d has the average, with influence 1/K. Now let G be virtually nilpotent and not virtually abelian.

*Lemma. Let N be a Carnot group that is not abelian. There is ε > 0 such that no map M: N^K -> N, for any K, with M(x,...,x) = x is ε-Lipschitz in each variable.*

*Proof.* Write N = R^a x N', where R^a comes from the central vectors of the first layer, and the first layer V of N' has no central vector except 0. Restrict M to N' and project to N'. This changes ε only by a constant factor that depends on N. So let N = N'. Let d = dim V, let Q be the homogeneous dimension, and let ε < 1/(2d). By Pansu, M has almost everywhere a derivative D(u_1,...,u_K) = α_1(u_1)···α_K(u_K), with graded homomorphisms α_i: N -> N that are ε-Lipschitz. **The images of different α_i commute.**

*If D is onto, at most d of the α_i are not trivial.* Let I_i = α_i(V). The I_i span V. A vector of I_i that is also in the span of the other I_j commutes with all I_j, j ≠ i, and with I_i. So it is central, and it is 0. So V is the direct sum of the I_i, and at most d of them are not 0. If I_i = 0, then α_i is trivial.

For h in N^K let φ_h(x) = M(h_1 x,...,h_K x). By Fubini, for almost all h its derivative at almost every x is δ(u) = α_1(u)···α_K(u). If δ is not onto, its Jacobian is 0. If it is, so is D, and δ is dε-Lipschitz with Jacobian at most (dε)^Q. By the area formula vol φ_h(B) <= (dε)^Q vol(B) < 2^(-Q) vol(B) for the unit ball B. This bound contains neither K nor h. But for h -> 1 the maps φ_h tend to the identity uniformly on B, so φ_h(B) contains the ball of radius 1/2. Contradiction. ∎

By Pansu the asymptotic cone of G is a Carnot group that is not abelian. If G were democratic, A would give in the cone rules with influences below every ε, against the Lemma. ∎

## D: closed orientable 3-manifolds

**D.** A free factor is a retract; Nil is excluded by C, Sol by B. Conversely, let G_j be the group of any other infinite prime summand. It is quasi-isometric to a CAT(0) space X_j: by geometrization the summand is S² x S¹, or it has one of the geometries E³, H³, H² x R or that of the universal cover of SL_2(R), which is quasi-isometric to H² x R, or it contains an incompressible torus. In the last case it is Haken, and Theorem 1.1 of Kapovich and Leeb (GAFA 8, 1998) applies. For finite summands let X_j be a point. Take a copy of X_j for each coset of G_j in the free product, and for every g join the points that belong to g in these copies by edges of length 1 to a new point. This space is CAT(0) and quasi-isometric to the free product. Use midpoints and A. ∎

## F: lattices

*Cocompact lattices* act on the symmetric space of G, which is CAT(0). Use midpoints.

*Rank at least 2, not cocompact.* Let k be the rank. The filling function of Γ for (k-1)-cycles grows at least like exp(cV^(1/(k-1))), so faster than every polynomial. For k >= 3 this is Theorem 1.3 of Leuzinger and Young (arXiv 1710.00732); for k = 2 they credit it to Leuzinger and Pittet, and for SL_n(Z) to Epstein and others (*Word Processing in Groups*). They state it for groups without centre and for Lipschitz cycles in a contractible space on which Γ acts cocompactly. By A we may divide by the centre and pass to a torsion-free subgroup of finite index. For k = 2 the Dehn function is exponential, against B. For k >= 3 take for the contractible space the universal cover of a finite simplicial classifying space; there every Lipschitz cycle of volume V is, up to a chain of volume at most CV, a simplicial cycle with at most CV cells. So by B+ the filling function would be polynomial.

*Rank 1, not cocompact.* Then G is locally isomorphic to SO(n,1), SU(n,1) with n >= 2, Sp(n,1) with n >= 2, or the group F_4^(-20). (SU(1,1), SL_2(C) and Sp(1,1) are locally isomorphic to SO(2,1), SO(3,1) and SO(4,1).) Take away from the symmetric space a Γ-invariant family of disjoint open horoballs, so that Γ acts cocompactly on the rest Y (with its path metric).

- For SO(n,1) the space Y is CAT(0) (Bridson and Haefliger, Chapter II.11). So Γ is democratic.
- In the other cases let P be the stabilizer of one of these horoballs B. P is virtually a lattice in the horospherical group, which is nilpotent and not abelian. So P is not democratic, by C. The nearest-point projection of the symmetric space to the closed horoball does not increase distances, because the space is CAT(0), and it maps Y to the boundary of B. Since P acts cocompactly on this boundary, two points of it at distance at most 1 in the symmetric space are at bounded distance along the boundary. So the projection of Y to the boundary of B is coarsely Lipschitz for the path metrics. And P with its word metric is quasi-isometric to the boundary of B with its path metric, and the inclusion of P in Γ is Lipschitz. So P is a coarse Lipschitz retract of Γ, and by A the group Γ is not democratic. ∎

**What was known.** For coarse medians the same line between SO(n,1) and the other groups of rank 1 was found by Kim (arXiv 2606.02284, Theorem 3.6), after Haettel (arXiv 1412.1714). There, however, lattices in simple groups of higher rank are excluded even if they are cocompact.

## What B+ also excludes

Groups that are finitely presented but not of type F_∞, for example Stallings' group and the kernels of maps F_2 x ... x F_2 -> Z that are not zero on at least three factors. They are subgroups of groups with excellent rules. Stallings' group has a quadratic Dehn function, so again areas alone do not see the reason.
