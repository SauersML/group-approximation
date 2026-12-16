---
rg: 2
id: all-euclidean-building-groups-are-monotileable-proof
kind: route
title: Split off the flat factor, and use covolumes and translation lengths on it in place of finite stabilizers
target: all-euclidean-building-groups-are-monotileable
requires: [ping-pong-tile-lemma, euclidean-building-lattices-are-monotileable]
---
We write [T] for the proof `euclidean-building-lattices-are-monotileable-proof`, which treats thick buildings. Its Sections 1, 2 and 3 are about a locally finite thick Euclidean building Δ and single type-preserving automorphisms of Δ. No group and no finiteness of stabilizers enters there. They rest on the facts about buildings listed in Section 0 of [T], which we use as well. We use them for the building Y below. We also use Chou's facts: extensions of monotileable groups by monotileable groups are monotileable, and residually finite groups are monotileable.

## 1. Splitting

A proper and cocompact action by isometries exists only on a locally compact space, so X is locally finite.

**The decomposition.** By Kleiner and Leeb (*Rigidity of quasi-isometries for symmetric spaces and Euclidean buildings*, Publ. Math. IHÉS 86, 1997, Proposition 4.9.2) X is a product of finitely many Euclidean buildings X_i, each of which is either thick and irreducible, or 1-dimensional, that is, a tree without leaves. The affine Weyl group of the new structure is a reflection subgroup of the old one, so it is discrete. If a thick irreducible factor is not 1-dimensional, then it is either a metric cone, with an affine Weyl group that fixes a point, or its affine Weyl group is cocompact.

Collect the lines among the factors into one factor ℝᵏ, and let Y be the product of the other factors. So X = ℝᵏ × Y, and no factor of Y is a line. By the uniqueness of the decomposition of a geodesic space of finite dimension into a Euclidean space and irreducible factors that are not lines (Foertsch and Lytchak, [arXiv math/0605419](https://arxiv.org/abs/math/0605419), Corollary 1.3) every isometry g of X has the form (α(g), β(g)) with α(g) an isometry of ℝᵏ and β(g) an isometry of Y that permutes the factors of Y. (A thick irreducible Euclidean building and a tree with a branch point do not split as metric spaces: if they did, the boundary would be a join, every wall at which the building branches would contain one of the two parts of the join, and the Weyl group would be reducible.)

*No factor of Y is a cone, and in every tree factor each point is at bounded distance from a branch point.* A subgroup of finite index of G preserves every factor and acts cocompactly on it. A cone as above has exactly one point that lies on all walls at which it branches, because its Weyl group is irreducible. Isometries preserve these walls, so they fix this point, and the action would not be cocompact, since the factor is unbounded. In a tree factor the set of branch points is not empty and is preserved by isometries.

*Y is a locally finite thick Euclidean building, and isometries of Y are automorphisms.* For the factors that are not trees this comes from the proof of the proposition: the walls of the new structure are the walls at which the factor branches, that is, the boundaries of half apartments of the form A ∩ A'. Isometries map apartments to apartments, since the apartments are the flats of maximal dimension (Kleiner and Leeb, Corollary 4.6.2). So they preserve these walls. For a tree factor take the branch points as vertices. They form a discrete set, all vertices have valence at least 3, and all edges are finite by the preceding paragraph. We may change the lengths of the edges to 1; isometries of the old tree are automorphisms of the new one. The change of lengths is a homeomorphism that commutes with the action, so the action stays proper and cocompact.

So G acts on ℝᵏ by isometries through α and on Y by automorphisms through β, and the action on ℝᵏ × Y is proper and cocompact. Passing to a normal subgroup of finite index we may assume that all β(g) preserve the types of Y, and so also its factors. If Y is a point, then G is an extension of a crystallographic group by a finite group, hence monotileable. So let Y have dimension at least 1.

**Stabilizers.** For a vertex or chamber D of Y let G_D be its stabilizer in G. *G_D acts on ℝᵏ properly and cocompactly.* It is proper, since the action of G_D on ℝᵏ × {x} is proper for a point x of D fixed by G_D. Let B ⊂ X be compact with GB = X. Only finitely many translates of D, say g_1D, …, g_rD, meet the projection of B to Y. For p in ℝᵏ there is g with g(p, x) in B, so gD = g_jD for some j, and g_j⁻¹g is in G_D and moves p into the projection of the compact set g_1⁻¹B ∪ … ∪ g_r⁻¹B to ℝᵏ.

Let K be the kernel of β. It is contained in every G_D, so it acts properly on ℝᵏ. Hence it is an extension of a discrete group of isometries of ℝᵏ, which is finitely generated and virtually abelian, by a finite group. So K is monotileable. It remains to show that Γ = β(G) ≅ G/K is monotileable. Γ acts faithfully on Y.

## 2. Strongly regular elements with prescribed ends

Let Ch be the compact space of chambers at infinity of Y (it is called Y in [T]). *The pairs (γ⁺, γ⁻), for γ in Γ strongly regular, are dense in the set of opposite pairs in Ch × Ch.*

The proof is Section 4 of [T], with one change: the stationary measure. For a subgroup H of finite index in some G_D let

c(H) = vol(ℝᵏ/α(H)) / |H ∩ ker α|.

Here vol(ℝᵏ/α(H)) is the volume of a fundamental domain. This is a positive finite number, since H acts properly and cocompactly on ℝᵏ. We have c(gHg⁻¹) = c(H) for g in G, because α(g) is an isometry, and c(H') = [H : H'] c(H) if H' has finite index in H. (For k = 0 this is c(H) = 1/|H|.) The set Z of G-orbits of pairs (D, i), with D a chamber of Y and i in ℤ/l, is finite. Give the orbit of (D, i) the mass c(G_D).

*This measure is stationary* for the walk of [T], which goes from (D, i) to (D', i + 1) with D' uniformly chosen among the q chambers different from D in the panel of D of type s_{i+1}. Let y be the orbit of (D', i + 1), and let P be the panel of D' of type s_{i+1}, with q + 1 chambers. All groups G_D ∩ G_{D''} below have finite index in G_D, since Y is locally finite. The chambers D'' of the orbit of D' that can be reached from D in one step fall into orbits of G_D. The orbit of D'' has [G_D : G_D ∩ G_{D''}] elements and contributes c(G_D)[G_D : G_D ∩ G_{D''}]/q = c(G_D ∩ G_{D''})/q to the mass that arrives at y. So this mass is the sum of c(G_D ∩ G_{D''})/q over the G-orbits of pairs (D, D'') of different chambers in a common panel of type s_{i+1} with D'' in the orbit of D'. Each of these orbits contains a pair (D, D') with D ≠ D' in P, and D is unique up to G_{D'}. As c(G_D ∩ G_{D'}) = c(G_{D'})[G_{D'} : G_D ∩ G_{D'}], each G_{D'}-orbit on P \ {D'} contributes c(G_{D'})/q times its number of elements. The sum is c(G_{D'}).

So all states of the finite Markov chain are recurrent, which gives statement (R) of [T] for the group G acting on Y. The remaining parts of Section 4 of [T], "Closing up" and "Density", use only (R) and that the group acts by type-preserving automorphisms.

(If G acts on X by automorphisms of the original building, this section also follows from Ballmann and Brin, *Orbihedra of nonpositive curvature*, Theorem 8.9, where thickness is not assumed.)

## 3. Generic chambers are moved by every nontrivial element

*For γ ≠ 1 in Γ the closed set of fixed points of γ in Ch has empty interior.*

Let g in G be such that β(g) is trivial on a nonempty open set O ⊂ Ch. We show that g is in K. By Section 2 there is a in G such that β(a) is strongly regular with β(a)⁻ in O. Put g_n = aⁿga⁻ⁿ. If ξ in Ch is opposite to β(a)⁺, then β(a)⁻ⁿξ lies in O for large n, so β(g_n)ξ = ξ for all large n. The set of these ξ is open and dense. By Section 3 of [T], for every special vertex w of Y there are nonempty open sets Ω_0, …, Ω_N in Ch such that a type-preserving automorphism that fixes a chamber in each Ω_i fixes w. Each Ω_i contains some ξ of the open dense set just described, so β(g_n) fixes a chamber in each Ω_i for large n. Hence

(1) for every finite set E of special vertices of Y, β(g_n) fixes every element of E, for all large n.

Fix a special vertex v. For m ≥ 0 let E_m be the finite set of special vertices at distance at most m from v, and let N_m be the set of h in G_v such that β(h) fixes every element of E_m. Since G_v preserves E_m, N_m is a normal subgroup of G_v. The groups N_m decrease, and their intersection is K: a type-preserving automorphism that fixes all special vertices is trivial, since every apartment is the convex hull of its special vertices.

For h in G let |h| be the minimum of the distances from p to α(h)p, for p in ℝᵏ; every isometry of ℝᵏ attains this minimum. Then |aha⁻¹| = |h|. So |g_n| = |g| =: s for all n. *The elements h of G_v with |h| = s form finitely many conjugacy classes of G_v.* Let B_0 ⊂ ℝᵏ be compact with G_vB_0 = ℝᵏ. After conjugation in G_v the minimum for h is attained at a point of B_0. So α(h)B_0 meets the closed s-neighbourhood of B_0, and since G_v acts properly on ℝᵏ there are finitely many such h.

Let 𝒞 be one of these classes. As N_m is normal in G_v, either 𝒞 ⊂ N_m or 𝒞 ∩ N_m = ∅. If 𝒞 ⊂ N_m for all m, then 𝒞 ⊂ K. So there is m such that every h in N_m with |h| = s lies in K. By (1) g_n is in N_m for large n. So g_n is in K, and since K is normal in G, g is in K.

## 4. The tile

Section 6 of [T] shows: if a group Γ of type-preserving automorphisms of a locally finite thick Euclidean building has the properties proved in our Sections 2 and 3, then every finite subset of Γ lies in a finite tile. Indeed, that section uses only the facts of Section 0 and Sections 1 and 2 of [T], the density of the pairs (γ⁺, γ⁻), the fact that every nontrivial element moves generic chambers, and `ping-pong-tile-lemma`. Stabilizers do not occur in it.

So Γ is monotileable, and G, an extension of Γ by K, is monotileable. ∎
