---
rg: 2
id: almost-malnormal-amalgams-suspend-bounded-classes-proof
kind: route
title: Add copies of the cocycle over the edges at a vertex and spread the coboundary over the tree
target: almost-malnormal-amalgams-suspend-bounded-classes
requires: []
---
All cochains are homogeneous and real. For a group H and a set Z with an action of H, a *cochain of degree n on Z* is a function Zⁿ⁺¹ → ℝ, and (δφ)(z_0, …, z_{n+1}) = Σ_j (−1)ʲ φ(…, ẑ_j, …). If H acts freely on Z, then the H-invariant (bounded) cochains on Z compute the (bounded) cohomology of H. Alternation does not increase the norm and does not change the class, so we may use alternating cochains.

**The tree.** D acts on 𝒯 without inversions, with one orbit of edges. So every edge f = de has a well-defined *front* dv; it does not depend on d, since G fixes v. Its other endpoint is its *back*. For a vertex w let E_w be the set of all edges at w, and let St_w = {d ∈ D : w ∈ de}. The stabilizer of w acts freely on St_w. For a vertex w and an edge f let p_w(f) ∈ E_w be the first edge on the way from w to f; it is f itself if f contains w.

## 1. Suspension

Let a be a bounded alternating G-invariant cocycle of degree i ≥ 1 on G.

**Step 1: positions of the other edges.** Let X_e be the disjoint union of G and E_v ∖ {e}, with the left action of G. *There is a bounded alternating G-invariant cocycle α of degree i on X_e with α = a on G and ‖α‖_∞ ≤ ‖a‖_∞.*

Proof. For every ξ in X_e we choose a mean m_ξ on ℓ^∞(G) such that m_{gξ} = g·m_ξ for all g in G. For ξ in G let m_ξ be the point mass at ξ. In every orbit in E_v ∖ {e} choose a point f. Its stabilizer K = G ∩ Stab(f) is amenable by (A). So there is a left-invariant mean on ℓ^∞(K), and F ↦ mean(F|_K) is a K-invariant mean m_f on ℓ^∞(G). Then m_{gf} = g·m_f is well defined. Put

α′(ξ_0, …, ξ_i) = m_{ξ_0}(x_0 ↦ m_{ξ_1}(x_1 ↦ … m_{ξ_i}(x_i ↦ a(x_0, …, x_i)) … )).

This is G-invariant, bounded by ‖a‖_∞, and equal to a on G. A mean of a constant is the constant. So in (δα′)(ξ_0, …, ξ_{i+1}) we can take in every term the means over all i + 2 variables, in the same order, and get the iterated mean of δa = 0. Let α be the alternation of α′. ∎

**Step 2: a copy for every edge.** Let f = de be an edge with front w = dv. Let X_f be the disjoint union of {x ∈ D : xe = f} and E_w ∖ {f}. Multiplication by d is a bijection X_e → X_f. Let α_f(dξ_0, …, dξ_i) = α(ξ_0, …, ξ_i). This does not depend on d, since α is G-invariant. So α_{xf}(xξ_0, …) = α_f(ξ_0, …) for all x in D.

**Step 3: the cochains P_w.** Let w be in the orbit Dv. For x_0, …, x_i in St_w put

P_w(x_0, …, x_i) = Σ_f α_f(q_f(x_0), …, q_f(x_i)),

where f runs over the different edges among x_0e, …, x_ie that have front w, and q_f(x) = x if xe = f, and q_f(x) = xe in E_w ∖ {f} otherwise. For a vertex w outside Dv put P_w = 0. Then P_w is alternating, ‖P_w‖_∞ ≤ (i + 1)‖a‖_∞, and P_{xw}(xx_0, …) = P_w(x_0, …) for all x in D. Moreover:

- (P1) if x_0, …, x_i are in G, then P_v(x_0, …, x_i) = a(x_0, …, x_i): only f = e occurs;
- (P2) if x_0, …, x_i are in G and w is the back of e, then P_w(x_0, …, x_i) = 0: all x_je are equal to e, and w is not the front of e.

*The cochain δP_w depends only on the edges.* Let w be in Dv and x_0, …, x_{i+1} in St_w. Let F be the set of the edges x_je with front w. For every f in F we have δ(α_f ∘ q_f) = 0. We add this up over F. The terms that do not occur in (δP_w)(x_0, …, x_{i+1}) are those in which x_j is omitted and f = x_je is different from all other edges x_ke. So

(1) (δP_w)(x_0, …, x_{i+1}) = −Σ_j (−1)ʲ α_{x_je}(x_0e, …, x̂_je, …, x_{i+1}e),

where j runs over the indices for which x_je has front w and is different from all x_ke, k ≠ j. The right side depends only on the edges. So δP_w(x_0, …) = c_w(x_0e, …, x_{i+1}e) for a function c_w of i + 2 edges in E_w. (Every edge at w is xe for some x in St_w.) It is alternating, since δP_w is. So it vanishes if two of the edges are equal. It is bounded by (i + 2)‖a‖_∞, it satisfies δc_w = 0 because δδP_w = 0, and c_{xw}(xf_0, …) = c_w(f_0, …). For w outside Dv put c_w = 0.

**Step 4: the cocycle ω.** For x_0, …, x_{i+1} in D let

ω(x_0, …, x_{i+1}) = Σ_w c_w(p_w(x_0e), …, p_w(x_{i+1}e)), the sum over all vertices w.

*At most one term is not zero.* Suppose that the edges p_w(x_je) are pairwise different, and that the same holds at another vertex w′. Let g be the first edge from w to w′. At most one j has p_w(x_je) = g. For the others, at least i + 1 ≥ 2 indices, the way from w′ to x_je passes through w. So p_{w′}(x_je) is the first edge from w′ to w for at least two indices, a contradiction.

So ω is well defined, D-invariant, alternating, bounded by (i + 2)‖a‖_∞, and δω = 0.

*On St_u, for any vertex u, we have ω = δP_u.* Let all x_je contain u. The term for w = u is c_u(x_0e, …, x_{i+1}e) = δP_u(x_0, …, x_{i+1}). For w ≠ u all the edges p_w(x_je) are equal to the first edge from w to u; this is also true if x_je contains w, for then x_je joins w to u. So the term for w is zero.

**Step 5: ω represents ±∂[a].** The tree gives an exact sequence of D-modules 0 → ℝ → Fun(V) → Fun(E) → 0, where V and E are the sets of vertices and edges, the first map is the inclusion of the constants, and the second is h ↦ (f ↦ h(back of f) − h(front of f)). Its long exact sequence, with Shapiro's lemma, is the Mayer–Vietoris sequence, and ∂ : Hⁱ(G) = Hⁱ(D; Fun(E)) → Hⁱ⁺¹(D) is its connecting map. To compute it we want cochains Ψ_w of degree i on D, one for every vertex, with Ψ_{xw}(xx_0, …) = Ψ_w(x_0, …) and δΨ_w = ω. Then [ω] = ±∂[b], where b is the restriction of Ψ_{back of e} − Ψ_{front of e} to G.

Choose maps r_w : D → St_w with r_w = id on St_w and r_{xw}(xy) = x r_w(y). This is possible, since the stabilizer of w acts freely on D. Let

h_w(x_0, …, x_i) = Σ_k (−1)ᵏ ω(x_0, …, x_k, r_w(x_k), …, r_w(x_i)).

This is the usual homotopy: δh_w = ±(ω − ω∘r_w), with one sign for all w. If all x_j are in St_w, then h_w = 0, since x_k = r_w(x_k) and ω is alternating. By Step 4 ω∘r_w = δ(P_w∘r_w). So Ψ_w = P_w∘r_w ± h_w is as wanted. The elements of G lie in St_w for both endpoints w of e. So on G we have Ψ_w = P_w there, and by (P1) and (P2) b = −a. Hence [ω] = ±∂[a]. ∎

**Norms.** Every class in Bⁱ(G) has alternating bounded cocycles a with ‖a‖_∞ as close as we like to its seminorm, and ‖ω‖_∞ ≤ (i + 2)‖a‖_∞. So ‖∂a‖_∞ ≤ (i + 2)‖a‖_∞. For x in H_{i+1}(D), by duality, ‖∂_*x‖_1 is the supremum of |⟨a, ∂_*x⟩| over the classes a in Bⁱ(G) with ‖a‖_∞ ≤ 1. (This is the Hahn–Banach duality between the two seminorms.) The two connecting maps are adjoint up to sign, so |⟨a, ∂_*x⟩| = |⟨∂a, x⟩| ≤ (i + 2)‖x‖_1.

**Both endpoints.** Suppose that (A) holds at both endpoints of e. Do Steps 1 to 3 twice: once as above, which gives cochains P⁺_w, and once with front and back exchanged, which gives cochains P⁻_w, where the sum is over the edges f among the x_je that have back w. For every vertex w put P_w = (P⁺_w − P⁻_w)/2. Then P_w is equal to a/2 on G if w is the front of e, and to −a/2 if w is the back of e. So again P_{back of e} − P_{front of e} = −a on G. Formula (1) holds for P⁺_w and, with "back" instead of "front", for P⁻_w. An edge at w has either front w or back w, not both. So for every j at most one of the two formulas has a term, and δP_w = c_w(x_0e, …, x_{i+1}e) with |c_w| ≤ ((i + 2)/2)‖a‖_∞. Steps 4 and 5 do not change. This gives part 1 with (i + 2)/2. ∎

## 2. All bounded classes

Let ω be a bounded D-invariant cocycle of degree i + 1 on D. Let w be one of the finitely many representatives of the orbits of vertices. Since the bounded cohomology of Stab(w) is zero in degree i + 1, there is a bounded Stab(w)-invariant cochain Ψ_w on D with δΨ_w = ω. We extend this by Ψ_{xw}(xx_0, …) = Ψ_w(x_0, …) to all vertices. As in Step 5, [ω] = ±∂[b] with b = (Ψ_{back of e} − Ψ_{front of e})|_G, and b is bounded. Here (A) is not used. ∎

## 3. Hypersurfaces

N has a neighbourhood N × (−1, 1) in M, since both are smooth and oriented. The lifts of N to the universal cover of M are the edges of the dual tree, and the components of the complement are its vertices. Since N is connected and π_1-injective, this is the Bass–Serre tree of a splitting of D = π_1(M) with one edge group G = π_1(N). There are no inversions, because N is two-sided.

Let i = d − 1. Let μ in H_d(D) be the image of the fundamental class of M, and ν in H_{d−1}(G) the image of the fundamental class of N. By Gromov's mapping theorem ‖M‖ = ‖μ‖_1 and ‖N‖ = ‖ν‖_1. The classifying map of M to the graph of spaces for D can be chosen such that the preimage of the middle level BG × {1/2} is N and the map is the classifying map on N. So by naturality ∂_*μ = ±ν. By part 1 ‖N‖ = ‖∂_*μ‖_1 ≤ (d + 1)‖μ‖_1 = (d + 1)‖M‖, and with (d + 1)/2 if (A) holds at both endpoints.

*Hyperbolic manifolds.* Here is a direct check of (A) for the simplest case. Let M be closed hyperbolic of dimension d and N totally geodesic and embedded. Then N is π_1-injective, and its lifts to hyperbolic space are hyperplanes. Two different lifts have a distance at least twice the width of an embedded tubular neighbourhood of N. So they have a unique common perpendicular segment. A group element that preserves both lifts preserves this segment. So G ∩ Stab(f) is finite for every edge f ≠ e, and (A) holds at both endpoints. ∎

## 4. Products

For M = N × S¹ the simplicial volume is zero: M is a double cover of itself, and the simplicial volume is multiplicative under finite covers, so ‖M‖ = 2‖M‖. For N a closed oriented hyperbolic manifold of dimension at least 2 we have ‖N‖ > 0. Here D = G × ℤ is an HNN extension, all edge stabilizers are equal to G, and (A) fails. ∎
