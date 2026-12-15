# Uniform two-sided free norm approximation with varying operator coefficients

**Yes.** In the signed-domain setting of `tree-free-audit.md`, for each fixed finite S ⊂ Λ = G * F_∞ the evaluations ρ_n fixing G and sending s_i to t_{i,n} satisfy

    (1−o_S(1)) ‖Σ b_k ⊗ λ_Λ(k)‖ ≤ ‖Σ b_k ⊗ λ_G(ρ_n(k))‖
                                 ≤ (1+o_S(1)) ‖Σ b_k ⊗ λ_Λ(k)‖.

Both errors are uniform over all Hilbert spaces K and all b_k ∈ B(K), varying freely with n. Thus on each such nonempty span the evaluations have cb norms and inverse cb norms tending to one. This also holds for the original inner fold G * G of `free-norm-selfless.md`. Neither implies exactness.

Induce from the **whole amplified Hilbert ultraproduct at a vertex**, not just its spatial subspace. Its potentially nonspatial part is needed. In the target tree orientation it can only occur at a stop, and the stop subspaces already carry the induced representation inside the target.

## General tree argument

Let a countable group Λ act on a countable tree without inversion, with finitely many vertex orbits having representatives v_j and stabilizers H_j, and **trivial edge stabilizers**. Let ρ_n:Λ→G_n be homomorphisms eventually separating each nonidentity element and injective on each H_j at each stage. Fix a free ultrafilter ω. Write

    H^s = ∏_ω (K_n ⊗ ℓ²Λ),              H^t = ∏_ω (K_n ⊗ ℓ²G_n),
    π_s = [1 ⊗ λ_Λ],                    π_t = [1 ⊗ λ_{G_n} ∘ ρ_n],
    B_k^a = [b_{k,n} ⊗ 1],              X_a = Σ_{k∈S} B_k^a π_a(k)   (a=s,t),

where the coefficient sequences are bounded. The norms of X_a are the corresponding ultralimits. Assume on H^t there are commuting projections P_e for oriented edges, covariant under π_t, commuting with the B_k^t, complementary on opposite orientations of each edge and pairwise orthogonal for edges leaving any one vertex. On H^s this always holds: at δ_h orient the tree toward h v_1, using the diagonal indicator projections, then take the ultraproduct.

For a=s,t denote by Y_{a,j} the same polynomial with representation λ_{Λ/H_j} ⊗ π_a and coefficients 1 ⊗ B_k^a. We prove

    ‖X_s‖ ≤ max_j ‖Y_{s,j}‖ = max_j ‖Y_{t,j}‖ ≤ ‖X_t‖,

and in fact all these comparisons are equalities.

### Upper by induction, on either space

On the joint spectrum of the projections every orientation has at most one outgoing edge per vertex. Follow it, staying put upon stopping. Starting at v let m_v(w) be the fraction of visits to w at times 0,…,N−1. These are bounded Borel functions (countable tree), used by spectral calculus. Their sum over w is 1 strongly, they commute with coefficients, and Ad π_a(k) transports both indices by k. For adjacent starts one path is the other shifted by one, so the ℓ¹ distance of the laws is ≤2/N. Thus V_v ξ = Σ_w δ_w ⊗ √m_v(w) ξ is isometric and ‖V_v−V_u‖² ≤ 2d(v,u)/N by the triangle inequality on laws and (√x−√y)²≤|x−y|. These maps intertwine coefficients, and (λ_vertices(k) ⊗ π_a(k)) V_v = V_{kv} π_a(k). Hence

    ‖X_a‖ ≤ max_j ‖Y_{a,j}‖ + Σ_k ‖B_k^a‖ √(2d(v,kv)/N).

Take N→∞. This use on the **source** bounds the full varying norm by vertex blocks, not by finite scalar compressions.

### The induced norms match

Choose representatives r_w for w∈Λ/H_j. Conjugate Y_{a,j} by the diagonal unitary with entries π_a(r_w)*. Each finite rectangular block has entries

    Σ_{k: kw=u} B_k^a π_a(r_u⁻¹ k r_w).

The arguments are in H_j. At each coordinate the restrictions on the group Hilbert spaces are nonzero amplifications of λ_{H_j}, by injectivity. Thus the norm of every such block agrees for s,t: take the ultralimit of coordinate block norms, valid because the row and column lists are finite. Taking the supremum over these lists proves equality for each j. This compares two ultraproduct representations of the **same** vertex algebra and avoids any assertion of spatiality for either.

### Reverse induction in the target

Write H=H^t, π=π_t and B_k=B_k^t. Fix v=v_j. Put

    R_v = Σ_{e leaving v} P_e   (strong sum),       T_v = 1−R_v.

These projections reduce the coefficients and π(H_j), and are covariant as v varies. For distinct v,w the stop projections T_v,T_w are orthogonal. Indeed in a joint orientation with stops at both ends of the path between them, the first edge points back and the last points forward, forcing two outgoing edges somewhere (or an immediate contradiction for one edge).

In the untwisted block description above, the fiber H splits as T_v H ⊕ R_v H, reducing every entry.

* **Stop.** The induced summand on ℓ²(Λ/H_j) ⊗ T_v H embeds isometrically in H by δ_w ⊗ ξ ↦ π(r_w) ξ. The ranges lie in the mutually orthogonal stops T_{r_w v}. The cocycle formula shows that this intertwines the polynomial with X_t. This part costs at most ‖X_t‖, even for vectors of unbounded coefficient Schmidt rank.
* **Outgoing.** Choose one edge per H_j-orbit among the edges leaving v. Let D be the orthogonal sum of their projection ranges. Trivial edge stabilizers and orthogonality identify R_v H with ℓ²H_j ⊗ D by δ_h ⊗ ξ ↦ π(h) ξ. The vertex action is λ_{H_j} ⊗ 1 and the coefficients are 1 ⊗ B_k|_D. Inducing gives exactly λ_Λ with those spatial coefficients, by δ_w ⊗ δ_h ↦ δ_{r_w h}. Its norm is at most the spatial norm with coefficients β_k=[b_{k,n}] acting on K_ω=∏_ω K_n: every matrix of the B_k has the same norm as the corresponding matrix of β_k by finite amplification and ultralimits, restriction to D is contractive, and one can test the spatial λ_Λ polynomial by finite group row and column lists.
* **Spatial part is present.** K_ω ⊗ ℓ²Λ embeds isometrically in H by [ξ_n] ⊗ δ_h ↦ [ξ_n ⊗ δ_{ρ_n(h)}]. This follows first for finite sums by eventual separation, then by completion. It intertwines the spatial polynomial with X_t. Thus the outgoing summand too costs at most ‖X_t‖.

This proves the last inequality. For the other direction ‖X_t‖ ≤ max_j ‖Y_{t,j}‖ was proved above, and ‖Y_{s,j}‖ ≤ ‖X_s‖ follows directly from the finite blocks: they are compressions of amplifications of the source coordinate polynomial by the regular coset decomposition, followed by ultralimits. Consequently ‖X_s‖=‖X_t‖. Normalize source norm to one, which bounds every coefficient by one by a matrix entry, and apply the argument on any purported bad subsequence. This gives uniform two-sided approximation.

## Applications

1. **Signed domains.** Use vertices Λ/G, edges indexed by (h,i) from hG to hs_iG as in `tree-free-audit.md`. Edge stabilizers are trivial. For X_i⁺=C_i, X_i⁻=t_i⁻¹(G∖C_i), the forward projection is Ad π_t(h)[1⊗1_{X_i⁺}], the reverse Ad π_t(hs_i)[1⊗1_{X_i⁻}]. Complementarity is exact and pairwise outgoing orthogonality follows from the indexed disjoint translates on exhausting tests. Eventual separation follows by the spare signed domain ping-pong argument in that note. Restricting to the first copy and its s_1-conjugate gives a uniform fold estimate as well.

2. **Original fold without changing witnesses.** For Λ=G₁*G₂ use the usual tree with vertices Λ/G_i and edge h connecting hG₁ to hG₂. Again edge stabilizers are trivial. At the fundamental edge choose outgoing projections from G₁ and G₂ respectively R₁ and 1−R₁=Q₁ in the notation of `free-norm-selfless.md`, then translate by π_t(h). Since Q₁≤1−Q₂=R₂, the required outgoing orthogonality follows from that for the R_i translates. Both restrictions are injective. For |G|>2 eventual separation is the cyclic reduction argument there. This also works for two different factors with those hypotheses and eventual separation.

## Why this does not give exactness

Take any countable nonexact group L (using the known existence theorem) and G=L*F_∞ on an infinite alphabet a_i. At stage n use generators from a tail disjoint from all F_n spellings, one different a_{m(n,i)} for each s_i. Signed domains are the reduced words beginning with that generator or its inverse, respectively; the complement identity holds and F_n-translates are disjoint by unique reduced spelling. In fact on any fixed finite S, eventually all the old letters of G occurring in S lie before that tail (choose its starting index tending to infinity). The evaluation then identifies the subgroup generated by L, those old generators and the free s_i with a subgroup of G. Its spatial norm at **every** matrix level is identical, even before passing to the limit. Yet C*_r(G) contains C*_r(L), so is not exact by inheritance to subalgebras. The same example gives the fold conclusion by restriction. For the original two-domain hypothesis itself take C to be words beginning with either sign of one unused generator a and t=a: then tD⊂C and the test translates of C are disjoint.

The uniform result compares two coordinate norms, **not** either norm to the minimal tensor norm after forming a coefficient ultraproduct. Already on support inside the initial G the comparison is tautological, while replacing its amplified ultraproduct by the spatial part would require independent justification. Nor is there a bounded evaluation on the entire reduced algebra at a single coordinate; the kernel obstruction in `tree-free-audit.md` remains. The proof uses complementarity, orthogonality and free edge actions; ordinary overlapping PHP data do not supply these projections by this argument.

### Why a finite scalar window argument would be too strong

For a nonexact countable group G, some finite S⊂G and ε>0 defeat *every* finite scalar row and column window: at some matrix level a polynomial on S normalized to norm one has compression norm <1−ε. Otherwise each group span would admit arbitrarily cb-isometric embeddings into matrices by literal compression (pad rectangular windows with zeros). This implies exactness by the standard local operator-space characterization of C*-exactness: every finite-dimensional subspace must admit matrix embeddings of cb distortion arbitrarily close to one. To pass from group spans to arbitrary finite-dimensional subspaces, approximate each element of a basis by a group polynomial so that the sum of approximation errors weighted by the norms of the dual basis functionals is <δ. The resulting map differs from inclusion by cb norm <δ, since scalar functionals have cb norm equal to norm, hence has distortion ≤(1+δ)/(1−δ). Compose with the group-span embeddings. In particular on increasing exhaustive windows one obtains a sequence of bad coefficients whose full amplified ultralimit has norm one but whose spatial polynomial with coefficient ultraproduct has norm ≤1−ε, by testing each fixed finite window. This explains precisely the need for the stop summand.

### Optional relaxation: amenable edge stabilizers

The outgoing step also works for amenable edge stabilizers. For each edge representative e at v, put L=Stab(e)≤H_j, D=P_e H. Its outgoing orbit summand is Ind_L^{H_j}(π|_L on D), with the restricted coefficients acting fiberwise, by the same coset formula. Inducing again to Λ yields Ind_L^Λ on D (use products of the two coset representative sets). In this latter representation embed each coset fiber δ_w⊗ξ into ℓ²Λ⊗D by

    |F|^(−1/2) Σ_{l∈F} δ_{r_w l} ⊗ π(l)⁻¹ ξ

for a finite nonempty Følner set F⊂L. These isometries intertwine coefficients exactly. For k acting on the fiber at w, the discrepancy from λ_Λ(k)⊗1 has squared norm on a unit vector equal to |cF △ F|/|F| with c=r_{kw}⁻¹ k r_w. Choose F for the finitely many cocycles encountered by S and a finite-support test vector. Density gives the spatial bound for each orbit, hence their direct sum. No relaxation of the complementarity requirement is used.
