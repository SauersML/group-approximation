# Referee check: no lamps needed

**Verdict: passes.** Every homomorphism from the register ascending HNN extension V of `register-dilution-non-mf.md` to a norm matrix corona unitary group factors through height V → ℤ. The base K is infinite simple. A Higman square gives an explicit finitely generated infinite group with only trivial such homomorphisms. This does **not** prove K itself non-MF: extending a model to the stable letter is essential.

## 1. Inputs

Use the finite symmetric S and one-layer all-zero α in the artifact. Fix m ≥ 1 such that D/√N < 1/20 for N = 2^(5m), where D² is the sum of squared generator word lengths after diagonal relocation. This choice precedes all matrix limits. Relocation shifts registers by m without control. For each fixed tail generator move its control if necessary by a swap; the discrepancy of actors fixes that new control and is supported on the first m+O(1) layers since simultaneous shifts preserve offsets. It costs O(m+1) transpositions, each at most a three-bit gate including control. Routing such gates costs O((m+1)²) by transfers and bottom swaps. Bounded-arity finite gates relocate at the latter cost as well. Generation using a restored arbitrary spare bit has no fixed-cube parity issue. Stabilizers of finitely many registers still surject onto the tail group by filling finite holes. That group ℤ⁵₀ ⋊ A₅ is perfect (all ordered basis differences agree in coinvariants and the triangle identity kills them).

The dilution estimate needed is that for any unitary π and cocycle z of K the distance of (z(β(s)))_s to closed coboundaries for π∘β, β=α^m, is ≤ (D/√N)(Σ_S ‖z(s)‖²)^(1/2). Indeed let R_i be the fixed projections for the N prefix copies. They commute with all images and one another by elementwise commutation of different copies. The component h_i of each restriction tuple perpendicular to coboundaries is fixed by the other images: acting adds a coboundary by the commuting cocycle identity and preserves the coboundary space. R_i kills that tuple by additivity (K has no real characters, also by §3) and kills its coboundaries. Thus h_i lies in P_i=(1−R_i)∏_{j≠i}R_j coordinatewise. Projecting the diagonal tuple by P_i gives the projected i-th tuple (put i last; R_j kills the j-th tuple). Its norm dominates ‖h_i‖. The P_i are orthogonal, the h_i have equal norms by conjugacy as maps up to unitary and coboundary, and the diagonal tuple has norm at most D times the generator tuple norm by telescoping. No attained minimum is needed.

## 2. Rank-normalized witness

Write t g t⁻¹ = α(g); injectivity embeds K by the ascending direct limit. Let b cycle three distinct **nonzero** five-bit bottom-layer patterns fixing all others, and a transpose two of the three. Then aba⁻¹=b⁻¹. The support of b misses the all-zero m-layer cylinder supporting β(K), so x=t^(−m) b t^m centralizes K. It is x which starts almost invariant, and b which must end almost invariant.

Suppose b survives. Choose unitary lifts u_n(g) by polar correction, restricting to a subsequence on which ‖u_n(b)−I‖_op stays bounded below. Since u_n(b)^3 → I in norm, round eigenvalues to nearest cube roots to obtain exact order-three B_n with ‖B_n−u_n(b)‖_op → 0. Use B_n as the lift of b. Write T_n=u_n(t), A_n=u_n(a), X_n=T_n^(−m) B_n T_n^m, d_n the size and k_n=rank(B_n−I)>0. On normalized Hilbert–Schmidt spaces set

    λ_n = ‖B_n−I‖₂ = √(3 k_n/d_n),    C_n = (X_n−I)/λ_n,
    π_n(g) = Ad(u_n(g)),    U_n = Ad(T_n^m).

C_n is unit. For s∈S, Ad(u_n(s))X_n−X_n has operator norm o(1) by fixed relations, and rank ≤ 2k_n by subtracting I in both terms. Thus ‖(π_n(s)−1)C_n‖₂ ≤ √(2/3) o(1). Likewise A_n B_n A_n*−B_n⁻¹ has op norm o(1) and rank ≤ 2k_n. Since |ζ−ζ⁻¹|=|ζ−1|=√3 on primitive cube roots,

    ‖(π_n(a)−1) U_n C_n‖₂ = ‖A_n B_n A_n*−B_n‖₂ / λ_n = 1 + o(1).

Use the rank estimate at **both** ends; do not replace X_n by an unrelated lift of x before dividing by λ_n. No lower bound on k_n/d_n is needed.

Conjugation defects in 2→2 norm are at most twice the corresponding op defects, uniformly on the entire HS unit sphere. Choose r_n ↓ 0 slowly so all fixed multiplication and intertwining defects are o(r_n) and √E_n(C_n)=o(r_n), where E_n(v)=Σ_S ‖(π_n(s)−1)v‖₂². This is a countable diagonal choice. Let Q_n project to the spectral space F_n of this quadratic form for eigenvalues ≤ r_n². Then ‖(1−Q_n)y‖ ≤ √E_n(y)/r_n and C_n is o(1)-close to F_n.

If ‖(1−Q_n) U_n* Q_n‖ > 1/10 on a subsequence, take violating unit v_n in F_n. In a free Hilbert ultraproduct there the vectors [(π_n(g)−1)v_n/r_n] for g∈K are bounded by telescoping and form a cocycle of energy ≤ 1, by the o(r_n) defects. Dilution gives a bounded representative w_n correcting its β-tuple to norm < 1/12. From π_n(s) U_n* = U_n* π_n(β(s)) + o(r_n) in 2→2 norm we obtain

    lim_ω √E_n(U_n*(v_n+r_n w_n))/r_n < 1/12.

The correction changes the vector by o(1), contradicting the leakage lower bound. The identical bound ≤ 1/10 holds eventually for forward leakage since the square compression L=Q_n U_n restricted to F_n has the same singular values as its adjoint (squared leakages I−L*L and I−LL*). Hence U_n C_n lies within 1/10+o(1) of F_n. On F_n displacement by a is at most |a|_S r_n+o(r_n) on the unit ball by telescoping. Total displacement is ≤ 1/5+o(1), contradicting 1+o(1). Thus b is killed. Norm ultraproducts on ℕ give the same conclusion by countable subsequence extraction.

## 3. Normal generation and simplicity

Let F be the finite gate group. On any increasing exhaustion by finite register sets it is the union of symmetric groups on patterns, embedded diagonally by repetition on extra bits. Any nonidentity f∈F normally generates F **inside F**: at every sufficiently large stage f is nontrivial and even (at least one extra bit), so its normal closure contains the alternating group by simplicity in degree ≥5. Every finite gate becomes even at a later stage. This is normal generation, not literal conjugacy of arbitrary gates to b.

If a quotient of K kills F, fix a nonempty control set E. For h fixing E pointwise, the copies of h conditioned on individual patterns of E coincide in the quotient by conjugation by gates on E. Copies for distinct patterns commute elementwise across images, so the common image is abelian. It factors through the tail group, since controlled finitary permutations are finite gates. Perfection kills it. For unconditional h choose one bit p and a lift h′ of its tail fixing p. Then h′ is the product of its two controlled versions and h differs by a finite permutation. This kills every generator.

Finally every nonidentity normal subgroup M of K meets F nontrivially. K acts faithfully by homeomorphisms on the binary product. For 1≠g∈M choose a basic clopen cylinder O disjoint from gO by separating a moved point from its image and shrinking. Choose noncommuting gates u,v supported inside O (condition on O and act on two fresh bits). With [p,q]=pqp⁻¹q⁻¹, the conjugate gug⁻¹ is supported in gO, so

    [[g,u],v] = [u⁻¹,v] ∈ M ∩ F,   [u⁻¹,v] ≠ 1.

Thus M=K. In particular K is infinite simple; no normality of F in K was assumed. Inside V the normal closure of K is the ascending union of t^(−j) K t^j for j≥0, precisely the height kernel, itself simple by increasing union. All norm-corona maps factor through height, and this kernel is exactly their common kernel since ℤ has a faithful scalar unitary character.

## 4. Killing height: Higman square

Let k∈K be an unconditional elementary transfer, infinite order by its nonzero translation tail. In V the cyclic groups ⟨k⟩ and ⟨t⟩ intersect trivially by height. Take four copies V_i (indices mod 4) and impose t_i=k_{i+1} for all i. This means the quotient of their free product by those relations, **not** a graph-of-groups fundamental group retaining an extra loop letter.

Form P = V₀ *_{t₀=k₁} V₁ and R = V₂ *_{t₂=k₃} V₃ by infinite cyclic amalgamation. In P, ⟨k₀,t₁⟩ is free of rank two: every alternating word of nonzero powers is reduced because no such power lies in the amalgamating subgroup. Likewise ⟨k₂,t₃⟩ in R. Amalgamate these free groups via k₀ ↔ t₃ and t₁ ↔ k₂. The result has exactly the stated presentation and amalgam normal form embeds all four factors. It is infinite and finitely generated. Every norm-corona map kills each K_i by restriction to V_i, hence kills t_i=k_{i+1} and thus the whole group. No finite presentation or simplicity of the square itself is claimed.

Any nontrivial quotient inherits this conclusion by precomposition. Finite generation ensures a maximal proper normal subgroup by Zorn (a chain union containing a finite generating set already contains it at one stage). The resulting nontrivial simple quotient is infinite since finite groups have faithful unitary regular representations. This quotient choice is nonexplicit. In fact every nontrivial quotient embeds all K_i: killing one kills the previous t, which forces the previous K to vanish since its α is not identity and it is simple; iterate around the cycle.
