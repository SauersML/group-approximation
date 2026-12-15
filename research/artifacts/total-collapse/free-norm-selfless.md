# Direct reduced free product norm bound: even two Powers domains suffice

**Yes, complete selflessness, with an inner-conjugate second copy.** No PHP theorem, rapid decay, or tensor exactness is needed. In fact the ordinary two-translate Powers partition for each prescribed finite set suffices. The disjointness must be requested for **differences of letters** too. The partition from `tri-powers-judge.md` and `strong-powers-audit.md` supplies this in every intermediate group in `cstar-tri.md`, with conjugators in the elementary subgroup. Research proof, no novelty claim.

## Statement

Suppose that for each finite symmetric P in G minus the identity there is a partition G=C ⊔ D and an element t of G with

    p C ∩ C = ∅   (p in P),       D ∩ tD = ∅.                       (1)

If given disjoint translates t₁D, t₂D take t=t₁⁻¹t₂. For countable G with |G|>2 let A=C*_r(G) and B=C*_r(G₁ * G₂)=(A,τ)*(A,τ), with τ the canonical trace. There is a sequence t_n such that evaluation of the two factors at id and Ad(t_n), **on the group algebra**, induces a trace-preserving splitting embedding B → A^ω diagonal on G₁. For every C*-algebra E, the same sequence induces an isometric homomorphism

    E ⊗min B → (E ⊗min A)^ω.

This is the complete existential requirement for the first-factor inclusion, hence complete selflessness (definition in Ozawa, *Proximality and selflessness for group C*-algebras*, §6; local text lines 460–475, 502–505). The argument gives ordinary limits of norms, not just ultralimits. It does not assume any equivalence involving a free Haar unitary. For arbitrary cardinality replace the sequence by the finite-subset net and take an ultrafilter containing tails.

## The finite bound

Write Γ=G₁ * G₂. Fix finite symmetric F ⊂ G containing 1 and choose (1) for P=F⁻¹F minus 1. Set t₁=1, t₂=t; let π:Γ→G send g in G_i to t_i g t_i⁻¹. Let H=ℓ²G, Q_i the projection onto ℓ²(t_iD), R_i=1−Q_i, and U_i(g)=λ_G(t_i g t_i⁻¹). Then

* Q₁ Q₂=0;
* for g in F minus 1, U_i(g) sends R_i H into Q_i H;
* for fixed i those ranges for different g are orthogonal, since gC and hC are disjoint for g≠h in F.

Represent E faithfully on K. If x=Σ_w x_w⊗λ_Γ(w), x_w in E, has reduced words of syllable length at most d with letters in F minus 1, put x^π=Σ_w x_w⊗λ_G(πw). Then

    ‖x^π‖ ≤ (1 + 3d² + 5d) ‖x‖.                                     (2)

There is no dependence on F, on the number of terms, or on E. All norms on group-algebra polynomials are spatial reduced norms.

### Proof of (2)

For a nontrivial syllable from G_i in the allowed set write

    U_i(g) = L_i(g) + L_i(g⁻¹)* + N_i(g),
    L_i(g) = U_i(g) R_i = Q_i U_i(g) R_i,   N_i(g)=Q_i U_i(g) Q_i.

These are respectively creation, annihilation and within-domain terms. The missing fourth corner R_i U_i(g) R_i vanishes. On multiplying along a reduced word, any adjacent pair with the left factor annihilation or within-domain and the right factor creation or within-domain vanishes by Q_i Q_j=0 for i≠j. Thus only a prefix of creations, an optional single within-domain letter, then a suffix of annihilations can survive. For a word u write L(u) for the product of creations (L(1)=1); the all-annihilation product for v is L(v⁻¹)*. For words of a fixed sequence of factor labels, the row [L(u)]_u is contractive: ranges are orthogonal by the first differing syllable. Explicitly after the first letter the rest lands in Q_j H ⊂ R_i H, where L_i(g) is isometric, so a common prefix preserves orthogonality. This also applies to the inverted suffixes.

Fix a length k≥1 and a starting label, thus fixing the entire alternating label pattern. Sum over all F-words of this pattern, taking absent coefficients as zero. In each of the k+1 cuts without a within-domain letter the sum is

    Σ_{u,v} x_{uv} ⊗ L(u)L(v⁻¹)*,

where the lengths and labels before and after the cut are fixed. Sandwiching the matrix [x_{uv}⊗1_H] between the two contractive rows (the right one adjointed) shows this has norm ≤‖x‖: [x_{uv}] is the literal rectangular compression of x to rows u, columns v⁻¹ in ℓ²Γ. This is a compression of the **whole** x; no bound on a homogeneous projection is needed.

For each of the k cuts with within-domain letter in factor G_i, write the words u g v. The same rows and a Q_i compression bound the sum by the norm of

    [ Σ_{g∈G_i, g≠1} x_{ugv} ⊗ U_i(g) ]_{u,v}.                      (3)

Here g outside F has zero coefficient, since the concatenation with g≠1 is reduced. The matrix with g=1 included and U_i replaced by λ_{G_i} is again a compression of x, now to rows u a and columns v⁻¹ b for a,b in G_i: its entries are x_{u a b⁻¹ v}. The row indexing is injective because u is empty or ends in the other factor; similarly v is empty or begins in the other factor for the column indexing. The term g=1 has norm at most ‖x‖ separately, by the previous rectangular compression to u and v⁻¹, **even when uv reduces**. Subtract it. Since U_i is unitarily equivalent to the regular representation of G_i, (3) has norm ≤2‖x‖. This subtraction is essential: forgetting it would quietly introduce other lengths into the calculation.

The total over both starting labels at length k costs ≤2(3k+1)‖x‖. Add the identity coefficient and sum k=1,…,d to get (2).

## Passing to the limit

Take an increasing exhaustive sequence F_n as above and choose t_n accordingly. For fixed x of length ≤d and each integer m≥1, the finitely many reduced syllables of (x* x)^m eventually belong to F_n. Use (2) on that polynomial, of length ≤2dm. Algebraic evaluation is multiplicative, so

    limsup_n ‖x^{π_n}‖ ≤ (1 + 3(2dm)² + 5(2dm))^(1/(2m)) ‖x‖.

Let m→∞. This gives the missing norm **upper** bound, for every spatial coefficient algebra with the same witnesses. For a fixed finite word support the threshold n for each m can even be taken uniformly in the coefficient algebra and coefficients: exhaust the syllables of all products of 2m support words and inverses.

For trace preservation every fixed nontrivial reduced word eventually has nontrivial image. For the concrete groups this also follows directly from strong alternation. To see it just from (1), cyclically reduce first. A single syllable is mapped injectively. For cyclically reduced even length, take F_n containing the syllables and an additional nontrivial choice different from the first syllable in that first factor. C and D are nonempty by (1) for nonempty P. The word sends the set t_i D of its first label into t_i g C where g is its first letter, a **proper** subset of t_i D by disjointness from the translate of C by the additional choice (then by t_i). The assumption |G|>2 matters: (1) alone holds for C₂ with singleton C,D, but both copies coincide under these conjugations and selflessness is false (the algebra is abelian while its reduced free square is not). No finite G of order >2 satisfies (1), since for P=G minus 1 one has |C|≤1 and |D|≤|G|/2. The norm upper bound (2) itself needs no size qualification.

For completeness the lower bound with E-coefficients follows by finite rectangular compressions: fix finite row and column sets in Γ, and the support of x. Eventually the images of rows are distinct, the images of columns are distinct, and the equalities π_n(w)=π_n(a)π_n(b)⁻¹ for a row a, column b and support word w hold exactly when w=ab⁻¹. Thus the chosen compression of x occurs in x^{π_n}. Taking the supremum over compressions gives liminf_n ‖x^{π_n}‖≥‖x‖. Extend by density to get the asserted embeddings. For E=ℂ the trace statement follows on group words and then by continuity. For general E the induced map agrees with tensoring that splitting algebraically and passing to the common ultrapower by continuity on elementary tensors. No exactness of E enters.

## Scope and obstacles

* Use (1) on the ambient GL over the binary crossed product of an aperiodic minimal Cantor system, rank ≥2. The cited shear construction gives t in EL. Consequently even **any intermediate unital C*-algebra** A₀ between C*_r(EL) and C*_r(GL) is completely selfless with restricted trace. Indeed its reduced free product with itself sits isometrically inside B (free copies and faithful restricted trace, or the cyclic GNS subspace). The image of each copy lies in A₀^ω since the second copy is conjugated by unitaries of A₀. The same restriction works after any spatial tensor amplification, since spatial inclusions and their ultrapowers are isometric. The identical argument works for an arbitrary subgroup containing the witnesses. The partition can also be intersected with an intermediate group.
* Strong alternation by itself at the level of finitely many moments would give only lower bounds. As a warning, finite quotients of the free group F₂ injective on growing balls give trace convergence, but the sum of the four generator and inverse unitaries has norm 4 on the quotients versus 2√3 in the regular representation. The extra geometry above comes from the all-length partition (or the all-length alternating-word 2-SAT argument), not moment convergence alone.
* There is no coordinate claim that π_n extends to the reduced completion. For |G|>2 each such quotient even has nonamenable kernel: after reidentifying the second factor it is the fold G*G→G. The kernel acts freely on the Bass–Serre tree with quotient two vertices and |G| parallel edges, hence is free of rank ≥2. Equivalently the differences of matching factor elements for two distinct nonidentity choices freely generate by normal forms. A sum of the two free generators and their inverses is sent to 4, with source norm 2√3 by the regular tree. Taking powers rules out bounded extension. In (2) the prescribed syllable set changes when long products coalesce; the order of limits n first, then m, matters.
* No inference of an actual G*G subgroup, rapid decay, MF, or a solution to the universal C*-simple-group question. Local graph context: `subshift-elementary-groups-are-cstar-simple`, `research/artifacts/stw91-selfless-group-frontier-2026-08-30.md`, `ozawa-php-groups-completely-selfless`. The direct proof uses the definition, not any of their analytic sufficient criteria.

## Comparison with the proposed PHP orientation: no second SAT needed

The proposed signed-endpoint 2-SAT works provided conflicts are imposed only between **distinct literals**: a literal cannot forbid itself just because 1∈F⁻¹F. Indeed write z(ℓ) for the chosen endpoint of literal ℓ, z(+i,x)=x and z(−i,x)=t_i⁻¹x. An implication ℓ→m is conflict of ℓ with the opposite of m, whence z(m)=t_{i(m)}^{sign(m)} p z(ℓ) for p∈F⁻¹F. If p=1 and ℓ,m have opposite signs and identical index, then ℓ is literally the opposite of m (each fixed-sign fixed-index endpoint map is bijective), excluded. Thus a cycle gives a product of signed t letters separated by p, with no immediate inverse cancellation across a trivial p. Expanding t_i=a_i p₀ b_i with 2n distinct nonidentity binary shears, adjacent shears across a trivial p have nonzero product unless just such an inverse cancellation occurs. Across nontrivial p there is nothing to collapse. Include p₀ and p₀⁻¹ in the strong-alternation test set. This proves no cycles. The usual finite SAT compactness then suffices.

**Simplification:** already given a Powers partition with D, k₁D,…,k_{2n}D pairwise disjoint, choose nonidentity p₀ in the test set in addition to F⁻¹F minus 1. Set

    t_i=k_i p₀ k_{n+i}⁻¹,   C_i=D_i=k_i D.

Then t_i⁻¹(G minus C_i)=k_{n+i}p₀⁻¹C ⊂ k_{n+i}D (test p₀⁻¹ too). Hence all 2n signed domains are disjoint subsets of C, so their F-translates are mutually disjoint, and the PHP multiplicity is at most 1, sufficient for n≥ε⁻². For the binary shears this is exactly the proposed t_i; the displayed C_i give an explicit orientation.

Even (1) suffices to obtain all these k_j when |G|>2: enlarge the test set to include distinct nontrivial a,b and a⁻¹b and inverses. Then ta and tb map C into disjoint subsets of C since tD⊂C. Compose all binary words of a common length r in these two maps with t on the right. The resulting 2^r left translations send D into pairwise disjoint subsets of C by the first different letter. Thus the two-translate hypothesis yields the full partition and PHP. The direct estimate (2) nevertheless supplies actual inner-conjugacy witnesses and their operator-coefficient norm control without invoking PHP.
