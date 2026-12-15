# Common markings: local referee check and strengthenings

Conditional on the construction and bridge in conclusion72 and imported Grigorchuk estimates. Delta check, not a new review of the Wang gadget.

## Synchronization

Yes for b=2p, with canonical nonwrapping rotation and widths ceil(log₂ N), rejecting out-of-range codes as in scales73-review. One t per b suffices. For every common n take j=j(b,n) arbitrarily large with 2tj≥n. By regrouping the unital amplification and flattening block transvections

    E₅(R_b) ≅ E_(5·2^n)(A),   A=M_s(R_b),   s=2^(2tj−n) p^(2tj).

Thus no common t or extraction of roots. In the original subsequence s=p^(2tj) one needs sufficiently large j and synchronization of n, not necessarily equal j. Take s larger than the ring generating list by at least three. Left and right powers of C applied to E₁₁ give every matrix unit. Sandwich D to recover every generator in every position. Linear independence over 𝔽₂ follows off diagonal for C then at zero and one slots away from the first for I,D, leaving E₁₁. Only additive comparison is used before support collisions. Thus the full marking has common V=𝔽₂⁴ with ordered basis I,C,E₁₁,D.

I agree with torsion73-review: depth three detects even d, the sheet-2 test works in either consistent matrix convention, and using all shifted supports before cancellation gives the normalized subgroup needed to prove q divides ord(w). Q and D and their floor radius work, lcm being divisibility not polynomial growth of decorated orders. For relation cutoff L=2^(n−5), induced labelled balls agree through floor((L−1)/2) by testing w s v⁻¹; take 3r≤L for partial multiplication on radius r. Exact order agreement is on all words in the smaller range. Uniform growth exp(Cℓ^β) transfers throughout the identical-ball range: first pass the original bound to the limit at each fixed ℓ, then back. No dependence on s. Over 𝔽₁₆ the finite SL approximants have center of order five, so for finite simple models use PSL. A scalar relation must be identity: the sheet test forces trivial base, then there is an untouched fibre. For the exact-order argument modulo scalars, even when shifted supports are large, a nontrivial scalar cannot occur in the support group: every sheet-1 basis vector is sent to a basis vector with coefficient one (possibly on a different sheet).

Upper obstruction for full labels: by level transitivity transport the η swap (2,3) to ρ_n in ≤2^n−1 base steps. Its commutator with the unit lamp vanishes in the limit but not here. Its product with the D lamp has infinite order if D includes a lattice shift u as it may: on that diagonal coordinate obtain up to ordering [[u,1],[1,0]], whose k-th power has monic top left entry of degree k by recurrence, with powers of u independent by degree. Limit product has order two. Thus relation scale is sharp up to constants; order cutoff has an O(2^n) obstruction but need not be sharp.

## Five involutory labels suffice

Take B=E₁₁+∑ r_j E_(2,j+2) encoding the finite ring generating list. B²=E₁₁, so C,B generate, C^s=I, and I,C,B are independent by diagonal inspection and a C entry off row 2. Use full marking on these three as ambient comparison. In the η fibre take pentagon reflections r,t with rt a five-cycle, both even. Write L for the sheet-1 link from ρ_n to θ_n=ρ_n a, U(x) for the lamp at ρ_n. Take

    a,b,c,   P=r L U(B),   Q=t U(C).

These are involutions and d=bc. Cross types commute at the initial locations so (PQ)²=(rt)² gives a pure five-cycle; translating gives independent rotations on all fibres. Commute P with the rotation at θ_n: only L interacts, giving a three-cycle on the ρ_n endpoint and two consecutive θ_n points. Translating and rotating gives triples with one arbitrary first-fibre point and two consecutive second-fibre points on each translated oriented edge. This hypergraph is connected by the link connectivity argument in torsion73-review. Three-cycles on connected triples generate alternating: adjoining a triple meeting the existing alternating set in two points adds the third by conjugation and inversion; if in one point, conjugate to replace that point by another old point, obtaining two triples sharing two new points, hence alternating on those four points, then use the two-point case. Start with one triple.

Now t is available, hence U(C). Alternating transports to every ordered root; third-index brackets give U(C^s)=U(I), hence all transpositions and the separate U(B). This works also over 𝔽₈ with I,C,B a basis and the multiplicative order of C replacing s. The finite groups are simple since 7 does not divide 5·2^n. The limit is the subgroup on these five words of the full limit with V=𝔽₂³, not automatically the whole limit. It projects onto G and is torsion LEF. Independent five-cycles at every orbit point by the same square trick give the elementary lamp lower bound. Divide radii by three for word substitution.

## Larger exact order window

Let λ in (0,1) solve λ³+λ²+λ=2. Exact orders agree for ℓ≤c₀ λ^(−n) with some absolute c₀>0, improving the 2^(n/5) scale. Give a,b,c,d weights 1−λ³,λ³,1−λ²,1−λ. Reduction in C₂ * V₄ never increases weight (b=c+d in weights). For reduced weight W the sum of the two section weights is ≤λ(W+wt(a)): pair non-a letters with a adding one if needed, and check ab,ac,ad by recursion. At a chosen vertex of depth one a section of g^k for k≥0 is h^m v. If root fixed take h the section, m=k, v=1; otherwise h the corresponding section of g², m=floor(k/2), v trivial or one section of g. Thus W(h)≤λ(W(g)+wt(a)), |v|≤ceil(|g|/2) in ordinary length. Carry a tail, starting with g^k times empty tail. After each section the new tail is v followed by a section of the old tail. Along any path at depth i this gives g_i^(k_i) v_i with

    W(g_i)=O(1+λ^i ℓ),   |v_(i+1)|≤ceil(|g_i|/2)+ceil(|v_i|/2).

Since λ>1/2 and minimum weight positive, |v_i|=O(1+λ^i ℓ). At r=ceil(log_(1/λ) ℓ) both are bounded. Finitely many possible g_r each of finite order imply all sections there of any power have bounded ordinary length uniformly in k. Negative powers follow by inversion. Sections of h g^k h′ with |h|,|h′|≤ℓ+1 are bounded there too by ordinary halving. After an absolute number of further levels all have length ≤1. Require n−3 at least this depth, giving the stated range.

Consequently g^k is detected on level n whenever nontrivial. Comparison words between shifted endpoints in w^q have the form h g^k h′ above. If they fix 1^(n−2), the section at 1^(n−3) cannot be a. The remaining possibilities 1,b,c,d fix the ones tail and cannot swap the final two children on that ray. Thus within-factor tests hold and cross η_n to ρ_n coincidences are impossible (length ≤1 only at n−1 would not suffice for the latter). Apply normalized-support argument unchanged. The lcm bound using D=ℓQ for support count remains valid since separation now follows directly.

## No homomorphisms

The fixed-z obstruction in scales73-review works with ℤ[1/(2q)] in the target and further amplification factor (2p)^(2tl) in the source. Only unbounded p-divisibility of that factor and bounded p-denominators in target are needed. D from occurring windows works for all finite scalar extensions. By source simplicity no nontrivial map even to fixed GL_s over the other ring. The argument works for any even bases with an odd prime dividing source but not target, giving mutual exclusion for incomparable odd-prime supports. Local identifications do not imply LEF of the infinite approximants.
