# A single ascending HNN test kills orbital packing even after arbitrary amplification

Partial result, not a nonhyperlinear group. No Kazhdan input. The cancellation step is the matrix version of the classical Haagerup delta-related unitaries principle; an independent proof is given to isolate dependencies.

Let r >= 2 and write F_r = <a,b_2,...,b_r>. Form

    D_r = <a,b_2,...,b_r,t : tat* = a^2, tb_i t* = b_i>.

Stars denote inverses. For dimension n and positive integer L let S(n,L) be the tuples (A,B_2,...,B_r) of unitaries with |tr_n(A^j)| <= 1/L for j=1,...,L admitting SOME k >= 1 and unitary W of size kn such that

    max( ||W(1_k tensor A)W* - 1_k tensor A^2||_2,
         max_i ||W(1_k tensor B_i)W* - 1_k tensor B_i||_2 ) <= 1/L.

Use normalized Hilbert-Schmidt norm and max tuple metric, modulo simultaneous unitary conjugation. For every fixed epsilon > 0, the epsilon packing number P satisfies

    lim_{L -> infinity} limsup_{n -> infinity} n^{-2} log max(1,P(S(n,L),epsilon)) = 0.   (1)

In fact no joint law of the B's is required. Thus an existentially closed group containing the displayed free basis forces zero orbital packing rate on restrictions, *even allowing arbitrary amplification of a prescribed base microstate before extension*. The HNN test is consistent over that group by the HNN embedding theorem: the isomorphism a -> a^2, b_i -> b_i onto the indicated subgroup follows from free product normal forms. Existential closure realizes the single finite system. Any hypothetical tracial approximation of the group then obeys these tests. No claim that existential closure forces approximation of every preselected embedding.

## Cancellation

For fixed tuple length, if unitary tuples X,Y of equal size become o(1)-conjugate after common amplification, they were o(1)-conjugate before it, uniformly in both sizes. Proof by contradiction along a sequence: write the amplified conjugator in k by k blocks and put C_s = W_{ij}/sqrt(k), s=(i,j). Then

    sum C_s*C_s = sum C_s C_s* = 1,
    sum_{s,l} ||C_s X_l - Y_l C_s||_2^2 = o(1).

Take independent standard complex Gaussians g_s and Z=sum g_s C_s. Both second moments E Z*Z and E ZZ* are 1; Wick's two pairings give E tr((Z*Z)^2)=2. The expected total squared intertwining error tends to zero.

In the tracial matrix ultraproduct of sizes 2n, let N be the commutant of diag(X_l,Y_l) for all l. Its two diagonal block projections belong to N. Every central projection of N is therefore diag(p,q), with projection lifts p_n,q_n. We claim E||q_n Z-Z p_n||_2^2 -> 0 along the ultrafilter. Indeed if bounded below along it, the fourth moment bound gives deterministic samples with this discrepancy bounded below, bounded fourth moment and intertwining errors tending to zero: discard the large-fourth-moment event by Markov, and the large-error event by Markov at a threshold tending slowly to zero; their contribution to expected squared discrepancy is small by Cauchy-Schwarz and ||qZ-Zp||_2 <= 2||Z||_2. For fixed R clip singular values of these samples at R. Clipping is metric projection onto the operator-norm R ball in Hilbert-Schmidt space, hence nonexpansive and left-right unitarily equivariant. It preserves vanishing errors and changes Z by at most ||Z||_4^2/R in 2-norm. For sufficiently large fixed R the lower-left block thus furnishes a bounded element of N violating centrality, impossible.

The claim implies tr(p_n)-tr(q_n) -> 0 since E||Zp_n||_2^2=tr(p_n), E||q_n Z||_2^2=tr(q_n). The two block projections therefore have equal trace against every central projection of N. They are equivalent in N: take a maximal partial isometry between subprojections; the remainders have orthogonal central supports by polar decomposition, so equality of traces against those supports forces both remainders zero. The lower-left corner gives an intertwining unitary in the size n ultraproduct, liftable by polar decomposition, contradicting any uniform separation. This argument gives a qualitative modulus only.

## Packing proof

Apply cancellation with X=(A,B_i), Y=(A^2,B_i), giving t-matrix T at size n with both types of error o_L(1) uniformly. Diagonalize A with angles in increasing order. It is uniformly o_L(1) in normalized 2-norm from the fixed clock D_n of equally spaced roots of unity: otherwise along L -> infinity the empirical measures converge weakly to Haar by the moment condition, hence their ordered quantiles converge uniformly to uniform quantiles. Necessarily n -> infinity along such sequences. Thus ||TD_n-D_n^2 T||_2 = o_L(1).

For any fixed small h > 0 retain entries (i,j) with |d_j-d_i^2| <= h. At most O(h n^2+n) survive and discarded 2-norm is o_L(1)/h. Euclidean nets in the retained unit ball give covers of the T's by actual feasible representatives at radius eta with log size <= O((h n^2+n) log(C/eta)), for L sufficiently large depending on h,eta. Use one actual tuple per occupied net cell and enlarge radii by a constant as necessary.

Every such T is asymptotically Haar spectrally, uniformly: T^m A T^{-m} = A^{2^m} + o_L(1) for fixed m>0, so for each fixed j,

    A^{-j} T^m A^j = A^{j(2^m-1)} T^m + o_L(1).

Average traces for j=1,...,J and apply Cauchy-Schwarz; the powers of A on the right are asymptotically orthonormal. Thus limsup |tr(T^m)| <= J^{-1/2} for every J. In particular for fixed small s > 0 each spectral chord ball of radius s holds O(s n) eigenvalues for sufficiently large L, uniformly by weak convergence to nonatomic Haar.

For each T-net center T_0, work in its eigenbasis. Every B_i in the cell satisfies ||[T_0,B_i]||_2 <= 2 eta + o_L(1). Retaining entries between eigenvalues at distance <= s keeps O(s n^2) complex coordinates and loses at most (2 eta+o_L(1))/s in 2-norm. Net these coordinates at radius epsilon/20 for each i. Choose first s arbitrarily small, next eta << s epsilon, then h arbitrarily small, finally L sufficiently large. Together with replacing the ordered A by D_n these cells have orbital diameter < epsilon and total log size divided by n^2 bounded in the limit by

    O(h log(C/eta)) + O(r s log(C/epsilon)).

Sending h then s to zero proves (1).

## Why this does not obstruct existence

D_r is residually finite by an elementary model. It is (Z[1/2] * F_{r-1}) semidirect Z, with t doubling the additive factor and fixing the other factor. Indeed the additive dyadics are represented by t^{-j}a^m t^j for m/2^j, consistently by the defining relation; the induced maps in both directions fix the generators. The free basis embeds by free product normal forms. Detect nonzero t-coordinate cyclically. For a nontrivial base word reduce dyadics mod an odd integer preserving every nonzero syllable, and the free factor to a finite quotient preserving its syllables. The resulting free product of finite groups is residually finite (kernel of its map to the direct product is finite-index free); doubling induces an automorphism of finite order. Intersect the finitely many translates of a separating finite-index normal subgroup under this automorphism, then use the finite cyclic action on that quotient. Regular representations of separating finite quotients therefore give tracially free models satisfying even the exact HNN constraint with k=1.

These models can also defeat internal commutant rounding: replace an exact finite quotient model by two identical copies, then perturb the base tuple arbitrarily little to an irreducible tuple (make A simple spectrum and B_2 have all entries nonzero in its eigenbasis). Keep the doubled T unchanged. The first-copy half projection still approximately commutes with the base tuple but is 1/2 away in normalized 2-norm from its exact scalar commutant. This disproves rounding to the unchanged base's exact commutant, not rounding after correction of the base, and not selection of some other special model.

The upper bound concerns a projected family, not all free-group microstates. To get a contradiction one would need an independent positive orbital packing lower bound on *extendable* tuples at a fixed radius, not merely many different words, many choices of witnesses, or many free microstates prior to imposing extensions. Maximizing entropy after the test cannot supply this bound: even a residually finite extension drives its maximum rate to zero. No conclusion about nonhyperlinearity follows.

## Contrast: a positive rate before imposing the single test

One can see the strict loss without any entropy theorem. For independent Haar U_1,...,U_r, every fixed finite free trace window has probability tending to one. For completeness, follow a fixed initial unit vector along a fixed reduced word, revealing each Haar mapping on the span of queried inputs and its values. Conditional on this data the remaining map between orthogonal complements is Haar by invariance; for inverse queries interchange inputs and outputs. Inductively the finitely many trajectory vectors are pairwise o(1)-orthogonal in probability. Indeed all earlier domain vectors for the next query are earlier trajectory vectors, none the current one because immediate inverse steps are excluded. Their Gram matrix is close to identity, so the already specified projection is o(1); the new random direction has expected squared overlap at most 1/(n-word length) with each previously exposed unit vector. This proves the induction. Invariance under simultaneous conjugation gives the same expected absolute diagonal coefficient at every basis vector, so expected absolute normalized word trace tends to zero by the triangle inequality.

For small fixed epsilon a Haar ball of normalized radius 2 epsilon around any unitary has probability at most

    2^n (C epsilon)^{m(m-1)},       m=floor(0.9 n).

At least m columns must lie within 7 epsilon of the specified columns. Fix these indices and expose these columns first. A uniform sphere vector in complex dimension d lies in that ball with probability at most (C epsilon)^{2(d-1)} by projecting to the line of the projected target (the squared overlap has Beta(1,d-1) law for d>=2). Multiply for d=n down to n-m+1 and union bound. The conjugating group has an epsilon/2 net of cardinality <= (C/epsilon)^{n^2}, by exponentiating the operator-norm pi ball of Hermitian logarithms, using normalized 2-norm and Duhamel's formula. Hence any orbital epsilon ball has product-Haar probability at most

    (C/epsilon)^{n^2} 2^{rn} (C epsilon)^{r m(m-1)}.

Since 0.81 r > 1, this is exponentially small at scale n^2 for small fixed epsilon. A maximal packing covers, proving a strictly positive rate uniform in finite free trace windows. Together with (1), even a fixed sufficiently accurate single HNN test excludes all but exponentially small Haar mass of free models, regardless of the allowed amplifier. This does not exclude the explicit finite quotient models above.
