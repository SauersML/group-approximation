# What pattern growth can the abstract group see in higher dimensions?

Research proof, 15 December 2026. In equal lattice dimension a nontrivial homomorphism from the derived unit group of a free minimal binary lattice algebra to the unit group of another forces positive topological entropy to pass from source to target. Neither a map of spaces nor a specified function diagonal in the target is assumed. The proof gives slow-growth invariants as well. This note uses the one-sheet result of `reconstruction76.md` only for the group application. The two pattern estimates are independent of stable rank and minimality.

## Estimates for an algebra embedding

Let X,Y be nonempty compact zero-dimensional Hausdorff spaces with actions of ℤ^d, ℤ^e respectively, d,e≥1. Write R_X=LC(X,𝔽₂)⋊ℤ^d and similarly for Y. Assume a binary algebra injection of the h-fold algebraic tensor power of R_X into M_s(R_Y), not necessarily preserving the ambient unit, h,s≥1 finite. Fix a finite clopen partition P of X. Write p(n) for its number of names on the lattice box [−n,n]^d. There is **one** finite clopen partition Q of Y, with box count q(n), for which the following estimates hold. Write L=log(2+n), a=1−1/d, r=n L^a. All logarithms are natural.

    p(n)^h n^{dh} ≤ C r^e q(⌈Cr⌉)                     (n≥1).

If d≥2 or e≤dh, then for every η>0 there exists C_η≥1 such that

    h log p(n) ≤ log q(⌈C_η n⌉) + η L^d              (all sufficiently large n).

The point of the second estimate is the **fixed linear** radius. The first estimate alone does not preserve positivity of entropy when d=e>1: evaluating a subexponential function at a logarithmically enlarged radius can consume the entire entropy gap.

## Proof

Follow `entropy78-review.md`, replacing origin letters by partition atoms. Include the tensor unit, all positive and negative coordinate shifts and all atom projections in each factor in the fixed source alphabet. Refine Q by the coefficient level sets of the finitely many image matrices. This works for locally constant functions by compactness. A length-l product has propagation O(l+1), and its origin columns depend only on a Q-name of that radius: at each stage track intermediate positions. Use the regular orbit representations on the entire lattice even for systems with stabilizers. Their pointed columns at all y detect all coefficients. None of this requires these letters to generate the whole ring. For finite-alphabet subshifts using the symbol partitions, a fixed-radius window reads Q, so the same estimates apply with the ordinary target pattern counts after increasing constants.

**Short tests for every column.** Any k distinct compatible translated atom tests on the source boxes have product expressible in length O(n k^a), for 1≤k≤h(2n+1)^d. Order the sites along a tour in each factor and telescope the consecutive shift powers. A grid with side step about n divided by the d-th root of k admits a closed traversal followed by excursions to the requested sites of this total length (perform the excursions as their grid points are visited). The cost includes writing the k letters. A line needs just a sweep and return.

For one origin column, take the cyclic images of the finite-dimensional source algebra of box tests. The kernel is an ideal by commutativity, even when the unit acts as a corner projection. In the polynomial variables corresponding to individual tests retain monomials whose cyclic images are independent of all strictly earlier ones in graded lexicographic order. This basis is divisor closed by multiplicativity of the order and the ideal property. A retained monomial is squarefree and has no conflicting labels. One of degree k≥1 therefore supplies 2^k independent columns in radius O(n k^a). Polynomial volume gives k=O(log(2+n)), since already k=O(n^d). Thus **all** primitive pattern columns have support in radius Cr. To obtain locality, not just a support bound, use the same proof on the direct sum of two pointed columns for two extensions of one target patch in the same input sheet. The basis for this pair can depend on the extensions; its low-degree columns agree in both components because their short word formulas see only that patch. Taking linear combinations preserves agreement. Applying this reasoning separately without the direct sum would not justify using common coefficients.

The pattern projections times shifts in all h boxes are linearly independent by the crossed product normal form. Their images cost at most an additional O(n) in both displacement and local radius, by composing the two column rules. Recording the possible output sites and matrix entries for each target patch bounds the dimension by O(r^e q(⌈Cr⌉)), proving the first inequality.

**One linear-scale patch.** For d≥2 cut each box into O(A^{−d} L^{d−1}) smaller boxes of radius at most ⌈An/L^a⌉, where A≥1 is arbitrarily large but fixed and n sufficiently large depending on A. Use disjoint pieces or intersections with boundary boxes: a restricted indicator is a sum of full-box indicators. Translate the smaller-box column result to each location. The conjugations cost O(n); each piece is read inside the **same** centered target patch of radius C(1+A)n. Each full pattern tuple has a witnessing origin column somewhere, since its projection is nonzero. Each corresponding piece projection is nonzero on that very column. At most O_A(n^e) possible piece names survive on one column per piece, since the nonzero outputs of orthogonal idempotents are independent. Thus counting all combinations adds at most

    log s + O(h A^{−d} L^{d−1})(e log n + O_A(1))

in logarithmic count per patch. Choose A first to make the leading coefficient less than η. For d=1 and e≤dh the first bound suffices. This count need not compute the full product operator at linear radius. `entropy78-review.md` records why a bound on dimensions of short tours by itself can leave ambiguity of order log^d n in log count.

## Consequences

For equal dimensions take h=1. For each partition, positive entropy passes to the target partition by dividing the second estimate by the source box volume. The target names are counted on boxes of asymptotically constant volume ratio. Existence of the limit per volume follows by tiling with fixed smaller boxes and bounding leftover sites by the log alphabet size per site. Finite clopen partitions suffice for topological entropy since they refine all finite open covers. This compares positivity, **not** the numerical entropies.

For either limsup or liminf the quantities

    sup_P lim log p_P(n) / log(2+n)^d

(where lim denotes the chosen upper or lower limit) are nondecreasing under such embeddings. Indeed, positive fixed linear rescaling does not change the upper or lower limit of a monotone numerator divided by this slowly varying denominator: squeeze the missing indices between successive sampled ones. Send η to zero; Q is fixed. Also the analogous exponents with denominator log(2+n) are nondecreasing by the first estimate, since r has consecutive ratios tending to one and log r is asymptotic to log n. More generally that estimate bounds h times either polynomial exponent plus dh by the corresponding target exponent plus e. All these assertions allow infinite values. In the finite-alphabet case the symbol partition already achieves the suprema: any finite clopen partition is read in a fixed window.

Now assume both actions free and minimal and allow positive finite matrix sizes on both algebras. A nontrivial homomorphism from source derived units to target units in equal dimension gives an algebra embedding by `binary-one-sheet-transfer-and-splitting`: take a nonzero orientation, composing an anti-map with the canonical anti-involution when necessary. Simplicity makes that orientation faithful. Restrict to one matrix corner. Thus the preceding monotonicity holds. An isomorphism of the derived groups forces equal lattice dimensions and gives both directions. The same follows for isomorphic unit groups. Merely having an arbitrary unit-group map nontrivial on the abelian quotient is not enough. No unconditional conjugacy or linear propagation bound on the entire diagonal follows.
