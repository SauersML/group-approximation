# A perfect chain in both costs, with no nontrivial maps in either direction

**Pass after restricting to a perfect set.** No adaptive thresholds or quantitative cylinder theorem needed. Take any enumeration (q_i) of the rationals in (0,1), and A_x={i:q_i<x}. Use the common hierarchy and injections from `paired-family.md`. For x<y, A_x is contained in A_y and A_y minus A_x is infinite. By `paired-final-audit.md` (one-way sufficiency is essential, not merely inequivalence), C_x ≺ C_y and T_x ≺ T_y in the constant-multiplier, linear-dilation order. This transfers to log ordinary LEF growth of both groups and log mark-generated simple LEF growth of the quotient, via the two comparisons, the latter using T². On orders this allows fixed powers.

## Local recognition

For fixed h take i with h≤N−P where N=L_{i+1} and P is the packet length. All six N-tiles occur, and every crossing window has its right part in their common prefix. Thus closing each N-tile separately gives the exact h-language, determined by directive bits through i. It is locally constant off the thresholds.

Distinct parameters have distinct languages. At their first discrepancy i the expansions of level-i symbols agree. Expand C 0^(k−1) 1 D into a base word w of length bL. It occurs on the expensive side but not the cheap one: the 3L phase decoder uses only the common lower substitutions, forcing alignment, and a mixed C-chunk is impossible on the cheap side. In fact w is good: a period d<bL/4 forces L to divide d by applying the decoder to the overlap of length ≥3L; at that nonzero tile shift the initial C cannot recur within this chunk.

## Closed thin relations

On the irrationals D in (0,1), fix source and target finite fields, size m and subgroup Z of constant invertible scalars, possibly trivial. List formal images of the standard finite source marks **and their inverses** by m by m matrices of finite Laurent sums with coefficient functions specified by finite-window tables on the full alphabet. These countably many descriptions include all possible choices of lifts; inconsistent assignments do not matter. For each base word w fix a spelling W_w of the root x_12(1_[w]) independent of the source parameter. Shift letter indicators and multiply via third-index commutators. No length bound is needed.

For each description impose simultaneously for all w:

    w occurs in X_x iff W_w evaluated at the described matrices over R_y does not belong to Z.

For a fixed w this is clopen on D²: equality to any of finitely many scalars is determined coefficientwise by a finite target window, and the source test is local too. Thus each description gives a relatively closed relation. At fixed y its x-section has at most one member, since all language answers determine x. Therefore the relation has empty interior and is nowhere dense.

Every nontrivial homomorphism from EL₃(R_x), or any quotient thereof, to GL_m(R_y)/Z satisfies one of these relations. Pull back to EL₃. Its six root kernels agree by bracketing with unit roots through a spare index, and form a two-sided ideal by bracketing with arbitrary parameters. The crossed product is simple by clopen compression and minimality (`paired-matrix-review.md`), so this ideal vanishes unless the homomorphism is trivial. Hence every nonzero cylinder root survives. An elementary central quotient embeds in the indicated scalar quotient: commuting with unit roots forces a scalar diagonal and commuting with all roots forces its entry central in the crossed product, hence constant by freeness and minimality.

## Fusion in both orientations

Enumerate the relations over all data. At depth n split each current open interval into two open intervals with disjoint closures inside it, diameter <2^(-n), missing the first n rationals even in their closures. For every ordered pair of distinct new intervals and each of the first n relations shrink the two intervals so their closed rectangle intersected with D² avoids that relation. This is possible by relative open denseness and the product topology; there are finitely many requirements and shrinking preserves earlier ones. Keep intervals of positive length. Intersect the nested unions of closures. The result is a Cantor set contained in D. Distinct branches eventually lie in different intervals forever, so both orientations avoid all relations. For order type (0,1), restrict further via canonical binary expansions (terminating at dyadics) read along left and right branches. No continuity of this reindexing is asserted.

Nonzero ring maps to matrix rings are excluded by the entrywise group map padded on the complementary idempotent as in `paired-stability.md`. The same applies to opposite rings, finite corners and arbitrary direct products of other members by projection. This is not an assertion about ultraproducts.

## Quantitative variant also passes

For one requirement choose sufficiently late q_i inside source interval I with target interval J disjoint. Shrink I around q_i and J away from earlier thresholds. Source expansions below i are fixed on both sides of q_i. Use the good chunk w above. Its uniform spelling of length ≤80000 bL (`lef-cylinders.md`) has image test determined by target windows of length ≤2D₀·80000 bL+1, where D₀≥1 bounds degrees and coefficient radii of the description including inverses. This is ≤N−P for late i. On J the answer is thus fixed by target bits through i, the current one expensive if I<J and cheap if J<I. Retain in I a closed subinterval with interior on the side making the source answer opposite. Do the binary branching **before** processing the finite requirements and shrink within each new interval. Do not require both sides of this particular threshold to survive. This proves exclusion on the selected perfect set, not throughout the original interval.
