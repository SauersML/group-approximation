# Free separators yield Ozawa's disjoint sets with overlap one

Research proof. This goes beyond the Powers partition. For every infinite minimal Cantor subshift over F₂, in every group G between EL_n and GL_n of its algebraic Z crossed product, n≥2, the reduced group algebra with its canonical trace is completely selfless. Here the coefficient field is binary, not necessarily the subshift alphabet. The proof needs no property (T). I do not claim external priority or the general STW XCI conjecture.

## Abstract lemma

Suppose that for every nonempty finite symmetric P⊂G excluding the identity there is an infinite elementary abelian 2-subgroup A such that every nonempty alternating word of P letters and nonidentity A letters is nonidentity. No adjacency of two P letters is allowed, and only the specified finite P is used. Assume G nontrivial. The hypothesis is precisely the conclusion of the shear construction in `tri-powers-judge.md`, checked in `strong-powers-audit.md`. For each P, A can be taken inside EL_n.

Given finite F⊂G, enlarge it by 1. Set K=F⁻¹F. Choose P containing K minus the identity and some p₀≠1 and its inverse. Take pairwise distinct nonidentity a_i,b_i in A, i=1,2,…, and t_i=a_i p₀ b_i. The t_i lie in G; choosing p₀ in EL_n makes them lie there too. Every word

    t_{i_k}^{σ_k} c_k ... t_{i_1}^{σ_1} c_1,      k≥1, σ_j=±1, c_j∈K

is nontrivial provided no internal c_j=1 between mutually inverse t letters. Indeed expand the t letters, using t_i⁻¹=b_i p₀⁻¹ a_i. A separator c_j≠1 leaves an alternating segment. At an identity separator the adjacent A letters combine to a nonidentity A letter, since equality would mean immediate inverse t letters. The rightmost c_1 if trivial simply disappears. No cyclic reduction is necessary. This gives a countable free subgroup, but the point is that one can interleave arbitrary K letters under just that cancellation rule.

For each (i,x) with x in G choose one of two literals: + at point x, or − at point t_i⁻¹x. Points label literals; choices belong to variables. Forbid every pair of **distinct** literals with points u,v such that v=c u for some c∈K. Such clauses allow no overlap of chosen F-translates. A clause forbidding L and M gives an implication L → opposite(M), and also M → opposite(L). An implication therefore multiplies the point on the left first by c∈K and then by one signed t_i. There is no immediate cancellation across c=1 in a directed path: the previous t_i step ends at a specified sign of index i; to traverse its inverse next from that same point requires the very same literal as the conflicting literal, since index, sign and point determine the variable. We explicitly excluded self-conflict. By the word test no directed path of positive length returns to its starting point. This also handles potential clauses between complementary literals, which in fact cannot occur.

Every finite subsystem is satisfiable: order its acyclic implication graph topologically, including both signs for each variable, and set the later sign true. An implication cannot go from true to false, by its contrapositive. Compactness of the Boolean product yields a simultaneous choice. Write C_i for the set of x with positive choice at (i,x), and D_i=C_i. All the sets

    a C_i,   b t_j⁻¹(G ∖ D_j)     (a,b∈F; i,j≥1)

are pairwise disjoint as an indexed family. Indeed a collision between different chosen literals would be forbidden; one literal cannot give a collision for distinct translations by cancellation. Since 1∈F every point belongs to at most one of C_i and t_j⁻¹(G∖C_j) across all indices. Thus the overlap bound in Ozawa's Section 8 definition is 1, and any n≥max(1,ceil(ε⁻²)) works by taking the first n choices. The definition allows equality C_i=D_i, as in its Proposition 15.

## Consequences and source check

Read N. Ozawa, *Proximality and selflessness for group C*-algebras*, [arXiv:2508.07938](https://arxiv.org/abs/2508.07938), Section 8 definition and Theorem 14 (download SHA256 b0248f6917b0e7d58d1a92c3aabd4ba9aae1abe47bf8f010b605d5571e15113f). Apply the theorem as imported at `ozawa-php-groups-completely-selfless`. Robert's tracial regularity theorem (`robert-tracial-selfless-regularity`) gives strict comparison and stable rank one. Moreover A has subgroups of order 2^l for every l. Averaging over each gives a projection of trace 2^(−l), so the K₀ trace image contains all dyadic rationals. The sufficient direction of `selfless-real-rank-zero-iff-dense-k0-traces` gives real rank zero. Neither general C*-simplicity nor a Powers partition alone was used to infer Ozawa's stronger hypothesis. The abstract lemma is a sufficient criterion, not a characterization.
