# Positive cone and similarity audit: pass, with a shorter proof

Assume the K₀ edge isomorphism of `matching79-review.md` (surjectivity suffices for similarity) and stable rank one of `surplus69b-review.md`. Let X be nonempty compact zero-dimensional Hausdorff, with free minimal ℤ^d action, finite d≥1, over any field. Write e∈M_n(R). The cases e=0,1 are immediate. Choose a signed locally constant integer representative f of [e]. Use **f and n−f on the same tiles**; no separate matching is needed.

For a finite orbit index set I based at x define ρ_I(A) as rank of the columns over I, keeping all outputs. It adds under block sum. For equivalent idempotents p,q with p=AB, q=BA and A=pAq, B=qBp, one has ρ_I(p)≤ρ_{I+K}(q)≤ρ_I(q)+size(q)·|(I+K)∖I|: apply B to p-columns, injectively on im p since AB=p; their images are supported in I+K and fixed by q. Here K contains zero and both propagations. Reverse similarly.

Apply this to the equivalence e⊕D(f⁻)⊕h ∼ D(f⁺)⊕h for some projective stabilizer h represented by an idempotent, directly from group completion; D denotes diagonal slots. Thus

    ρ_I(e) = Σ_{j∈I} f(T^j x) + O(|(I+K)∖I|)

uniformly. The same holds for 1−e with n−f. For each nonzero matrix a among these two, one input channel has a nonzero column on a nonempty clopen set. Hits are uniformly syndetic by minimality. On every large Voronoi tile the inscribed ball yields Ω(H^d) hits with disjoint output supports, as in `surplus69b-review.md`. Boundary errors are O(H^{d−1}). Consequently each tile sum of f lies between 0 and n times tile size.

Fill exactly this many of the tile’s n slots per site in lexicographic order. Counts g are clopen by finite tile types refined by f. The difference f−g is a sum of coboundaries: on each refined marker base transfer each nonbase level’s signed discrepancy to the base by translation, using zero total. Thus D(g) and e have equal K₀ classes, likewise their complements. Stable rank one cancels the common stabilizer (add its projective complement, then cancel free summands by Bass cancellation). Combining the two right-module isomorphisms gives a unit of M_n(R) conjugating e to D(g).

The probability argument also passes: integrate the displayed estimate on cubes against any invariant probability and divide by volume; disjoint hits give a strictly positive lower bound for e≠0. Equivalently normalized integrated ranks give an additive invariant by the equivalence estimate and a fixed ultralimit. A single orbit need not represent a specified measure. For nonmetrizable X use weak-star convergent subnets of empirical probabilities, not subsequences; the direct proof above avoids measures entirely. No nonminimal extension follows.

The named Cairn claim and proof cover minimal Cantor ℤ systems over arbitrary fields, including matrices, by splitting at line cuts. They do not state the higher-dimensional or nonmetrizable result.
