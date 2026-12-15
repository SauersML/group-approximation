# A linear converse to the polynomial test

For a finitely generated group E with a fixed finite marking F → E and kernel R, and a field k, the following are equivalent.

1. E is FP₂(k).
2. Some finite list L in R has the polynomial test property: for every vector space V over k, every homomorphism from F to End_k(V)[t]ˣ that kills L and kills R after evaluation at zero already kills R.
3. The same with V of at most countable dimension and only affine representations with constant linear part and translation t times a vector. These are block upper triangular matrices acting on M ⊕ k, with bottom row (0,1).

For 1 implies 2 use the successive coefficients of the relators as in `fp2-localtest.md` and `deform-judge.md`. Clearly 2 implies 3. To see 3 implies 1, take the directed labelled Cayley graph with a separate edge at each vertex for each positive letter of the marking, i.e. the cover of the marked rose, retaining loops and parallel edges. Let C be its finite k-linear edge chains. Let b(w) be the chain of the path from the identity labelled by w, using negative signs on reversed edges. Then b(uv)=b(u)+ū b(v), with ū acting by left translation. Restricted to R this is the abelianization map with coefficients into the cycle space: the covering has fundamental group R and no 2-cells, so the k-span of b(R) is the cycle space, canonically R_ab ⊗ k. There is no flatness assumption about k over the integers because the integral H₀ is free.

Let M=C divided by the kE-span of b(L). This is a module of at most countable k-dimension. The affine representation with linear part left translation by w̄ on M and translation t times the class of b(w) has polynomial inverse given by w⁻¹. It kills L identically and R at zero. Thus it kills R identically by 3. Comparing the linear coefficient shows that b(L) generates the cycle space over kE. The exact sequence of the graph now gives the desired partial finite free resolution: map a finite free module onto these cycles, then C, kE, k. Conversely the necessity of finite generation of this syzygy for any finite marking follows from the projective resolution definition by Schanuel's lemma, as in the accompanying audit.

So finite control of *all* polynomial deformations can itself be tested by a single affine path construction for each proposed finite list. This observation does not permit replacing infinite-dimensional coefficients with finite-dimensional ones or extending polynomial identities to norm-approximate relators. No priority claimed.
