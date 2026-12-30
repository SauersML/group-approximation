VERDICT: No remaining error found in the revised argument
REVIEWER: Codex (AI reviewer and revising editor)

# Second review of the even-dimensional rank-one argument

30 December 2026. I reviewed the [proof](../research/even-rank-one-lattices-are-measure-equivalence-rigid-proof.md) at commit `8e2f9299d4cb989ef73d9c5829b2a20864b80dc0` and revised it in the same review. The [first review](even-rank-one-lattices-are-measure-equivalence-rigid-proof.md) remains attached to the earlier text. This report includes my checks of my own revisions. It provides neither independent review of those revisions nor formal verification.

| File | SHA-256 |
| --- | --- |
| Revised proof | `77519ce0ce26c34342f44e63410934a60c854b943eebd48cb3e7d57836d09459` |
| [Companion proof](../research/quaternionic-lattices-are-measure-equivalence-rigid-proof.md) | `55fd1777f5a17b7fde5a812c75a70416da18aaf509c7c9174d499ccfafb93839` |

## What needed the closest check

The earlier Step 4 invoked completion in the measure topology and identified compositions after cutoff in one sentence. That leaves the reader to justify the passage from pointwise formulas to morphisms of completed modules and the continuity used in the density argument. The revised proof keeps the original chain comparison and carries out the estimates on Hilbert spaces. The following checks explain why this suffices.

1. **Restriction to simplices.** An L² limit on a manifold need not have a trace on a fixed simplex. The averaged integration map in (4) has a bounded L² extension because the parameter maps are submersions on a common box. Compactness of the base allows a uniform bound in the submersion charts. The prism correction uses only the square integral over the coupling at each fixed point. This estimate holds for both the pullback in (2) and its harmonic projection. For the identification on harmonic forms I checked the integration formulation in [Carey–Farber–Mathai, (61)](https://arxiv.org/pdf/dg-ga/9610002#page=22). Only the regular covering case of Dodziuk is needed.
2. **Both directions of the comparison.** The action on the base `Y` can have stabilizers. The two spaces of cochain rows have free actions because one has list coordinates in `Ω` and the other has a simplex coordinate. After fixing a piece of each fundamental domain and the relative translation, the equality of the two base coordinates gives a measure preserving partial bijection. This works for the inverse chain map and both homotopies as well. Retaining complete rows matters because cutting individual coefficients could spoil identities on rows declared good.
3. **Compositions.** Each row of a finite composition consults a finite set of intermediate rows. Dropping all output rows touching any discarded intermediate row gives equality on the rest. The measure discarded in each fundamental domain tends to zero. This gives a dimension estimate on the image of the error, with no bound on its norm. The polar decomposition inequalities allow projection before or after such errors.
4. **Reduced cohomology.** In (5), the boundary contribution is controlled using density in the closure of the coboundaries. The orthogonal complement of cocycles is controlled by equality of kernels with the outgoing coboundary applied. Thus no spectral gap or bounded inverse for the differential is implicit. The two products in (5) separately give the two inequalities of dimensions.
5. **Uniformity in the harmonic form.** In (6) the support and mass cutoffs depend only on chains. The bound on the resulting primitive follows by integrating (1) over translates of a fixed larger ball. The discarded faces and output rows therefore give the same error space for every simple tensor. Small errors depending on the individual tensor alone would not justify the estimate on the closed span. Applying the projection `Q` and then using (5) forces `Q = 0`.

## Other checks

- **Geometric input.** In Lemmas 1–4 of the companion proof the boundary construction uses joint ergodicity and double ergodicity with the probability space as coefficients. The exterior power estimate has exponent `(j-3)/2`, so it covers all of `k, N-1, N`. The Jacobian bound and its equality case are the sharp ones. For the exceptional space see also [Ruan, Corollary 4.9](https://arxiv.org/pdf/2203.14418#page=25). The signed count is locally integrable by the unsigned area formula on the quotient. Testing its distributional derivative with periodized compactly supported forms and arbitrary bounded functions on the base gives fibrewise constancy. Joint ergodicity gives a single integer. The deformation and the property (T) argument later in the companion proof are unnecessary.
- **Pairing.** The fibrewise L² bounds justify the area formula even for a nonproper map. Harmonic projection preserves the integrated pairing of closed forms by completeness. Complex conjugation preserves the span, so vanishing of the bilinear pairing yields the asserted Hilbert space orthogonality, including when `k` is odd.
- **Nonvanishing and size.** The four symmetric spaces have fundamental rank zero. [Olbrich, Theorem 1.1(a)](https://arxiv.org/abs/math/0009039) gives nonvanishing exactly in the middle degree. Euler cancellation now forces equal fundamental domain measures. The Jacobian bound implies `|d| = 1` and equality at every point of almost every smooth map. Completeness and simple connectivity turn the local isometries into global ones.
- **Scope.** I checked Definition 1.3, Lemmas 2.4, A.5 and A.8, Proposition 2.9 and Theorem 2.1 of [Bader–Furman–Sauer](https://arxiv.org/pdf/1006.5193). Their convention takes the inverse of the map constructed here. Their general tautness result applies to countable discrete groups without finite generation. Cocompactness is needed for the auxiliary lattice, and transitivity covers nonuniform lattices in the conclusion. The title now specifies the full isometry group. In particular the complex conclusion allows antiholomorphic elements.

## Prior art checked on 30 December 2026

I searched the web and arXiv for rank-one measure equivalence rigidity, tautness of real and complex hyperbolic isometry groups, removing integrability, and induction of products in L² cohomology. I also searched MathOverflow and zbMATH (titles containing “measure equivalence” and “rigidity”). In OpenAlex I screened the titles returned by the following queries. The counts describe that search and overlap.

| OpenAlex query | Records |
| --- | ---: |
| “measure equivalence” AND “hyperbolic lattices” | 69 |
| Works citing [Bader–Furman–Sauer](https://openalex.org/W2101769336) | 63 |
| “measure equivalence” AND “rank one” AND “rigidity” from 2023 | 66 |
| “tautness” AND “measure equivalence” AND “lattices” | 10 |

The closest antecedents include [Gaboriau §4.3 and Theorem 6.3](https://www.numdam.org/item/PMIHES_2002__95__93_0/), [Bader–Furman–Sauer Theorem 4.11](https://arxiv.org/pdf/1006.5193), and [Savini’s natural maps](https://arxiv.org/abs/1909.07712). Gaboriau already handles unbounded chain comparisons by approximation. Savini’s separate [integrable tautness announcement](https://arxiv.org/abs/2003.05237) is withdrawn. I found no earlier proof of the unrestricted real and complex cases stated here, or earlier argument forcing nonzero degree by the dense span of the middle L² pullbacks. Index coverage, title screening and the absence of a direct MathSciNet or Google Scholar search limit this conclusion.
