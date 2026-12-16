---
rg: 2
id: canonical-arthur-filtration-is-rational
kind: claim
title: "Under four conditions on the Lie algebra, for a split connected semisimple group over a function field the canonical Arthur filtration on the finitely supported unramified automorphic functions is defined over Q (OpenAI)"
---
**ESTABLISHED (literature import)** by `canonical-arthur-filtration-is-rational-via-openai`. The theorem is due to
OpenAI, [*Rationality of the Canonical Unramified Arthur Filtration*](https://github.com/openai/math/tree/main/preprints/Rationality-of-the-Canonical-Unramified-Arthur-Filtration-September-24-2026), 24 September 2026.

**In plain words.** Consider the functions with finitely many nonzero values on the set of `G`-bundles on a curve over a finite field. Geometry singles out subspaces of these functions, one for each closed set of nilpotent elements in the dual Lie algebra that is stable under conjugation; a larger set gives a larger subspace. The definition uses `l`-adic sheaves for some prime `l`, so it is not clear that these subspaces have anything to do with functions whose values are ordinary fractions. They do, under four conditions on the group: each subspace is spanned by such functions.

**Setting.** Let `X` be a smooth projective geometrically connected curve over `F_q`, `G` a split connected semisimple group over `F_q`, and `S` the set of isomorphism classes of `G`-bundles on `X` over `F_q`. For a field `L` of characteristic zero let `A_L` be the space of functions on `S` with values in `L` and finite support. Let `l` be a prime that does not divide `q` and `E` an algebraic closure of `Q_l`.

Restricted geometric Langlands theory gives, for each closed invariant subset `Y` of the nilpotent cone of the dual Lie algebra, a subcategory `C_Y` of the category of `l`-adic sheaves with nilpotent singular support on the stack of `G`-bundles over the algebraic closure of `F_q`. The trace of Frobenius on the whole category is `A_E`. The step `F_Y` of the filtration is the image in `A_E` of the trace of Frobenius on `C_Y`.

**Theorem.** Let `k` be the algebraic closure of `F_q`, `H` the group `G` over `k`, and `h` its Lie algebra. Suppose that the four conditions of Assumption 1.1 of the paper hold:

- (i) `h` has an `H`-invariant nondegenerate symmetric bilinear form whose restriction to the center of `Lie(M)` is nondegenerate for every Levi subgroup `M` of `H`;
- (ii) for every Levi subgroup `M` of `H`, also for `H` itself, and every maximal torus `T` of `M`, restriction is an isomorphism from the `M`-invariant polynomials on `Lie(M)` to the polynomials on `Lie(T)` that are invariant under the Weyl group of `M`;
- (iii) the scheme-theoretic centralizer in `H` of every semisimple element of `h` is a Levi subgroup;
- (iv) for every field `K` that contains `k`, every nilpotent element of `h` over `K` lies in the Lie algebra of the unipotent radical of a parabolic subgroup defined over `K`.

Then for every such `l` and `Y` the space `F_Y` is spanned over `E` by the functions in it with rational values: `E (x) (A_Q intersected with F_Y) = F_Y`.

The rational subspaces do not depend on `l`.

**History, as told in the paper.** Arinkin and Gaitsgory introduced nilpotent singular support in geometric Langlands to encode Arthur's `SL_2`. The filtration and the conjecture that it is defined over `Q` (Conjecture 2.7.3 of their paper) are by Gaitsgory, V. Lafforgue and Raskin, the conjecture jointly with Kazhdan. The setting over finite fields is by Arinkin, Gaitsgory, Kazhdan, Raskin, Rozenblyum and Varshavsky, and the equivalence that is used in positive characteristic by Gaitsgory and Raskin. A part of the strategy is inspired by work of Kazhdan and Okounkov on the unramified Eisenstein spectrum.

**What it gives us.** No page here depends on it yet. On the cuspidal functions the filtration is, by Corollary 7.5 of the paper, the one given by the decomposition in `ramanujan-arthur-decomposition-at-finite-level` for `D = 0`: under the same four conditions the cuspidal functions in `F_Y` are the sum of the parts of the orbits in `Y`, with scalars extended to `E`.

**Not said.** The theorem is for functions without level structure. If one of the four conditions fails, nothing is said. The paper calls them assumptions on the characteristic; it does not list the characteristics in which they hold.
