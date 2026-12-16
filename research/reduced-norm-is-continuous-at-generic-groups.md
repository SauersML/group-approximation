---
rg: 2
id: reduced-norm-is-continuous-at-generic-groups
kind: claim
title: The reduced norm is lower semicontinuous on marked groups, so it is continuous at almost every group; MF reduced algebras and integral L2-dimensions pass from a dense set to almost every group, and every C'(1/6) group has an MF reduced algebra
distinct_from:
  mf-reduced-passes-to-uniformly-exact-limits: that needs a common modulus of uniform exactness and then treats every limit; this needs nothing and treats almost every limit.
  kk-witness-counterexample-locus-is-marked-closed: that proves the semicontinuity and uses it for projections in the reduced algebra; this uses it for norm convergence and for properties that pass to strong limits.
  kernel-dims-converge-at-free-and-typical-groups: that is the same principle for kernel dimensions, with the case of free limits and a criterion for all limits; this adds norms, the transfer from dense sets, and examples.
  generic-limit-of-subshift-sl-models-is-simple-kazhdan: that is about one family of limits of finite simple groups; this is a principle for all spaces of marked groups.
---

**In one line.** For a fixed element `f` of the group ring, the square of the norm of `f` in `C*_r(G)` is the supremum over `k` of `tr((f^* f)^k)^(1/k)`, and each of these traces is locally constant in `G`. So the norm is a lower semicontinuous function of the marked group `G`, and such a function is continuous at almost every point.

**Setting.** `F` is free on `d` letters. `M_d` is the compact space of groups marked by `d` generators: two marked groups are close if the same short words are trivial. `X` is a closed subset of `M_d`, and *almost every group in `X`* means: all groups in a set that contains a dense `G_delta` subset of `X`. A matrix `f` over `C[F]` acts on `l^2(G)`; `||f||_G` is its norm and
`dim_G ker f` the von Neumann dimension of its kernel.

**Theorem 1.** For almost every group `G` in `X` the following holds for every sequence `G_n -> G` in `X`.

1. `||f||_(G_n) -> ||f||_G` for all matrices `f` over `C[F]`. So the spectra of self-adjoint `f` converge too.
2. `dim_(G_n) ker f -> dim_G ker f` for all matrices `f` over a fixed countable subfield of `C`, for example over the algebraic numbers.

No hypothesis on the groups is needed: no exactness, no approximation property.

*One principle, two pages.* Item 2 is also item 3 of `kernel-dims-converge-at-free-and-typical-groups`, found independently on the same night. The reason is the same for norms and for kernels: the moments of a spectral measure are locally constant, so the top of the spectrum and the mass at 0 are semicontinuous, and a semicontinuous function is continuous at almost every point. Theorem 2 adds a dense set of groups at which something is known.

**Theorem 2 (transfer).** Fix a countable subfield `K` of `C`. Let `P` be a property such that if `G_n -> G` in `X`, all `G_n` have `P`, and 1 and 2 (over `K`) hold for this sequence, then `G` has `P`. If the groups with `P` are dense in `X`, then almost every group in `X` has `P`. Examples of such `P`:

* `G` is strongly MF, that is, `C*_r(G)` with its trace has matrix models (`strong-mf-closure-class-and-soficity`);
* more generally, `C*_r(G)` with its trace embeds in an ultraproduct of members of a fixed family of C*-algebras with traces;
* for a fixed integer `L`, all `dim_G ker f` with `f` over `K[F]` lie in `(1/L) Z`. For `L = 1` this is the strong Atiyah conjecture over `K` for torsion-free `G`.

**Theorem 3 (a Cantor set of small cancellation groups).** For `n >= 0` let `r_n = a b^(100n+1) a b^(100n+2) ... a b^(100n+100)`, and for a set `I` of natural numbers let `G_I = <a, b | r_n, n in I>`. Then `I -> G_I` is a homeomorphism from the Cantor set of all subsets onto a closed set of marked groups. For every `I` the group `G_I` is strongly MF, and `C*_r(G_(I_n))` converges strongly to `C*_r(G_I)` whenever `I_n -> I`. `G_I` is finitely presented only if `I` is finite.
For almost every `I` the first two statements follow from Theorems 1 and 2 alone; for every `I` we use the uniform rapid decay of Bodart and Osin. In the same way every finitely generated group with a `C'(1/6)` presentation, possibly infinite, is strongly MF.

**Theorem 4 (the typical torsion-free limit of hyperbolic groups).** Let `X` be the closure in `M_d`, `d >= 2`, of the torsion-free hyperbolic groups that are not cyclic. Almost every group `G` in `X` has these properties:

1. `G` has no nontrivial sofic quotient;
2. any two elements of `G` that do not commute generate `G`; so `G` has no nonabelian free subgroup;
3. `C*_r(G)` embeds, with its trace, in an ultraproduct of reduced algebras of torsion-free hyperbolic groups, and has no projections except 0 and 1;
4. `C*_r(G)` is simple and has only one trace.

If one torsion-free hyperbolic group, with any number of generators, is not hyperlinear, then almost every group in `X` has no nontrivial hyperlinear quotient. If the strongly MF groups are dense in `X`, then almost every group in `X` is strongly MF and not sofic.

**What does not become typical in this way.** `C*`-simplicity, and other properties that ask for the existence of group elements with a norm estimate. If `G_n -> G`, the witnesses for `G_n` may leave every finite set. The argument then needs witnesses at a dense set of groups at which the norm is already continuous. In Theorem 4 `C*`-simplicity is typical, but for algebraic reasons (item 4).

**Where the norm is continuous.** In the whole space `M_d` every amenable group is a point of continuity. A nonamenable group that is a limit of amenable groups, for example a nonabelian free group, is not. So whether `G` is a point of continuity depends on `X`.

**Open problems.**

1. Is the free group a point of continuity in the space `X` of Theorem 4? Is every hyperbolic group in `X`? For the spectral radius this is Question 6.4 of Bodart and Osin. In the closed set of `C'(1/6)` groups the answer is yes, by the proof of Theorem 3.
2. In the whole space `M_d` there are points of continuity that are neither amenable nor isolated, for example `V x Z` with Thompson's group `V` (see the proof). Is there one whose amenable radical is trivial?
3. Is the typical group of Theorem 4 hyperlinear? By Theorem 4 this is equivalent to the question whether all torsion-free hyperbolic groups are hyperlinear.

**Credit.** Lower semicontinuity of the spectral radius is well known, and in this graph the semicontinuity of the norm is part of `kk-witness-counterexample-locus-is-marked-closed`, which also proves the statement on projections in Theorem 4. Convergence of the dimensions in Theorem 1 at every group is the Lück approximation conjecture in the space of marked groups. It is known over all of `C` if the `G_n` are sofic (Jaikin-Zapirain) or if `G` is virtually locally indicable (Jaikin-Zapirain and López-Álvarez, https://arxiv.org/abs/1810.12135, Conjecture 2 and Theorem 1.5). Baire category in spaces of marked groups goes back to
Champetier (*L'espace des groupes de type fini*, Topology 39 (2000)), who proved that nonamenable groups without nonabelian free subgroups are typical among limits of torsion-free hyperbolic groups. It was used by Osin (https://arxiv.org/abs/2004.07479), who proved a zero-one law for the union over all `d` of the spaces in Theorem 4, and by Goldbring, Kunnawalkam Elayavalli and Lodha
(https://arxiv.org/abs/2006.14048), who noted that the typical countable group is not sofic as soon as one group is not. Item 1 of Theorem 4 rests on the nonsofic hyperbolic groups of Sandhu and Thom (https://arxiv.org/abs/2610.24836). Strong convergence along marked limits under uniform exactness is due to Ozawa (https://arxiv.org/abs/2604.22412). Continuity of the spectral radius on
`C'(1/6)` groups, and the uniform rapid decay used in Theorem 3, are due to Bodart and Osin (https://arxiv.org/abs/2404.17840). The proofs for every `I` in Theorem 3, of item 4 and the hyperlinear statement in Theorem 4, and for `V x Z` were found by the referee, an AI agent. We found no earlier statement of Theorems 1 and 2, or of Theorem 3 for norms of all matrices and for the strong MF property. Searched on 2026-12-16: this graph; arXiv for marked groups together
with generic, C*-algebra, spectral radius, semicontinuity, and approximation; two web searches on generic marked groups and reduced norms.
