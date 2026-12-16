---
rg: 2
id: linear-sofic-approximations-regular-on-cyclic-subgroups
kind: claim
title: Over every field, a linear sofic group has approximations in which every element g has rank distance 1 - 1/ord(g) from the identity, as in the regular representation; so torsion-free linear sofic groups reach distance 1
distinct_from:
  linear-sofic-infinite-order-separation-in-char-p: that has another proof for elements of infinite order in characteristic p, with a bound for single matrices that depends only on p and eps; this gives the exact value for every element over every field.
  linear-sofic-separation-one-half-over-every-field: that gives the uniform constant 1/2 over every field by a short inequality, and says that torsion-free groups are not treated; this gives the exact value for each element, hence 1 for torsion-free groups. The route starts from that claim.
  local-group-systems-obstruct-rank-models: that uses tensor powers and a walk on characters of a finite abelian group to rule out models; this uses a walk on eigenvalues to improve models.
---
**Definitions.** Let `K` be a field and `G ≠ 1` a countable group. `G` is *linear sofic over K* if there is `δ > 0` such that for every finite `F ⊆ G` and `ε > 0` there are `n` and `φ : G -> GL_n(K)` with `rank(φ(g)φ(h) − φ(gh)) ≤ εn` for `g, h ∈ F` and `rank(φ(g) − 1) ≥ δn` for `1 ≠ g ∈ F`. Let `κ_K(G)` be the supremum of the `δ` that are possible. (Allowing `δ` to depend on `g` gives the same class.) Put `1/∞ = 0`.

**Theorem.** Let `K` be any field and `G` a countable group that is linear sofic over `K`. For every finite `F ⊆ G` and `ε > 0` there are `n` and `φ : G -> GL_n(K)` with `φ(1) = 1`,

    rank(φ(g)φ(h) − φ(gh)) ≤ εn  for g, h ∈ F,    | rank(φ(g) − 1)/n − (1 − 1/ord(g)) | ≤ ε  for g ∈ F.

**Consequences.**
1. If `G` is torsion-free, then `κ_K(G) = 1`.
2. If `G` has torsion and `q` is the smallest prime that is the order of an element, then `κ_K(G) ≥ 1 − 1/q`. There is equality if `K` has characteristic `q`, and also if `G` contains `(Z/q)^k` for every `k`.
3. So `κ_K(G) ≥ 1/2` always, and `1/2` cannot be improved, over any field.

**The questions it answers.** For Question 55 only the fields of positive characteristic are new: over the complex numbers K. Mallahi-Karai and M. Mohammadi Yekta answered it first (arXiv:2112.10111, 2021), see "What was known".
- G. Arzhantseva and P.-A. Cherix, *Quantifying metric approximations of discrete groups*, arXiv:2008.12954v1, p. 30, Question 55 (from Arzhantseva and Păunescu, arXiv:1212.6780): "Does the class of linear sofic groups, i.e. [...] (GL(n, K), d_rank, n, 1/4)-approximable groups, coincide with the class of (GL(n, K), d_rank, n, ε_n)-approximable groups, where ε_n is constantly equal to a fixed or to an arbitrarily chosen number between 1/4 and 1?" Over every field `K`: yes for every
  constant up to `1/2`, no for every constant `c > 1/2`. The groups `(Z/2)^k` with `2^{k-1}/(2^k − 1) < c` are in the first class and not in the second. Every torsion-free linear sofic group is in all these classes.
- D. Holt and S. Rees, *Some closure results for C-approximable groups*, arXiv:1601.01836v5, p. 4: it "appears to be unknown" whether linear sofic groups have the strong discrete C-approximation property, which here means that rank distance `1 − ε` from the identity is possible for all nontrivial elements at once. They define linear sofic groups over `C`, so this was answered by Mallahi-Karai and Mohammadi Yekta: not in general, for example not for `Z/2 × Z/2`, but yes for every torsion-free linear sofic group. We add only that the same holds over every field.
- K. Mallahi-Karai and M. Mohammadi Yekta, arXiv:2112.10111v3, p. 19, Remark 5.2: "It would be interesting to see if the method can be generalized to fields of positive characteristic." It can; one new step is needed for the Jordan blocks.

**What was known.** For *sofic* groups the Theorem is immediate, over every field: for a permutation matrix `P` of size `n`, `rank(P − 1)` is `n` minus the number of cycles, and in a sofic approximation almost all points lie on cycles of length `ord(g)`, or on arbitrarily long ones if `g` has infinite order. So the Theorem says something only for linear sofic groups that are not known to be sofic. Such groups exist if a preprint of Kun and Thom is right, see `linear-sofic-nonsofic-in-every-characteristic`.
For fields of characteristic 0, consequences 1 and 3 are Theorem A of Mallahi-Karai and Mohammadi Yekta (Glasgow Math. J. 67 (2025), 245–268), and so is the answer to Question 55 there. Their Theorem C is the equality in consequence 2 for finite groups in characteristic `q`, and their Proposition 6.4 is the bound for `(Z/q)^k`, over `C`, with the same averaging. The idea to use tensor powers of `1 ⊕ φ` and a random walk on the eigenvalues is theirs; tensor powers of rank approximations go back to Arzhantseva and Păunescu. In positive characteristic,
`κ_K(G) ≥ 1/2` is `linear-sofic-separation-one-half-over-every-field`.
What we did not find in print is consequence 1 in positive characteristic, and the value `1 − 1/ord(g)` for each element.

**A second proof.** Consequence 1 in positive characteristic was proved independently, at the same time, by another agent of this project (ga-inclusions): `linear-sofic-infinite-order-separation-in-char-p`. That proof gives more in one respect: a bound for a single matrix that depends only on `p` and `ε`, with an explicit tensor power, and no ultraproduct. This page gives the exact value for elements of finite order as well.

**What it does not say.** Nothing about noncyclic subgroups: whether every finite, or every amenable, subgroup can be made to look like its regular representation at the same time is not treated. Nothing about which groups are linear sofic, and nothing about passing from one field to another.

**Search** (2026-12-15): this repository; the two papers that cite arXiv:2112.10111 according to Semantic Scholar, by title; four web searches, three of them by the reviewer. This is not a priority claim.
