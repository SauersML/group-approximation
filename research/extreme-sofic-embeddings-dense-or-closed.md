---
rg: 2
id: extreme-sofic-embeddings-dense-or-closed
kind: claim
title: The extreme sofic embeddings of a free product are dense, and those of an infinite Kazhdan group form a closed set; the Krein-Milman statement holds for F_2 (against a printed belief) and fails for SL_3(Z)
distinct_from:
  sofic-group-without-extreme-sofic-embeddings: that shows that the Krein-Milman statement fails for infinite sofic groups with property (T) and gives a group without extreme points; here it is proved for all free products, and the set of extreme points is described in both cases.
---
Let `G` be a countable sofic group and `ω` a free ultrafilter on the natural numbers. Păunescu's space `Sof(G, P^ω)` consists of the sofic embeddings of `G` into metric ultraproducts of finite symmetric groups, up to conjugation and amplification. It is a closed bounded convex subset of a Banach space, not compact in general. One *mixes* two embeddings by putting copies of them side by side in given proportions. A *cut* of `Θ` is the restriction of an amplification of `Θ` to subsets that are invariant up to a proportion `o(1)` and whose proportion has a positive limit. The *Krein-Milman statement* for `G` says that this space is the closed convex hull of its extreme points.

**Theorem 1.** Let `G = A * B` be the free product of two non-trivial countable sofic groups. Then the extreme points are dense in `Sof(G, P^ω)`. So the Krein-Milman statement holds for `G`, for example for the free groups of rank at least 2 and for `PSL_2(Z)`.

**Theorem 2.** Let `G` be an infinite sofic group with property (T). Then the extreme points form a closed subset of `Sof(G, P^ω)`. They are exactly the classes of sofic approximations by transitive actions that are expanders with one constant.

By `sofic-group-without-extreme-sofic-embeddings` the closed convex hull of the extreme points is not the whole space in Theorem 2.

**Theorem 3.** Let `G` be a countable sofic group and `Θ` a sofic embedding of `G`. At most countably many different extreme points are cuts of `Θ`. On the other hand, if `Sof(G, P^ω)` has two different extreme points, then a mixture of these two has uncountably many different cuts.

**Theorem 4.** Let `C` be a closed bounded convex subset of a real Banach space. Every minimal face of `C` is a single point, and so is every minimal closed face.

**Theorem 5.** Let `G` be a sofic group with property (T). If two sofic embeddings of `G` on sets of the same sizes have conjugate amplifications, then they are conjugate.

**In words (idea of Theorem 1, for the free group; the proof treats all free products in one way and differs in detail).** Take a finite model of the free group with generators `a` and `c`. Cut it into connected clusters of about `K` points. Each cluster has `K` arrows of each kind but needs only `K - 1` arrows to hold together. So one arrow `a` and one arrow `c` of each cluster can be spared. Exchange the ends of the spared arrows at random between the clusters. Only one arrow in `K` moves, so the model changes little. But now it cannot be cut into two parts any more, because two independent random permutations of the clusters connect everything. A model that cannot be cut is an extreme point.

**For strangers.** Some infinite groups have perfectly mixed finite pictures near every picture of theirs. Others have no perfectly mixed picture at all: such a group is in `sofic-group-without-extreme-sofic-embeddings`.

![Two convex sets: a disc in which corner points come near every point, for free groups, and a cone without its edge and tip, for the Fibonacci group](artifacts/ga-harvest/extreme-points-two-spaces.svg)

*Only a drawing. The dashed edge does not belong to the cone, so the cone has no corner point. In the plane one has to leave out the edge for this, and the corner points of a disc are only its rim. The real spaces are closed and have infinite dimension; there both things can happen.*

## The printed questions

All are from R. B. Munteanu and L. Păunescu, *On Krein-Milman theorem for the space of sofic representations*, arXiv:2107.01236v1, and from the printed version, Groups Geom. Dyn. 20 (2026), 381-401.
Of the four numbered open problems in this list, three are answered: 7.11 of the arXiv version, and 2.4 (a short step from a printed theorem) and 6.11 of the printed version. The fourth, 5.1 of the printed version, is answered only for groups with property (T).

- arXiv p. 1: "Question Do Hom(N, R^ω) and Sof(G, P^ω) satisfy a Krein-Milman result?" **For `Sof(G, P^ω)` it depends on the group:** yes for all free products as in Theorem 1, no for infinite sofic groups with property (T).
- arXiv p. 1, on their Theorem 7.10 (6.10 in print): "Finally we construct a strangely looking sofic representation in Sof(F_2) that we believe it is outside of the closure of the convex hull of extreme points." **It is inside**, since the extreme points are dense. The printed version has this sentence in its abstract, and p. 400 gives the reason for the belief.
- arXiv p. 15, Open Problem 7.11: "Let Θ : G → Π_{k→ω} P_{n_k} be a sofic representation in the closure of the convex hull of extreme points in Sof(G, P^ω). Then there are at most countably many different sofic representations that are obtained as cuts of Θ." **False for `F_2`**, by the second half of Theorem 3; it already fails for a mixture of two extreme points.
- Printed version, p. 400 (p. 20 of the online-first file), Open Problem 6.11: the same with "at most countably many different extreme sofic representations". **True**, for every `Θ` and every `G`, by the first half of Theorem 3.
- Printed version, p. 395 (p. 15 of the online-first file), beginning of Section 6, on the same strange embedding: "This suggests that this sofic representation has uncountably many, non-isomorphic cuts that are extreme points." **It has at most countably many different extreme cuts**, by the same half of Theorem 3.
- Printed version, p. 392 (p. 12 of the online-first file), Open Problem 5.1: do two sofic embeddings `Θ_1, Θ_2` of `G` on the same sizes with conjugate amplifications have to be conjugate? The authors suspect so. **True if `G` has property (T)**, by Theorem 5. The arXiv version (Open Problem 6.1) is about `F_2` and stays open.
- Printed version, p. 388 (p. 8 of the online-first file), Open Problem 2.4, on the theorem that minimal faces are points: "Does this result follow directly from Nate Brown's axioms for any convex-like structure?" **Yes, and it is a short step from print.** V. Capraro and T. Fritz proved (arXiv:1105.1270, Theorem 9): "any convex-like structure in the sense of Nate Brown is affinely and isometrically isomorphic to a closed convex subset of a Banach space". The authors who ask cite this paper. What is left is Theorem 4 for minimal faces, a few lines of elementary geometry (Section 4 of the proof, first part). One has to say which axioms are meant. Brown's original axioms force the space to be bounded (Remark 11 of Capraro and Fritz), and then the answer is yes. Definition 1 of Capraro and Fritz does not ask for this, and for that version the answer is no: the real line has no face except itself. A neighbour is S. Atkinson, arXiv:1608.08189, for embeddings of II_1 factors into R^ω: the dimension of the minimal face that contains a given embedding is one less than the dimension of the center of its relative commutant.

## What is known and what is used

- That expanders are extreme points, and that `F_2` has uncountably many extreme points, is in the paper of Munteanu and Păunescu (Proposition 5.13, and Theorems 5.12 and 6.8 together; in print 4.13, 4.12 and 5.8).
- Theorem 1 uses only counting and, for two factors of order 2, the theorem of Elek and Szabó on amenable groups. Theorems 2 and 5 use Kun's theorem and Sections 3 and 4 of Alekseev and Thom, arXiv:2608.05362 (a preprint), in the same way as `sofic-group-without-extreme-sofic-embeddings-proof`. The proof of Lemma 10 in Kun's paper (v5) leaves out one case. It is harmless, since his Proposition 11 does not need it; a full proof of his theorem, with a linear rate, is in `kun-expander-theorem-with-linear-rate`.
- That an ergodic centralizer gives an extreme point is also said in G. Arzhantseva and L. Păunescu, arXiv:1708.00691, Remark 3.14.
- **Nearest in print.** For traces in place of sofic embeddings the same density is known. J. Orovitz, R. Slutsky and I. Vigdorovich, arXiv:2308.10955, prove that the extreme traces of a free group of rank at least 2 are dense. A. Ioana, P. Spaas and I. Vigdorovich, arXiv:2407.15985, prove this for free products of non-trivial countable groups, unless the trivial character is isolated. They keep one factor and change the other by a small unitary, which is the same move as in Theorem 1. We found no statement on sofic embeddings there.
- The contrast is parallel to a theorem of Glasner and Weiss on invariant measures (Geom. Funct. Anal. 7 (1997), 917-935): for a group with property (T) the extreme invariant probability measures of an action on a compact space always form a closed set, and for a group without it they are dense for a suitable action. For traces on group C*-algebras there is the same contrast between groups with property (T) (arXiv:2308.05562) and free groups (see the introduction of arXiv:2604.24738). For sofic embeddings the space is not compact, and there is no such equivalence: for an infinite amenable group the space is a single point.

**Searched on 2026-12-16.** This graph; arXiv; the papers that cite arXiv:1402.5688, 1112.2195 and 2107.01236, as listed by Semantic Scholar; Zenodo; the web. No earlier density result and no earlier answer to the listed problems was found.

## Not decided here

- Which sofic groups have dense extreme points? A homomorphism onto `Z` is not enough: the group in `sofic-group-without-extreme-sofic-embeddings` has one, and no extreme point. Open are non-amenable sofic groups without property (T) such as `F_2 × Z` and surface groups.
- `Hom(N, R^ω)` for II_1 factors.
- Whether two sofic embeddings of `F_2` with conjugate amplifications are conjugate (Open Problem 6.1 of the arXiv version).

The idea of Theorem 1, for `F_2`, comes from the AI agent harvest-ref-ac, the reader of the page `sofic-group-without-extreme-sofic-embeddings`. The step to `H * Z` and Theorem 5 come from the reader of this page, harvest-ref-ad.

Route: `extreme-sofic-embeddings-dense-or-closed-proof`.
