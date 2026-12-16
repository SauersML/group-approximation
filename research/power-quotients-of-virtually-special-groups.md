---
rg: 2
id: power-quotients-of-virtually-special-groups
kind: claim
title: "In a virtually special hyperbolic group, torsion allowed, killing all sufficiently high powers of elements that generate their maximal elementary subgroups gives a virtually special hyperbolic group"
---

A hyperbolic group is *virtually special* if a finite-index subgroup is the fundamental group of a compact special cube complex; equivalently (Agol; Bergeron–Wise) if it acts properly and cocompactly on a CAT(0) cube complex. For an element `h` of infinite order let `E(h)` be the maximal virtually cyclic subgroup that contains `h`.

**Theorem.** Let `G` be a non-elementary virtually special hyperbolic group, and let `h_1,...,h_r ∈ G`, `r ≥ 1`, have infinite order, with `E(h_i) = ⟨h_i⟩`, and `⟨h_i⟩` not conjugate to `⟨h_j⟩` for `i ≠ j`. Let `Q ⊂ G` be finite. There is `n_0` such that for all `n_1,...,n_r ≥ n_0` the quotient `Ḡ = G/⟨⟨h_1^{n_1},...,h_r^{n_r}⟩⟩` has the following properties.

1. `Ḡ` is a non-elementary virtually special hyperbolic group.
2. `G -> Ḡ` is injective on `Q`, its kernel is torsion-free, and the image `h̄_i` of `h_i` has order `n_i`.
3. Suppose that `C_G(g) = ⟨g⟩` for every `g ≠ 1` of finite order in `G`. Then every element `ḡ ≠ 1` of finite order in `Ḡ` is conjugate to an element of some `⟨h̄_i⟩` or is the image of an element of `G` of finite order. In the first case `C_Ḡ(ḡ)` is conjugate to `⟨h̄_i⟩`, in the second case `C_Ḡ(ḡ) = ⟨ḡ⟩`.

If `G` is torsion-free, `E(h) = ⟨h⟩` says that `h` is not a proper power.

**What was known.** For torsion-free `G` property 1 is due to Wise: Corollary 5.53 in his manuscript *The structure of groups with a quasiconvex hierarchy* (29 October 2012; the numbers in the book of 2021 are different) says that, for a compact nonpositively curved cube complex with hyperbolic fundamental group `G` and all large `n_i`, the group `Ḡ` acts properly and cocompactly on a CAT(0) cube complex; now apply Agol's theorem. For free products of cubulable groups, with torsion, and `h_i` not conjugate into a factor it follows from Martin–Steenbock (arXiv:1409.3678). For general `G` with
torsion and for `n_i` in the multiples of a suitable number, property 1 is a case of Wise's malnormal special quotient theorem (see Agol–Groves–Manning, arXiv:1405.0726, Theorem 2.7, Corollary 2.8). But this does not give quotients in which `h̄_i` has prime order. Wise says in his ICM survey of 2014 (after Problem 13.16) that for malnormal cyclic subgroups the answer to the corresponding question is positive, without a proof there. For general `G` with torsion and all large `n_i` we found no earlier proof. This is needed when one kills powers again and again, as in `lef-torsion-monsters-with-unbounded-primes`.

**Related questions.** Wise's Conjecture 14.28 in the same manuscript predicts such a statement for all "independent" elements of a virtually special hyperbolic group; see `wise-large-powers-conjecture-with-torsion` for the case with torsion. Agol (ICM 2014, Problem 14) and Wise asked for a similar statement for general quasiconvex subgroups in place of `⟨h_i⟩`; the answer is no by Lubotzky–Manning–Wilton (arXiv:1702.08200).
