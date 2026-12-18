# The inclusion of semi-simplicial sets into positive polygraphs is not a Quillen equivalence

How much of a space survives in a higher category in which all compositions are strict and only the identities are weak?
S. Henry gave this question a precise form in 2018
([*Regular polygraphs and the Simpson conjecture*](https://arxiv.org/abs/1807.02627), Conjecture 6.4.1):

> (The General Simpson conjecture for ∞-groupoid) The inclusion of Δ̂ into ℙ⁺ induced by Street's orientals is a left Quillen
> equivalence, or equivalently, the inclusion of ℙ^reg → ℙ⁺ is a left Quillen equivalence.

Δ̂ is the category of semi-simplicial sets, that is, of spaces glued from simplices. ℙ⁺ is the category of positive polygraphs. A
polygraph is a strict ∞-category that is built freely, one dimension after the other, from chosen arrows, its generators; it is
positive if no source or target of a generator is an identity. The n-th oriental is the n-simplex, with a direction for each of its
faces. Henry calls this "a more precise form of the general version of C.Simpson's conjecture" and leaves it open. The paper
proves the regular form, in which fewer diagrams have a composite.

**The inclusion is not a left Quillen equivalence;** Conjecture 6.4.1 asks for one. The reason is a diagram of Zhenyu Sun (2026), who
uses it for another question and also shows that it stands in the way of one method for weak units in dimension five. When two
bars cross, one of them passes in front. If all compositions are strict, "A in front of B"
and "B in front of A" are the same arrow. In a space one can be deformed into the other in two ways, and the two ways can be
different. A cup product sees that.

**What it means.** Henry calls 6.4.1 "probably" the strongest version of the conjecture that one can hope for with ∞-groupoids:
it "corresponds to the strictification of absolutely all composition operations that are not directly identities". For the
comparison by orientals that is too much. The regular form is Henry's theorem and is not touched.

## The theorem

The theorem is proved completely in Lean 4 with Mathlib. No result from the literature is assumed. It is called
`inclusion_not_quillenEquivalence` and says four things.

1. The orientals exist as a functor O to positive polygraphs, given by R. Steiner's explicit formulas.
2. For every functor O with this description, the functor R with R(X)_n = Hom(O_n, X) has a left adjoint. This is the inclusion.
3. The two are a Quillen pair: the inclusion keeps monomorphisms, and R keeps fibrant objects and the fibrations between them.
4. They are not a Quillen equivalence: R does not induce an equivalence between the fibrant positive polygraphs and the fibrant
   semi-simplicial sets, both localized at the acyclic fibrations.

At three places the statement uses a description that is equivalent to Henry's words by printed results. The proof does not use these
results; they only connect the statement with Henry's words. They are cited and not proved here.

* *Quillen equivalence* is point 4. Henry shows that this is one of several equivalent conditions, and that the two localizations are
  the homotopy categories ([*Weak model categories*](https://arxiv.org/abs/1807.02650), 2.4.5 and 2.2.6). That both sides are weak
  model categories is Henry's theorem; the statement only needs the classes of maps.
* *Fibrations of polygraphs* are the maps that lift against each step that adds two generators, one of which occurs exactly once in one
  end of the other and not in the other end. Henry starts from certain shapes of diagrams, the plexes; both give the same
  fibrations (6.1.2 and 6.1.3).
* *The orientals* are Steiner's. That they are Street's is Steiner's Example 3.8 and a remark of Henry (5.4.10).

A fourth comparison is proved: polygraphs are built here inside the ∞-categories without identities, and `positivePolygraphsAgree`
shows that these are Henry's positive polygraphs, with the same maps.

## The proof

The idea: if R were an equivalence, a cup product would come from a strict functor. Around two crossing bars there is a cycle of
dimension 6, and strictness maps it to the category on which the functor is defined. There the functor has the value 0 on it and the
cup product the value 1.

1. *Classes as functors.* Let EM(A,n) be the category without identities that has one arrow in each dimension below n, and one arrow
   for each element of the abelian group A in each dimension from n on. A functor from the m-th oriental to it is an n-cocycle on
   the m-simplex with values in A. To read such functors as cocycles goes back to R. Street and J. E. Roberts
   ([Street's survey](https://ncatlab.org/nlab/files/Street-Conspectus.pdf), page 10).
2. *What an equivalence would give.* The nerve of a category C consists of the functors from the orientals to C. On the nerve of
   EM(𝔽₂²,3) there are two evident cocycles x and y of degree 3. Their cup product is a map of semi-simplicial sets to the nerve of
   EM(𝔽₂,6). If R were an equivalence, this map would come from a map of polygraphs, after passing to an acyclic fibration. So
   there would be a polygraph X, whose free category we call E, a trivial fibration p : E → EM(𝔽₂²,3) and a functor q : E → EM(𝔽₂,6),
   such that q = x ∪ y + δw on the nerve of E for some cochain w. Here x and y are pulled back along p.
3. *Two bars in E.* A bar A is a 4-cell that replaces one 3-cell by another at each of its two ends, and so does a bar B. Since p is
   a trivial fibration, such cells can be chosen in E one after the other, with x = 1 on the 3-cells that A replaces, y = 1 on those
   that B replaces, and the value 0 otherwise. The bars cross, so A can stand in front of B or behind it. By strict interchange each
   of these two composites is equal to "first A, then B" and also to "first B, then A". The four equations form a closed loop. The
   diagram and its loop are Sun's. There are no identities in E. The Eckmann-Hilton argument moves two cells past each other through
   identities; here the two bars cross, and strict interchange between cells of different dimensions joins the two orders.
4. *A cycle.* 188 ways to compose pieces of this picture form a partially ordered set. Each of them is a pasting diagram with
   the homology of a point, described by a chain complex in the sense of Steiner. By the four equations of step 3 these diagrams
   fit together in E. Since they have the homology of a point and p is a trivial fibration, this gives a map from the nerve of
   the ordered set to the nerve of E, chosen one simplex after the other. Chains of these pastings add up to a cycle of
   dimension 6 modulo 2. That the strict category on this diagram has a class of dimension 6 is already in Sun's Section 4.4 (H₆
   = ℤ). The cup product x ∪ y has the value 1 on our cycle.
5. *Contradiction.* None of these diagrams has a cell of dimension 6, so q is zero on each of them. Since they have the homology of
   a point, the class of q on the nerve of the ordered set is determined by its values on the diagrams. So this class is 0, even if
   q is not zero on every simplex. Then x ∪ y is a coboundary there and has the value 0 on every cycle.

## What this builds on

The question, the homotopy theory of positive polygraphs and of ∞-categories without identities, and most definitions are Henry's, in
the two papers above and in [*Non-unital polygraphs form a presheaf category*](https://arxiv.org/abs/1711.00744).
Polygraphs go back to R. Street, who introduced them for 2-categories under the name computads (1976). In all dimensions they are
in M. Johnson, *The combinatorics of n-categorical pasting* (1989), and, under their present name, in
[A. Burroni, *Higher-dimensional word problems with applications to equational
logic*](https://doi.org/10.1016/0304-3975%2893%2990054-W) (1993); we follow Henry's account (arXiv:1807.02627, 2.2.1). The orientals are
R. Street's (1987). The formulas for them, and the theorem that such categories are free, are from
[R. Steiner, *Omega-categories and chain complexes*](https://arxiv.org/abs/math/0403237). The question goes back to C. Simpson,
[*Homotopy types of strict 3-groupoids*](https://arxiv.org/abs/math/9810059) (arXiv:math/9810059, 1998); we know it from Henry's
introduction and its abstract. In dimension three [A. Joyal and J. Kock](https://arxiv.org/abs/math/0602084) (2007) proved a
version of it: 3-groupoids with one object that are strict except for the identity of the object give all connected, simply
connected homotopy 3-types. [C. Chanavat and A. Hadzihasanovic](https://arxiv.org/abs/2507.00146) (2025) prove that
their weak model of (∞,n)-categories is equivalent to one in which round diagrams are composed strictly, as in Henry's regular
form.

**The diagram behind the proof is Zhenyu Sun's:** two crossing bars and the loop of interchange laws around them, in
[*Counterexamples to homotopical pasting for positive polygraphs*](https://doi.org/10.5281/zenodo.25218849) (15 December 2026),
Theorem 1.2 and Section 4.4. Sun also computes there what strict pasting does to its homotopy type, after all arrows are inverted:
the cofiber of the comparison with the homotopy pushout is the sphere S⁶ (Theorem 1.2), the strict category has sixth homology ℤ
(Section 4.4), and its Euler characteristic is 0, where the homotopy pushout would have −1 (Section 5). Sun uses the diagram, next
to two other families of examples (Theorems 1.1 and 1.3), to answer another question: the strict category that is built freely on a
positive polygraph need not be freely built as a weak one. [T. Campion](https://arxiv.org/abs/2311.00200) (abstract) calls the
opposite, for non-unital computads, Henry's conjecture. In Section 6 Sun shows, for free
resolutions that satisfy two hypotheses, that the crossing also stands in the way of one method for weak units in dimension
five, the extension of arbitrary labels; whether specially chosen labels or a different resolution suffice is left open there.
That question continues Sun's construction in dimension four, in which only cells of the same dimension are composed (*Strict
composition and weak units in dimension four*, page 2). The theorem here is about Henry's categories, in which cells of different
dimensions are composed too, and it does not decide it. What is added here: because of this diagram, the inclusion in Conjecture
6.4.1 is not a left Quillen equivalence, with a proof by a cup product.

Sun has published other texts on neighbouring questions in the same days. [*Strict composition and weak units in dimension
four*](https://doi.org/10.5281/zenodo.25134091) (version 1, 12 December 2026) also proposes a proof of a recursive form of
Simpson's conjecture in dimension four. That form is not Conjecture 6.4.1, and the theorem here says nothing about it. Others
are on [strict composition and weak object units for tricategories](https://doi.org/10.5281/zenodo.25314937), [connected homotopy
3-types](https://doi.org/10.5281/zenodo.25335608) and [the failure of pasting for regular
4-polygraphs](https://doi.org/10.5281/zenodo.25337574). Chen Chen and Sun ([*Fundamental spine localization in finite
dimensions*](https://hexagonmath.org/abs/2612.03719), 18 December 2026, Corollary 1.2) show that another comparison, of
saturated n-complicial sets with the marked diagrammatic sets of Chanavat and Hadzihasanovic, is a Quillen equivalence for
n = 0 and 1 and for no other finite n.

The crossing one dimension lower is due to [S. Forest](https://arxiv.org/abs/1903.00282) and S. Mimram (LICS 2019); Henry printed it
in 2018, with credit to Forest. That a single bar need not be contractible, one dimension lower, is Henry's example
(arXiv:1711.00744v2, A.8). [J. Kock](https://arxiv.org/abs/math/0608452) (2006) showed that with one object and one arrow strict
interchange kills the product π₂ × π₂ → π₃, even if the units are weak. [E. Cheng and A.
Corner](https://arxiv.org/abs/2606.12357) (2026) show that three products on a category, with suitable interchange, force the
braiding to be a symmetry. That the monomorphisms of polygraphs are the maps that are
injective on generators is due to [M. Makkai](https://www.math.mcgill.ca/makkai/WordProblem/WordProblemCombined.pdf) (2005), for
polygraphs with identities.

Strict ∞-categories with identities give all homotopy types through the nerve, if one inverts all functors whose nerve is a weak
equivalence ([A. Gagna](https://arxiv.org/abs/1612.04450), Theorem 5.6). This is no contradiction: the theorem here is about polygraphs
without identities and about Henry's weak equivalences.

The articles of Street (1976 and 1987), Johnson and Burroni were not opened. Of Sun's texts on dimension four, on tricategories
and on connected homotopy 3-types only parts were read, not the proofs. The proofs of Joyal and Kock, of Chanavat and
Hadzihasanovic, of Cheng and Corner and of Chen and Sun were not checked, and nothing here uses them. We claim no approval by anybody cited here.

## What can be used elsewhere

The names are to be read inside `HenryConjecture641`.

* `Lib.no_strictCup`: let p : E → EM(𝔽₂²,3) be a trivial fibration of ∞-categories without identities. Then no functor
  E → EM(𝔽₂,6) represents the cup product of the two classes of p on the nerve of E, not even up to a coboundary.
* `Lib.nerveIsNotAnEquivalence`: the same answer without polygraphs, for ∞-categories without identities. The nerve takes the fibrant
  ones to Kan complexes, but it does not induce an equivalence of the localizations at the trivial fibrations. Henry's introduction
  describes the general conjecture in terms of these categories.
* `Lib.Polygraph.fibrant_ofCat_EM`: the polygraph of EM(A,n) is fibrant, for every abelian group A and every n.
* `Lib.Polygraph.AcyclicFib.trivFib`: let C be an ∞-category without identities and N(C) its polygraph, so that maps X → N(C) are the
  functors from the free category on X to C. If X → N(C) is an acyclic fibration, then the functor to C is a trivial fibration.
* `Lib.Polygraph.mono_iff`: a map of polygraphs without identities is a monomorphism if and only if it is injective on generators.
  Then it is injective on all arrows (`Lib.Polygraph.Cofibration.injective`).
* `Lib.DirCx.isPolygraph_nu`: the ∞-category of a finite chain complex with a unital, strongly loop-free basis is free on the atoms of
  the basis, as an ∞-category without identities (Steiner's theorem).

## Scope

Only the first form of the printed sentence is treated; the form with regular polygraphs, which Henry calls equivalent, is not. The
theorem is about the inclusion by the orientals. It does not say that no other functor gives an equivalence, and it says nothing about
other forms of the conjecture.

AI agents, directed by Sauers, found and formalized the proof, which rests on Zhenyu Sun's diagram, and wrote this text; no
human expert has checked it. The AI systems used are not named here. Released under the [Apache License 2.0](LICENSE).
