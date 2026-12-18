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

**The inclusion is not a left Quillen equivalence;** Conjecture 6.4.1 asks for one. The reason is a picture. When two bars cross, one
of them passes in front. If all compositions are strict, "A in front of B" and "B in front of A" are the same arrow. In a space
one can be deformed into the other in two ways, and the two ways can be different. A cup product sees that.

## The theorem

`inclusion_not_quillenEquivalence` says four things.

1. The orientals exist as a functor O to positive polygraphs, given by R. Steiner's explicit formulas.
2. For every functor O with this description, the functor R with R(X)_n = Hom(O_n, X) has a left adjoint. This is the inclusion.
3. The two are a Quillen pair: the inclusion keeps monomorphisms, and R keeps fibrant objects and the fibrations between them.
4. They are not a Quillen equivalence: R does not induce an equivalence between the fibrant positive polygraphs and the fibrant
   semi-simplicial sets, both localized at the acyclic fibrations.

At three places the statement uses a description that is equivalent to Henry's words by printed results. These results are cited and
not proved here.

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
   the m-simplex with values in A.
2. *What an equivalence would give.* The nerve of a category C consists of the functors from the orientals to C. On the nerve of
   EM(𝔽₂²,3) there are two evident cocycles x and y of degree 3. Their cup product is a map of semi-simplicial sets to the nerve of
   EM(𝔽₂,6). If R were an equivalence, this map would come from a map of polygraphs, after passing to an acyclic fibration. So
   there would be a polygraph X, whose free category we call E, a trivial fibration p : E → EM(𝔽₂²,3) and a functor q : E → EM(𝔽₂,6),
   such that q = x ∪ y + δw on the nerve of E for some cochain w. Here x and y are pulled back along p.
3. *Two bars in E.* A bar A is a 4-cell that replaces one 3-cell by another at each of its two ends, and so does a bar B. Since p is
   a trivial fibration, such cells can be chosen in E one after the other, with x = 1 on the 3-cells that A replaces, y = 1 on those
   that B replaces, and the value 0 otherwise. The bars cross, so A can stand in front of B or behind it. By strict interchange each
   of these two composites is equal to "first A, then B" and also to "first B, then A". The four equations form a closed loop.
4. *A cycle.* 188 ways to compose pieces of this picture form a partially ordered set. Each of them is a pasting diagram with the
   homology of a point, described by a chain complex in the sense of Steiner. By the four equations of step 3 these diagrams fit
   together in E. Since they have the homology of a point and p is a trivial fibration, this gives a map from the nerve of the
   ordered set to the nerve of E, chosen one simplex after the other. Chains of these pastings add up to a cycle of dimension 6
   modulo 2. The cup product x ∪ y has the value 1 on it.
5. *Contradiction.* None of these diagrams has a cell of dimension 6, so q is zero on each of them. Since they have the homology of
   a point, the class of q on the nerve of the ordered set is determined by its values on the diagrams. So this class is 0, even if
   q is not zero on every simplex. Then x ∪ y is a coboundary there and has the value 0 on every cycle.

## What this builds on

The question, the homotopy theory of positive polygraphs and of ∞-categories without identities, and most definitions are Henry's, in
the two papers above and in [*Non-unital polygraphs form a presheaf category*](https://arxiv.org/abs/1711.00744). The orientals are
R. Street's (1987). The formulas for them, and the theorem that such categories are free, are from
[R. Steiner, *Omega-categories and chain complexes*](https://arxiv.org/abs/math/0403237).

The diagram of the two crossing bars and its loop of interchange laws are in print:
[Z. Sun, *Counterexamples to homotopical pasting for positive polygraphs*](https://doi.org/10.5281/zenodo.25218849) (15 December
2026), Theorem 1.2 and Section 4.4. Sun uses them to show that free strict categories without units need not be free as
weak ones. What is added here is the cup product and the consequence for Conjecture 6.4.1. The crossing one dimension lower is due to
[S. Forest](https://arxiv.org/abs/1903.00282) and S. Mimram (2019); Henry printed it with credit to Forest.
[J. Kock](https://arxiv.org/abs/math/0608452) showed that with one object and one arrow strict interchange kills the product
π₂ × π₂ → π₃, even if the units are weak. That the monomorphisms of polygraphs are the maps that are injective on generators is due to
[M. Makkai](https://www.math.mcgill.ca/makkai/WordProblem/WordProblemCombined.pdf) (2005), for polygraphs with identities.

Strict ∞-categories with identities give all homotopy types through the nerve, if one inverts all functors whose nerve is a weak
equivalence ([A. Gagna](https://arxiv.org/abs/1612.04450), Theorem 5.6). This is no contradiction: the theorem here is about polygraphs
without identities and about Henry's weak equivalences.

Street's article was not opened. We claim no approval by anybody cited here.

## What can be used elsewhere

The names are to be read inside `HenryConjecture641`.

* `Lib.no_strictCup`: let p : E → EM(𝔽₂²,3) be a trivial fibration of ∞-categories without identities. Then no functor
  E → EM(𝔽₂,6) represents the cup product of the two classes of p on the nerve of E, not even up to a coboundary.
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

AI agents, directed by Sauers, found and formalized the proof and wrote this text; no human expert has checked it. The AI systems used
are not named here. Released under the [Apache License 2.0](LICENSE).
