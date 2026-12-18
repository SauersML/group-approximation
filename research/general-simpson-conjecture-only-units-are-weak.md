---
rg: 2
id: general-simpson-conjecture-only-units-are-weak
kind: claim
root: true
title: "Question: is every weak higher category equivalent to one in which all compositions are strict and only the identities are weak?"
---

**A written proof of 17 December 2026 says no, for spaces, in the form stated below:** `whitehead-products-vanish-with-strict-interchange`. If all compositions are strict and only the units are weak, every Whitehead product `pi_3 x pi_3 -> pi_5` is zero, and in
`S^3 v S^3` it is not. The first obstruction we know lies in `pi_5`. *Status:* AI proof; AI readers found it correct, no human expert has checked it, and as a whole it is not in Lean. *In Lean:* a second proof, with a cup product instead of the Whitehead product. It shows: the inclusion of semi-simplicial sets into the positive polygraphs, given by the orientals, is the left adjoint in a Quillen pair, and it is not a left Quillen equivalence (`conjecture641IsFalse` in `GroupApproximation/StrictCat/Poly/ConjectureFails.lean`, without further hypotheses). Conjecture 6.4.1, in its first form, asks for one. The definitions in Lean differ from the printed ones in four places. One is proved to make no difference: positive polygraphs are defined inside the categories without identities (`positivePolygraphsAgree`). The other three: Quillen equivalence is stated through the homotopy categories, fibrations of polygraphs through a different set of maps, and the orientals are R. Steiner's. That these three mean the same is cited from printed results, not proved in Lean. The second form, with regular polygraphs, is not treated in Lean. An AI reader compared the statement and its definitions with the printed ones; no human expert has checked it. Of the written proof itself, Lean has the equations of the two crossing bars (`GroupApproximation/StrictCat/TwoBars.lean`). The question still counts as open here until the search for earlier work is finished. *Credit:* the diagram behind the proof, and its loop, are in print: Zhenyu Sun, *Counterexamples to homotopical pasting for positive polygraphs*, Zenodo 25218849, 15 December 2026, Theorem 1.2 and section 4.4. Sun also computes there what strict pasting does to the homotopy type of the diagram, and uses it to answer another question: the strict category that is built freely on a positive polygraph need not be freely built as a weak one. Sun is working on neighbouring questions at the same time: weak units in dimension four (Zenodo 25134091, 12 December 2026), connected homotopy 3-types (Zenodo 25335608, 17 December 2026) and pasting in regular 4-polygraphs (Zenodo 25337574, 17 December 2026). What is added here: the loop is a Whitehead product, and the consequence for Henry's Conjecture 6.4.1. We have found neither in print so far. For `(infinity,n)`-categories with `n >= 2` see also `only-weak-units-fails-for-infinity-two-categories`, which has a hypothesis on weak units in its statement.

**Not decided: Simpson's own two conjectures.** The question goes back to C. Simpson, 1998 (*Homotopy types of strict
3-groupoids*, arXiv:math/9810059), whose definition makes fewer compositions strict than the form below. The precise form below is S. Henry's (*Regular polygraphs and the Simpson conjecture*,
arXiv:1807.02627, 2018, Conjecture 6.4.1, "the general Simpson conjecture").

**In plain words.** Arrows can be composed, arrows between arrows too, and so on. In nature the rules, such as `(ab)c = a(bc)`, hold only
up to a further arrow, and those further arrows obey rules up to further arrows, without end. One cannot simply demand all the rules as
equations: then most shapes of spaces are lost, from dimension three on. The hope was that the whole trouble comes from doing
nothing. If "do nothing" is only required to be neutral up to a further arrow, every other rule can be an equation.

**Statement for spaces.** A *non-unital infinity-category* is a globular set with all compositions `x #_i y` (for `x`, `y` of any dimensions
above `i` whose `i`-dimensional target and source agree), strictly associative and strictly satisfying the interchange laws, and with no
identities. Let `P+` be the category of polygraphs (free such objects, built by attaching cells) with Henry's weak model structure: the
cofibrations are the inclusions, and the fibrant objects are those in which every equation "one cell unknown" has a solution up to a cell
of the next dimension, which gives weak units and weak inverses. *The inclusion of semi-simplicial sets into `P+` by Street's orientals is
a Quillen equivalence.* So these objects would describe exactly the homotopy types of spaces.

**Statement for categories.** The same for `(infinity,n)`-categories, where the cells above dimension `n`, and the units, are marked as
invertible.

## Why this form

There are several forms, because it is not clear what a category without units is. This one makes strict everything that is not itself an
identity, whiskering included, so it is the strongest. It has one test that all agree on: when strict units are added, one gets the usual
strict infinity-categories. A form that makes fewer compositions strict, the *regular* one, is a theorem for spaces.

## What is known

- Strict units and strict everything: false. Strict infinity-groupoids do not give the homotopy type of the 2-sphere in dimension three
  (Simpson 1998; the classical argument is that of Eckmann and Hilton).
- **Dimension three.** A. Joyal and J. Kock, *Weak units and homotopy 3-types*, 2006 (arXiv:math/0602084): 3-groupoids with one object, strict
  except that the object has only a weak unit, describe all connected, simply connected 3-types. They call this a version of Simpson's
  conjecture in dimension three. Two preprints by Z. Sun of 17 December 2026 go further. *Weak units and connected homotopy 3-types*,
  Zenodo 25335608, states that every connected 3-type has a model with one object, in which only the unit at that object is weak. *Strict composition and weak object units for tricategories*, Zenodo 25314937,
  states that every tricategory is triequivalent to one with strict composition, in which only the units at objects are weak. By their
  introductions, neither settles Simpson's conjectures, which also compare the maps. None of this conflicts with the proof named at the
  top, whose obstruction lies in `pi_5`. We have read only the abstracts and introductions, of Joyal and Kock only the abstract.
- **Regular form.** Only diagrams that are topological balls, with a sphere as boundary, get a strict composite; whiskering and horizontal
  composition do not. For infinity-groupoids: Henry 2018. For `(infinity,n)`-categories: C. Chanavat and A. Hadzihasanovic,
  *Semi-strictification of (infinity,n)-categories*, 2025 (arXiv:2507.00146), for their diagrammatic model. That this model describes the usual `(infinity,n)`-categories is not proved for `n > 0` (Introduction there); Chanavat conjectures that it is a localization of them, trivial for `n <= 3` (arXiv:2603.22242, Introduction). From dimension 4 on, free weak and free strict differ also for regular polygraphs: Z. Sun, *Failure of homotopical pasting for regular 4-polygraphs*, Zenodo 25337574, 17 December 2026, Theorem 1.1.
- **Compositions of cells of equal dimension, dimension four.** Z. Sun, *Strict composition and weak units in dimension four*, Zenodo 25134091, 12 December 2026, states that weak four-categories with a set of 4-arrows for each boundary have such models: composition of cells of the same dimension is strict, units are weak (Theorem 1.1). "These operations do not include whiskering by a cell of smaller dimension", so this is nearer to Simpson's own form than to the one above. The paper also proposes a proof for the maps (Theorem 1.2) and so "addresses the four-dimensional case of Simpson's Conjecture 2 for the recursive interpretation used here". We have read the abstract and the introduction, not the proofs.
- The polygraphs without units form a presheaf category on the shapes of single cells, called plexes (Henry, *Non-unital polygraphs form a
  presheaf category*, arXiv:1711.00744). So no Eckmann-Hilton collapse happens in a free object.

## The wall between the regular and the general form

A single cell need not be contractible. Take two parallel 2-cells `a, a'` from `f` to `g` and two parallel 2-cells `c, c'` from `h` to `k`,
where `h`, `k` start at the end of `f`, `g`. One 3-cell from `a #_0 c` to `a' #_0 c'` fills the difference of two spheres that touch in a
point, and what remains has the homotopy type of a 2-sphere (Henry, 1711.00744, A.8). For balls one can send every cell to a point-like
space and everything fits, by contractibility. For general shapes the space of a cell must be chosen, dimension by dimension, and each
choice depends on ways to cut a diagram into pieces. Two ways differ by a chain of associativity and interchange laws, and nobody has
shown that a closed chain of such laws always acts trivially. In a category with units it does not: that is the braiding, and it is why the
fully strict version is false. So the wall is one question: *do closed chains of interchange laws, in all dimensions, act trivially on
diagrams without identities?* If yes, a realization functor exists. If some closed chain acts non-trivially, the general form is false.
**By the written proof named at the top, some closed chain acts non-trivially**: the one of two bars that cross, in dimension four. The diagram is in Z. Sun's preprint named there.

## Attempts

All of these were made before the proof named at the top was written. If it is right, those that aim at a proof for spaces cannot succeed as they stand; they are kept because they show where the difficulty sits. Nothing below is refereed. "Contractible" means equivalent to a point in Henry's weak model structure on `P+`.

- **Choose the space of each cell freely, dimension by dimension: fails** (17 December 2026). To attach a cell of dimension `n+1` one needs
  that the `(n-1)`-spheres given by pairs of parallel arrows do not depend on how the arrows are cut into pieces. What is already built up to
  dimension `n` controls homotopy groups only up to degree `n-2`, one too few, so the induction is circular. A good test for every later
  idea: the same argument would work with strict identities, where the conclusion is false. A proof has to use that boundaries are not identities.
- **Strict functors and cones: enough for a point only** (17 December 2026). A strict functor given on generating cells extends to all
  composites without any coherence. The cone is such a functor and shows that the terminal polygraph is contractible. For a space with
  something in `pi_n`, a cone twisted by that class would have to send two cells side by side to their product in both orders, so strictly
  it cannot exist. It would live if a functor that is lax for one composition, and strict for all others, is enough.
- **A closed chain of interchange laws as counterexample: found, but not here** (17 December 2026). The chain in the written proof has two bars, not three, see the top of this page. Rings of three and more bars are also in Z. Sun's preprint (Theorem 4.1). What follows is our earlier search, which missed it. For arrows of dimension at most three no
  candidate remains, because diagrams in the plane whose pieces are disjoint in pairs can be pulled apart together. In dimension four there is
  a candidate: three bars in space, each lying over the next in a circle. Each pair can be exchanged, the three cannot be separated at
  once, and the six exchanges form a closed chain that no single law fills. In the simplest such diagram everything is contractible, so
  the chain acts trivially. A counterexample needs such a chain inside a diagram that is itself not contractible, and in the cases we
  looked at the chain could be moved into a contractible part.
- **Use only contractible cells.** Polygraphs all of whose cells are contractible behave like spaces, by gluing. They
  include all regular ones, and also cells such as whiskered ones that are not balls. The difficulty moves to composites: two contractible
  cells one after the other can form a 2-sphere, for example from `a #_0 f` through a filler to `a' #_0 i`, where `i` goes from `f` to `f`. The
  conjecture for spaces would follow from this statement: *in the free category on a fibrant polygraph with contractible cells, any two
  parallel arrows of the same homotopy class are joined by an arrow.* Idea for a proof: replace a step from `w` to `w'` by two steps through a
  fixed filler of their common boundary, so that each closed chain breaks into chains inside contractible parts.
- **Reduce to homology.** Eilenberg-Mac Lane objects `K(A,n)` exist as strict categories, and a map from a cell `c` to one is an
  `n`-cocycle on `c`. If the inclusion of the coboundaries `B^n(-;A)` into the cocycles `Z^n(-;A)`, as presheaves on plexes, is an
  equivalence for all `A` and `n`, then the homology of `K(A,n)` in `P+` is the classical one, and Postnikov towers should give the conjecture.
  The two differ exactly on the cells with cohomology in degree `n`, so this is the same wall seen from the side of algebra.
  The case `n = 1` holds, for each group `G`, abelian or not (proof below, not read by anybody else). The first open case is `n = 2`, where cells such as
  Henry's example carry a class. There the statement can be reached for cells of dimension at most four by going through fillers; from
  dimension five on, arrows whose diagram is not contractible enter.
  *Proof for `n = 1`.* Each 1-cocycle on the diagram of an arrow is the coboundary of a function on 0-cells, unique up to one constant: diagrams
  are glued along connected diagrams, except that the two sides of a 2-cell meet in two points, where the cocycle condition of
  that cell gives agreement. So the presheaf `Z^1(-;G)` is the quotient of `E(c) = {functions from the 0-cells of c to G}` by the free action of `G`. The map from
  `E` to the terminal presheaf lifts against every `bd c -> c`, so `E` is contractible, and `Z^1(-;G)` is the homotopy quotient of a point by `G`.
- **Gluing and pullback: a reformulation** (17 December 2026). The conjecture for spaces holds if and only if colimits in the homotopy theory
  of `P+` are universal, that is, if what lies over a glued object is glued from what lies over the pieces. One reader
  found the written proof correct up to repairs that are now in the text: `simpson-iff-colimits-universal`. If the proof named at the top is right, these colimits are not universal.
- **Lift composites cell by cell: breaks** (17 December 2026). To prove that rule, take a composite `x = x1 # x2` in the base, each factor one cell in a
  context, and two parallel lifts of `x` that agree up to homotopy. Decompositions lift uniquely, because maps of `P+` send cells to cells. So over
  one cell in a context two parallel lifts differ in one cell only, and whiskering, which is invertible up to homotopy, gives an arrow between
  them. For two cells one must carry the arrow between the two lifts of `t(x1)` across `x2`. If the diagram of `t(x1)` is not contractible, that arrow
  need not be made of arrows over the single cells of `t(x1)`, and it does not pass through `x2`. It would live with this: *two lifts of a composite
  that are joined by an arrow are joined by one that can be moved across each further cell.*
- **Resolve one composition at a time: breaks** (17 December 2026). View `K(A,2)` as one object whose arrows form the strict semigroup `H = K(A,1)`, and
  resolve only the composition `#_0`, by cubes: glue cells `I^{k-1} @ H^k`, where `@` is the Gray product. The faces exist strictly, because
  `I @ (X x Y)` maps to `(I @ X) x (I @ Y)` through the two projections. But `H^k` is not free. If it is used as it is, the gluing does not compute the homotopy
  colimit. If it is replaced by free `Q(H^k)`, contracting the resolution needs a map `Q(H) x Q(H) -> Q(H x H)`, and only the opposite one exists.
  Nothing in the construction uses that units are weak, and with strict units the result would be false, so it cannot work as it stands. It
  would live if weak units give such a map up to coherent homotopy, that is, if the Gray product and the cartesian product agree in `M`.
