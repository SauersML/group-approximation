# The wall at exponent two

**The picture.** Between [hyperbolic groups](../thin-triangles.md) and groups with quadratic Dehn function there is no group at all. And exactly at
this gap nearly all decidability is lost.

Think of a finite presentation as a finite description of a space. Its Dehn function measures how much area is needed to fill
a loop of length `n`. If the area grows slower than `n^2`, the group is hyperbolic, and one algorithm solves the word problem
for all such groups. From `n^2` on, given a construction of Wagner, one cannot even decide whether the group is trivial, and
no other property of a large natural kind is decidable either. What remains is what one can read off without the word
problem, such as the abelianisation.

This is strange at first, because each single group behind the wall is tame. Its word problem is in NP, and one number `K`
with "area at most `K n^2`" would make everything about the word problem computable. But this number is hidden. It cannot be
computed from the presentation.

## Two questions

1. **Does nonpositive curvature help?** A *CAT(0) group* acts properly and cocompactly by isometries on a CAT(0) space. Its
   Dehn function is at most quadratic. So it lies behind the wall if one knows only the area, but there is much more
   geometry. *Is there one algorithm that solves the word problem for all CAT(0) groups, if only a finite presentation is
   given and it is promised that the group is CAT(0)?* Then it would also be decidable whether such a group is trivial.

   M. Bridson and H. Wilton write that the word problem is uniformly solvable in the class of CAT(0) groups
   ([arXiv:1003.5117](https://arxiv.org/abs/1003.5117), note after Corollary C). They give no proof and no reference there,
   and we have not found the argument. Two obvious attempts fail. Tables of approximate distances on balls lead to constants
   that have to work for all radii, so the constants stay as hidden as `K`. Shortening a loop at one fixed scale, with a
   bounded error, does not notice a large circle in a flat plane.

   For one large subclass we see an argument (a sketch, read by one AI agent): the fundamental groups of finite complexes of
   Euclidean simplices with nonpositive curvature. One can list these complexes. The edge lengths can be changed to algebraic
   numbers: for all shapes near a given one, closed geodesics of length less than `2π` in the links cross a bounded number of
   cells, so there nonpositive curvature is a condition by polynomials with rational coefficients, and by Tarski it has an
   algebraic solution nearby. Nonpositive curvature can be checked by an algorithm (M. Elder and J. McCammond, *CAT(0) is an
   algorithmic property*, [arXiv:math/0301056](https://arxiv.org/abs/math/0301056)). In such a complex a loop is nontrivial
   if and only if it can be deformed, with fixed base point, to a local geodesic of positive length, and a search finds it.
   Given only a presentation, one first searches for a complex in the list and an isomorphism. So these groups form one
   decidable list, and one finitely presented simple group contains them all.

   A general CAT(0) space is not given by finitely many numbers. So the question is: *what is a finite certificate for
   nonpositive curvature?*
2. **How hidden is `K`?** Let `K(N)` be the largest constant needed for the groups with quadratic Dehn function and a
   presentation of length at most `N`. *Answer, given an effective form of a theorem of Olshanskii:* it outgrows the busy
   beaver function, and every function that can be calculated from it. To recognise a quadratic Dehn function is harder than
   the halting problem: the set of these presentations is complete for `Σ^0_2`, the level of "this program lists only
   finitely many numbers" ([statement and proof](../../research/quadratic-dehn-recognition-is-sigma2-complete.md)). The
   idea came from the agents of the book project. *What is open:* the same two questions for groups that are promised to have
   more geometry, for example for CAT(0) groups. There one would like to calculate `K`.

## Definition

Let `𝒞` be a class of finitely presented groups. A problem is **solvable on `𝒞`** if some algorithm gives the right answer
for each finite presentation of a group in `𝒞`. The algorithm is told that the group lies in `𝒞`. It is not told why.

A **Markov property of `𝒞`** is a property that some group in `𝒞` has, while some other group in `𝒞` embeds in no group in
`𝒞` with this property. Examples: trivial, finite, abelian, amenable, free, torsion-free, hyperbolic, residually finite.

## First theorems

**All or nothing** (`killing-one-word-collapses-a-rel-hyperbolic-overgroup`). *Let `𝒞` be closed under free products and
under passing from a group to finitely presented groups hyperbolic relative to it. Then either the word problem is solvable
on `𝒞` by one algorithm, or no Markov property is solvable on `𝒞`.*

The proof is one construction. Given a group `Γ` and a word `c`, make every generator equal to a long product of conjugates
of `c`. If `c` is trivial, everything collapses. If `c` is not trivial, small cancellation shows that `Γ` survives, inside a
group that is hyperbolic relative to `Γ`. The collapse is an old idea of Rabin, and the version with small cancellation was
used by Coulon and Gruber for periodic groups. What is useful here is that it does not disturb the geometry.

**The wall** (`no-markov-property-is-decidable-at-quadratic-dehn-function`, given the construction in a preprint of Wagner).
*For `d ≥ 2`, no Markov property is solvable on the class of finitely presented groups with Dehn function at most `K n^d` for
some `K`. For `d < 2` these groups are hyperbolic, and the word problem and triviality are solvable.*

For `d ≥ 10` published theorems are enough (`adian-rabin-exponent-ten`). To reach `2` we use the construction of Wagner. It
turns a machine that recognises the relators of a group into a finitely presented group with small Dehn function that
contains the first one. We take a machine with two doors. The first lets one fixed long word through. The second lets one
generator through, but only if a given computer program halts. If the program does not halt, the second door has no effect,
and the Dehn function is quadratic. If it halts, the generator dies, and then everything does.

## One more problem

**Other walls.** Take another scale of finiteness or geometry: conjugator length, filling length, growth of the homological
Dehn function, distortion. Where is the wall for each? Is there a natural class with solvable word problem by one algorithm
that is not closed under relative hyperbolicity, and with some decidable and some undecidable Markov properties?

## Who can use it

- *Topology.* A closed manifold of dimension at least `4` can have any finitely presented group as fundamental group. Its
  Dehn function is the isoperimetric function of the universal cover. So a bound of the form "discs of area at most `K n^2`,
  for some `K`" does not make simple connectivity decidable. A bound with a known `K` does.
- *Complexity theory.* The classes are promise problems in which each instance is in NP and the advice is one number.
- *Computer algebra.* Programs that prove hyperbolicity search for a certificate. For quadratic Dehn functions there can be
  no complete system of certificates that also gives the constant.

## What was known

Rabin and Adian: no Markov property is decidable for all finitely presented groups. Coulon and Gruber: the same among groups
with `x^n = 1`, for suitable large `n` ([arXiv:1705.09651](https://arxiv.org/abs/1705.09651)). Gromov: Dehn functions below
`n^2` are linear. Olshanskii and Sapir: for quadratic Dehn functions the conjugacy problem can be unsolvable
([arXiv:1809.00280](https://arxiv.org/abs/1809.00280)), and the isomorphism problem is unsolvable
([arXiv:2012.10417](https://arxiv.org/abs/2012.10417)). Wagner: groups with quadratic Dehn function that contain infinite
torsion groups, and the general construction ([arXiv:2010.05381](https://arxiv.org/abs/2010.05381),
[arXiv:2509.17841](https://arxiv.org/abs/2509.17841)). On 2026-12-16 we searched the web, arXiv and Zenodo and found no
earlier statement of the two theorems above. We claim no priority.
