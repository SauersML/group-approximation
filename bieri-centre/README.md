# A group of type (FP)_∞ whose centre is not finitely generated

A group is of type (FP)_∞ if the trivial module ℤ over its integral group ring
has a resolution by finitely generated projective modules. This is a strong
finiteness property; for instance, such a group is finitely generated. R. Bieri
asked in 1980 whether the centre of such a group is always finitely generated.
The answer is no: for every prime number `p` there is a group of type (FP)_∞
whose centre is isomorphic to the additive group of ℤ[1/p].

**This is a short step from print.** H. Abels and K. S. Brown (1987) have, for every `n`, a
group of type F_n with centre ℤ[1/p]. S. Witzel and M. C. B. Zaremsky
([arXiv:1405.5491](https://arxiv.org/abs/1405.5491)) glue these groups into one group with
the help of Thompson's group F and show how to get type F_∞. If one never splits the first
and the last index in their construction, the centre ℤ[1/p] survives, and type F_∞ follows
from their Propositions 5.9 and 8.3 and Theorem 7.3. That gives even a stronger answer than
the theorem here, in about ten lines. We found nobody who had said it.

**What this package adds.** A proof, checked by Lean, that quotes none of these theorems. It
is for another group and for type (FP)_∞, the type in the question.

**What stays open.** The result says nothing about groups of type FP or of type F
(those with a finite classifying space). Whether a group of type F can have a
centre that is not finitely generated is Question 2.5 in I. Belegradek, *Obstructions to
nonpositive curvature for open manifolds* (2012, [arXiv:1208.5220](https://arxiv.org/abs/1208.5220),
Proc. London Math. Soc. 109 (2014), 763-784); it is not answered here. As is explained there, the
centre is finitely generated if a group of type FP is elementary amenable, or linear over a field
of characteristic zero. For type FP we know no place where the question is printed. We found no
answer to either. The group below contains Thompson's group F, so it has infinite cohomological
dimension.

## The question

R. Bieri, *A connection between the integral homology and the centre of a
rational linear group*, Math. Z. 170 (1980), 263-266, page 264, first comment
after Corollary 2:

> 1) It would be highly interesting to know whether in fact every group of type
> (FP)_∞ has finitely generated centre.

Corollary 2 there says that every ℚ-linear group of type (FP)_∞ has a finitely
generated centre. So the group below is not linear over ℚ.

The question is from 1980: the paper was printed in that year, and we read this page of
it. We know no earlier print. The Kourovka Notebook has three other questions of Bieri on type
(FP)_∞ from its 6th issue of 1978 (6.3, 6.4 and 6.5), but not this one. Bieri's lecture notes
*Homological dimension of discrete groups* (Queen Mary College, 1976, second edition 1981) we
did not see.

## What this builds on

**The question and its notions.** The question is Robert Bieri's. The finiteness types
(FP)_n and the first theorems about them are due to Bieri and to the earlier authors cited in
that paper; that every ℚ-linear group of type (FP)_∞ has a finitely generated centre is
Corollary 2 there.

**The matrix groups.** Groups of upper triangular matrices over ℤ[1/p] whose first and last
diagonal entries are 1 are due to Herbert Abels (*An example of a finitely presented solvable
group*, in: Homological Group Theory, London Math. Soc. Lecture Note Ser. 36, 1979). H. Abels and
K. S. Brown (*Finiteness
properties of solvable S-arithmetic groups: an example*, J. Pure Appl. Algebra 44 (1987),
77-83) showed how their finiteness properties grow with the size of the matrices. So there
was, for every `n`, a group of type F_n with centre ℤ[1/p]; none of these is of type F_∞.
We did not open that paper; we know its theorem from Theorem 7.3 of the paper of Witzel and
Zaremsky below. That the centre is ℤ[1/p] is written out in R. Bieri, Y. Cornulier, L. Guyot
and R. Strebel, *Infinite presentability of groups and condensation*, J. Inst. Math. Jussieu
13 (2014), 811-848, [arXiv:1010.0271](https://arxiv.org/abs/1010.0271).

Matrices whose rows and columns are indexed by a dense order, upper triangular and different from
the identity in finitely many places, are those of D. H. McLain (*A characteristically simple
group*, Proc. Cambridge Philos. Soc. 50 (1954), 641-642), who took the rational numbers as
indices and 1 on the diagonal. M. Droste and R. Göbel (*McLain groups over arbitrary rings and
orderings*, Math. Proc. Cambridge Philos. Soc. 117 (1995), 439-467) studied such groups in general.
Our matrices are of this kind, with powers of `p` on the diagonal. We did not open the papers of
Abels, McLain, and Droste and Göbel.

**Thompson's group and its action.** That F is of type (FP)_∞ is a theorem of K. S. Brown and
R. Geoghegan (*An infinite-dimensional torsion-free FP_∞ group*, Invent. Math. 77 (1984),
367-381); with it they answered another question of Bieri on this type, Kourovka 6.4. F acts on the
dyadic numbers between 0 and 1 with finitely many orbits on the subsets of each finite size, and the
stabilizers are powers of F (J. W. Cannon, W. J. Floyd and W. R. Parry, *Introductory notes on
Richard Thompson's groups*, Enseign. Math. 42 (1996), 215-256). The nearest relative of our group in
this respect is in L. Bartholdi, Y. de Cornulier and D. H. Kochloukova, *Homological finiteness
properties of wreath products* (Q. J. Math. 66 (2015), 437-457,
[arXiv:1406.5261](https://arxiv.org/abs/1406.5261), Section 6): the wreath product of a group H
with F over the dyadic numbers is of type FP_m exactly when H is. There every point carries a copy
of H; here the points are the indices of the matrices.
F. Fournier-Facio, P. H. Kropholler, R. A. Lyman and M. C. B. Zaremsky
([arXiv:2506.02319](https://arxiv.org/abs/2506.02319), 2025) study which groups besides F have such
actions. Of these two arXiv papers we read the places that concern F; the other two papers we know from
them. None of the four is quoted in the proof.

**Matrices and Thompson's group together.** S. Witzel and M. C. B. Zaremsky (*Thompson groups
for systems of groups, and their finiteness properties*, on arXiv since 2014, Groups Geom. Dyn. 12
(2018), 289-358, [arXiv:1405.5491](https://arxiv.org/abs/1405.5491)) glue such matrix groups together along the
splittings of an interval, as in Richard Thompson's group F, and show that the result can be of
type F_∞ (Theorem 7.3, Propositions 5.9 and 8.3). E. Bashwinger and M. C. B. Zaremsky (*Von Neumann
algebras of Thompson-like groups from cloning systems*, 2021,
[arXiv:2104.04826](https://arxiv.org/abs/2104.04826)) used before us that a central element
which respects the splittings stays central. The short step from there to Bieri's question is
described at the top of this page. We took it first, for another group and with their theorems
quoted, on the page
`research/type-f-infinity-group-with-centre-z-one-over-p.md` of
https://github.com/SauersML/group-approximation. The group of this package is a different one,
and its proof quotes nothing, but the idea to combine triangular matrices with Thompson's group
is theirs.

**Near in subject, not used.** OpenAI, *A universal group of type F∞*
([doi](https://doi.org/10.83295/tsxu-xdjz)) and *Simple F∞ overgroups of groups with decidable
word problem* ([doi](https://doi.org/10.83295/wbzp-uy45)), both of 31 October 2026. Our search
found no word on centres in either; we did not read them in full.

**The tools of the proof.** To get finiteness properties from an action on a complex that is
filtered by smaller ones is the method of K. S. Brown (*Finiteness properties of groups*, J. Pure
Appl. Algebra 44 (1987), 45-75). The complex of cubes is modelled on the complexes of M. Stein
(*Groups of piecewise linear homeomorphisms*, Trans. Amer. Math. Soc. 332 (1992), 477-514) and
D. S. Farley (*Finiteness and CAT(0) properties of diagram groups*, Topology 42 (2003), 1065-1082)
for groups like Thompson's. That type (FP)_∞ passes to extensions is in Bieri's lecture notes, as Kourovka 6.3 says. Complexes of vectors in general position are a standard
tool in homological stability and for finiteness properties. That finiteness of a resolution does
not depend on the resolution is Schanuel's lemma. We did not open the papers of Brown, Stein and
Farley for this proof; what is needed is proved here from the beginning, in the form that is
needed.

**Lean.** Lean 4 and Mathlib, with the work of all their contributors. The statement and the proof
use in particular Mathlib's projective resolutions (Markus Himmel, Kim Morrison, Jakob von Raumer,
Joël Riou), representations (Antoine Labelle), finitely generated groups (Riccardo Brasca),
localizations (Kenny Lau, Mario Carneiro, Johan Commelin, Amelia Livingston, Anne Baanen), and
exterior and Clifford algebras (Zhangir Azerbayev, Adam Topaz, Eric Wieser); the names are those at
the top of the files.

We claim no approval by anybody cited here.

**Has anybody said it before?** Three searches on 2026-12-16 found no earlier answer. The 16
papers that OpenAlex lists as citing Bieri's were seen by title, and two of them were searched
in the text. MathOverflow could not be searched. The same proof in words, with all details, is the
page `research/finitary-matrix-group-with-centre-z-one-over-p.md` of the repository named above.

## The statement

[`BieriCentre/Challenge.lean`](BieriCentre/Challenge.lean) states the result using
only Mathlib and the two definitions in that file (the group ring module ℤ, and the type).

* `IsFPInfinity G`: there is a projective resolution (Mathlib's
  `ProjectiveResolution`) of the trivial ℤ[G]-module ℤ in which every module is
  finitely generated. This is the definition on page 264 of Bieri's paper.
* `main_result`, first part: it is not true that every group of type (FP)_∞ has a
  finitely generated centre.
* `main_result`, second part: for every prime number `p` there is a group of type
  (FP)_∞ whose centre is isomorphic to the additive group ℤ[1/p], and this centre
  is not finitely generated.

No theorem from the literature is assumed: the statement has no hypothesis except
that `p` is a prime number. Difference from the printed question: the group is in
the lowest universe `Type`. This loses nothing, because a group of type (FP)_∞ is
countable.

## The proof

**The group.** Let `R = ℤ[1/p]`, and let Ω be the set of the dyadic rational numbers
strictly between the two ends of the line on which Thompson's group F acts (here ℚ
with a suitable action). Consider matrices over `R` with rows and columns indexed by
Ω that differ from the identity in finitely many places, are upper triangular, and
have powers of `p` on the diagonal. F permutes the indices and keeps their order.
Let 𝔾 be the group of all products of such a matrix and an element of F. Fix two
points `a < c` in Ω. The group `G` consists of all elements of 𝔾 that fix the basis
vector `e_a` and the coordinate function with index `c`.

**The centre.** The matrices `1 + r E_{a,c}` with `r` in `R` lie in the centre, and
comparing with diagonal and elementary matrices shows that there is nothing else.

**Type (FP)_∞.** For finite sets `P`, `Q` of points let Γ(P,Q) be the subgroup of 𝔾
that fixes the basis vectors with index in `Q` and the coordinate functions with
index in `P`; so `G = Γ({c},{a})`.

1. *Algebra.* A group that acts on an exact complex of permutation modules, with
   finitely many orbits and with stabilizers of type FP_n, is of type FP_n. The
   property passes to extensions and to ascending HNN extensions. Hence the groups of
   triangular matrices of finite size are of type FP_n for all `n`.
2. *General position.* If a point is added to `P` or to `Q`, the group acts on a
   contractible complex of lists of vectors in echelon form, with one orbit in every
   dimension. This reduces Γ(P,Q) to the groups Γ(S,S).
3. *Cubes.* Γ(S,S) acts on a complex of cubes. Its points are pairs of a dyadic
   subdivision that contains `S` and a coset of a finite triangular group; an edge
   splits one interval. The whole complex is exact, and the part with at most `r`
   intervals has finitely many orbits and is exact up to a degree that grows with `r`.
4. *Connectivity.* Step 3 needs that the complex of pairs (column, row) in general
   position is highly acyclic. The proof removes, exchanges and cones off vertices.

## Checking it

`comparator-bieri-centre.json` names the compared theorem. The workflow
`Palomar package` builds the package, prints the axioms of the compared theorem
(only `propext`, `Classical.choice` and `Quot.sound` are allowed) and, when the
commit message asks for it, runs the complete Palomar preflight.
`BieriCentre/ModelTests.lean` tries the definition on known examples and is not part
of the statement: the trivial group is of type (FP)_∞, and the additive group of
ℤ[1/2] is not, because a group of type (FP)_∞ is finitely generated.

## How it was made

AI agents, directed by Sauers, found the argument and wrote the Lean proof and all text.
The AI systems used are not named here. No human expert has reviewed this work.

Released under the Apache License 2.0; see [`LICENSE`](LICENSE).
