# Soficity of a monoid is not determined by the right action of its units

A group or monoid is *sofic* if it can be imitated, with few errors, by maps of a finite set to itself. In a monoid some
elements have an inverse, the *units*, and others have not. In 2014 Mark Kambites asked whether soficity can be read off from
how the units multiply the other elements from the right. If that were so, the products of non-units with each other would play no
role.

The answer is no. There are two finitely generated monoids `M` and `N` with the same elements, the same units and the same
products `s · t` for every unit `t`, such that `M` is sofic and `N` is not.

Since August 2026 groups are known that are not sofic. From any of them the bare answer follows in about half a page; see
[A short route](#a-short-route-from-a-group-that-is-not-sofic). The example of this package needs no such group.

## What this builds on

* **The question.** Mark Kambites asked it in 2014. The definition of a sofic monoid is used here in the form of Section 2 of
  that paper.
* **The definitions.** Sofic groups were introduced by Mikhail Gromov (*Endomorphisms of symbolic algebraic varieties*, 1999) and
  applied to dynamical systems by Benjamin Weiss (*Sofic groups and dynamical systems*, 2000). Sofic monoids were introduced by
  Tullio Ceccherini-Silberstein and Michel Coornaert (*On sofic monoids*, [arXiv:1304.4919](https://arxiv.org/abs/1304.4919), 2013). The relation J
  is one of the relations of James Alexander Green (*On the structure of semigroups*, 1951).
* **`M` is sofic.** The group of lamps used here is residually finite by a theorem of Karl W. Gruenberg (*Residual properties of
  infinite soluble groups*, 1957) on wreath products; `Lamps.lean` proves the case that is needed. Another proof that `M` is sofic
  follows from a theorem of David Gao, Srivatsav Kunnawalkam Elayavalli and Gregory Patchell
  ([arXiv:2401.04945](https://arxiv.org/abs/2401.04945), 2024, Theorem 2.14) on sofic actions with locally finite stabilizers.
* **`N` is not sofic, first step.** A quantity that almost never decreases along the generators of a group is also the subject of
  Lemma 4.4 of Gabor Kun and Andreas Thom ([arXiv:2608.06222](https://arxiv.org/abs/2608.06222), 2026), and an earlier proof of the answer
  used a theorem of Gabor Kun ([arXiv:1606.04471](https://arxiv.org/abs/1606.04471), 2016). The step here is similar in aim. It counts fibres,
  and it uses neither of the two.
* **`N` is not sofic, second step.** Yair Glasner, Yuqing Frank Lin and Tom Meyerovitch
  ([arXiv:2205.09205](https://arxiv.org/abs/2205.09205), 2022, Proposition 3.9) and Andrei Alpeev ([arXiv:2206.14177](https://arxiv.org/abs/2206.14177), 2022)
  showed that invariant random partial orders on groups need not extend to invariant random total orders. The second step is
  a statement of this kind for finite models and `SL(2, ℤ)`. The proof is a different one.
* **`SL(2, ℤ)`.** That two matrices generate the group is a theorem of Mathlib, `SpecialLinearGroup.SL2Z_generators`.
* **Lean 4 and Mathlib,** with the work of all their contributors.

The works of Gromov, Weiss, Green and Gruenberg were not opened for this text, and Alpeev's only as an abstract. Gromov and Weiss are
credited here after Kambites's paper, and Gruenberg after later papers that quote the theorem, for example
[arXiv:2211.01510](https://arxiv.org/abs/2211.01510). We claim no approval by anybody cited here.

## The question

Asked in 2014: M. Kambites, *A large class of sofic monoids*, [arXiv:1401.7248v1](https://arxiv.org/abs/1401.7248v1) (28 January 2014),
Section 5, page 11, Question 5.4 (Semigroup Forum 91 (2015), 282–294):

> Let M and N be monoids, and assume that the J-class of the identity in each is a group. Suppose there is a bijection
> ρ : M → N which restricts to an isomorphism between the groups of units, and such that ρ(st) = ρ(s)ρ(t) whenever t is a
> unit in M. If M is sofic, must N also be sofic?

By Theorem 3.1 of the same paper no such pair exists with an amenable group of units.

**Questions 5.2 and 5.3 of the same paper.** Both ask whether a monoid is sofic if the J-class of its identity is a sofic group.
Question 5.2 assumes in addition that the quotients of this group by the pointwise stabilizers of its orbits, for the action by
multiplication from the right, are sofic. The monoid `N` answers both with no. Its group of units `G` is residually finite, so it
is sofic. The quotients are `G` or trivial: no configuration of lamps except the empty one has all its translates in `P` (for the
notation see "The proof"). The paper notes "that a positive answer to Question 5.2 would also entail a positive answer to Question
5.4" (page 11). We do not use this: the quotients for a sofic monoid need not be sofic, as the monoid `M` of the short route below
shows. This paragraph is not part of the Lean statement.

**No earlier answer was found** in two searches by different AI agents on 16 December 2026: arXiv, zbMATH, GitHub, MathOverflow (one
of the two) and the DataCite register, which contains Zenodo. The texts of the arXiv papers known to cite Kambites's paper
(1508.02034, 2410.17688, 2510.21349) or *On sofic monoids* (also 1409.1340) were searched, and the text of arXiv:2608.06222. The
arXiv text of 2310.04235 does not cite Kambites's paper, but its journal version (Semigroup Forum, 2024) does, according to
Crossref. Some other works that cite it were seen by title only. MathSciNet and Google Scholar were not searched, and nobody
was asked. A search can miss work, and this is not a claim of priority.

**The nearest results.**

* Y. Glasner, Y. F. Lin and T. Meyerovitch, *Extensions of invariant random orders on groups*,
  [arXiv:2205.09205](https://arxiv.org/abs/2205.09205), Proposition 3.9: for `SL(3, ℤ)` no invariant random total order extends the partial
  order that the six elementary matrices generate. This is the nearest result to the second half of the proof below. `SL(2, ℤ)` and
  monoids do not occur there, and finite models of this order are not treated. For the same example with `SL(3, ℤ)` in place of
  `SL(2, ℤ)` their theorem implies in about ten lines that the second monoid is not sofic (the page named at the end has these
  lines; a second AI agent checked them by hand). So what is new is mainly the example. The proof here is a different one and
  needs no theorem of this kind.
* A. Alpeev, [arXiv:2206.14177](https://arxiv.org/abs/2206.14177): every countable group that is not amenable, so also `SL(2, ℤ)`, has an invariant
  random partial order that no invariant random total order extends. This is background only, and it is stated here after the
  abstract.
* G. Kun, *On sofic approximations of Property (T) groups*, [arXiv:1606.04471](https://arxiv.org/abs/1606.04471), and G. Kun and
  A. Thom, [arXiv:2608.06222](https://arxiv.org/abs/2608.06222), Lemma 4.4, on quantities that almost never decrease along the
  generators of a group. The first proof of the answer in this project used Kun's theorem. The proof here does not need it.
* The same paper of G. Kun and A. Thom, page 2: a residually finite group with an action on a countable set that is not sofic.
  Monoids do not occur there. The action gives [another
  example](https://github.com/SauersML/group-approximation/blob/main/research/sofic-units-do-not-make-a-monoid-sofic.md) for
  Questions 5.2 and 5.3. For Question 5.4 one also needs a sofic monoid with the same products by units.
* D. Gao, S. Kunnawalkam Elayavalli and G. Patchell, [arXiv:2401.04945](https://arxiv.org/abs/2401.04945), Theorem 2.14, on sofic actions
  with locally finite stabilizers. It gives another proof that `M` is sofic.
* Two pages of this project have the argument of step 2 below in another form:
  [no one-way streets for SL(2, ℤ)](https://github.com/SauersML/group-approximation/blob/main/research/no-one-way-streets-for-sl2z.md)
  and [the climbing number of moves without U-turns](https://github.com/SauersML/group-approximation/blob/main/research/climbing-number-of-no-u-turn-moves.md).

## A short route from a group that is not sofic

**The bare answers to Questions 5.4 and 5.3 are a short step from print.** The first group that is not sofic was found in August 2026
(OpenAI, *Nonsofic groups exist*, Chapter 3 of [*Ten Advances in Mathematics and Theoretical Computer Science*](https://cdn.openai.com/pdf/ten-proofs-oai.pdf)).
Such a group has a finitely generated subgroup that is not sofic. So let `Q` be finitely generated and not sofic, and let `π : F → Q` be a homomorphism
from a finitely generated free group onto `Q`. Both monoids are the disjoint union of `F` and `Q`, with the products of `F` and, for `g` in `F` and `q, q'` in `Q`,

              g · q        q · g        q · q'
    in N      π(g)q        qπ(g)        qq'
    in M      q            qπ(g)        q'

In both, the units are the elements of `F`, and they form the J-class of 1, because `Q` is an ideal. The products with a unit on the right are the same. `F` is residually finite.

* *`M` is sofic.* Take a finite part `E` of `Q` that contains all elements in question. Extend the partial maps `q ↦ qπ(s)`, for the free generators `s`,
  to permutations of `E`. They give an action `q ↦ q.g` of `F` on `E` from the right. The points of the model are the pairs `(a, θ)` of an element `a` of a large finite quotient of
  `F` and a bijection `θ : E → E`, and one more point for each element of `E`. Let `g` move `(a, θ)` to `(ga, q ↦ θ(q.g))`, let `q` move it to the point `θ(q)`, and let both fix the
  additional points. Then the products in question are exact, and different elements differ at all points except the few additional ones.
* *`N` is not sofic.* In a finite model of `N` let `A` be the map of the identity `e` of `Q`, and let the weight of a point be the number of points that `A` sends to it. We have
  `ge = eg = π(g)`. So the map of `g` preserves the weights, and at `A(y)`, for most `y`, it depends only on `π(g)`; there these maps multiply as in `Q`, and they differ for different elements of
  `Q`. All this holds with few exceptions. Replace every point by as many copies as its weight says, and move the copies by their numbers. This is a finite model of `Q`, and `Q` would be sofic.

An AI agent of this project found this route on 16 December 2026, when the package was finished, and two others checked it by hand. We did not find it in print.
It is not part of the Lean files.

**What the package adds to it.** Its example needs no group that is not sofic, and no result of 2026. The monoid `N` of the package also answers Question 5.2. The short route does not: there the
pointwise stabilizer of the orbit `Q` is the kernel of `π`, so the quotient is `Q` itself, which is not sofic. And the proof is complete in Lean.

## The statement

[`KambitesQuestion54/Challenge.lean`](KambitesQuestion54/Challenge.lean) states the result using only Mathlib and the
definitions in that file: `proportion`, `IsApproxAction`, `IsSoficMonoid`, `twoSidedIdeal` and `JRel`. The theorem
`exists_sofic_nonsofic_same_unit_action` says that there are monoids `M` and `N`, a bijection `ρ : M → N` and an isomorphism `e` of
their groups of units with

1. `M` and `N` are finitely generated, and the group of units is residually finite;
2. in each monoid the elements that are J-related to 1 are exactly the units;
3. `ρ` agrees with `e` on the units, and `ρ(st) = ρ(s)ρ(t)` whenever `t` is a unit;
4. `M` is sofic, and `N` is not sofic.

Part 1 is more than the question asks. The differences from the printed text are small:

* "The J-class of the identity in each is a group" is stated as part 2. The two say the same; this is proved as
  `jRel_one_iff_isUnit_of_group` in `Monoids.lean`.
* The paper asks for "a finite set X" and does not say whether it may be empty. Here it is not empty, because proportions are
  taken in it.
* "Sofic" is the left version, as in the paper.

`Solution.lean` also proves the negation of the question in its printed form,
`not_forall_isSoficMonoid_of_unit_action`. It is not compared.

## The proof

**The two monoids** (`Monoids.lean`). Let a group `G` and a monoid `P` act on a set `X`, and let the two actions commute. Both
monoids have the elements of `G`, of `P`, of `X`, and a zero. The products are

    row · column      h in G        q in P        y in X          0
    g in G            gh            q             y               0
    p in P            p             pq            see below       0
    x in X            h⁻¹.x         0             0               0
    0                 0             0             0               0

and the only difference is `p · y`. It is `p.y` in `N`, and `0` in `M`. The units are the elements of `G`, so the products with a
unit on the right are the same.

**The group** (`Shears.lean`, `Lamps.lean`). Let `Q = SL(2, ℤ)`. Put a lamp with 120 states at every element of `Q`. The group `G` consists of the
pairs of a configuration with finitely many lamps on and an element of `Q`, which moves the lamps. Let `P` be the submonoid of `Q` that the shears

    u = [1 1; 0 1]      and      l = [1 0; 1 1]

generate. Its matrices have no negative entries, so `u⁻¹` and `l⁻¹` are not in `P`. Let `Γ` be the group of the configurations with
all lamps outside `P` off, and let `X = G/Γ`. Here `p` in `P` acts by `p.(gΓ) = gp⁻¹Γ`. This is well defined, because `pΓp⁻¹` is contained in `Γ`.

**`M` is sofic** (`NullSofic.lean`). `G` and `Q` are residually finite. A model of `M` consists of many copies of a finite
quotient of `G` and a small rest, and the products are exact at all points of the copies. Different points of `X` must stay
different in the model. In a finite quotient of `Q` the image of `P` is a group, so `Γ` itself would become too large there. But `Γ` is locally
finite: only finitely many elements of `Γ` occur in the products in question, and they lie in a finite subgroup `Γ₀`. The
finite quotient of `G` is chosen so that it keeps the points in question apart modulo `Γ₀`.

**`N` is not sofic.** Let `x` be the point `Γ` of `X`, let `k` be one of the two shears, and let `g_c` be the lamp with state `c` at the
place `k⁻¹`. Then, in `N`,

    k x = x k,         x (k g_c) = x k for all c,         the 120 products x g_c are all different.

In a finite model of `N` let `A` be the map that belongs to `x`, and let `h(v)` be the number of points with the same value of `A` as `v`.

1. *`h` grows along both shears* (`Growth.lean`, `NoStreets.lean`). By the first equation `k` maps the fibres of `A` almost into fibres. By the other two, it puts
   120 different fibres into the same one. So `h(kv) > h(v)` for all but about one in 120 of the points `v`.
2. *This is impossible* (`Turns.lean`). With `s = [0 -1; 1 0]` and `r = [0 1; -1 -1]` we have `u = sr` and `l = s²·sr²`, where `s²` is
   central of order 2 and `r` has order 3. Let `H(v)` be the larger one of `h(v)` and `h(s²v)`, and let `t(v)` be the sign of `H(sv) - H(v)`.
   Since `h` grows along `u` and `l`, the sum `t(v) + t(rv) + t(r²v)` is at least 1, and `t(sv) = -t(v)`. But `r` and `s` are
   permutations. Without exceptional points the average of `t` would be at least 1/3 by the first fact and 0 by the second one.

There are exceptional points. Step 2 uses twelve of the inequalities of step 1. With 120 states they fail together at about one tenth of the points. The
contradiction needs fewer than one seventh.

## Checking it

**State of the build.** The package builds under Lean 4.37.0. On 16 December 2026, in [run
49895731021](https://github.com/SauersML/group-approximation/actions/runs/49895731021) (commit `81b496029dfb`), all files compiled, the
compared theorem was found to depend only on Lean's three standard axioms, and `leanchecker` accepted the 11 modules other
than the Challenge. After that the package moved unchanged from a branch of its own into this folder, and only the comment at the
top of `Challenge.lean`, this file and `formalization.yaml` were changed.

`comparator-kambites-question-5-4.json` names the compared theorem. The workflow `Palomar package` builds the package, prints
the axioms of the compared theorem (only `propext`, `Classical.choice` and `Quot.sound` are allowed), compares the Challenge with
the Solution as the registry does, and checks every proof of the package again in Lean's kernel; Mathlib is not checked again. When the
commit message asks for it, it also runs the complete Palomar preflight.
`KambitesQuestion54/ModelTests.lean` tries every definition on known examples and is not part of the statement. For instance, it
shows that the monoid of all maps from the natural numbers to themselves is not sofic. This also follows from the theorem of
Ceccherini-Silberstein and Coornaert that the bicyclic monoid is not sofic (*On sofic monoids*, Theorem 5.1).

## How it was made

AI agents, directed by Sauers, found the example and the arguments and wrote the Lean proof and all text, this file included.
The AI systems used are not named here. The answer was first committed to
[SauersML/group-approximation](https://github.com/SauersML/group-approximation) on 16 December 2026, 07:24 UTC (commit `9b69eafde`), as
[a page](https://github.com/SauersML/group-approximation/blob/main/research/soficity-of-monoids-depends-on-nonunit-products.md) with a proof that
uses Kun's theorem and `SL(3, ℤ)`. A Lean proof of it followed at 08:20 UTC (commit `6f779caf6`). The proof in this package is a later
and shorter one. A second AI agent read its written form and found no wrong step, and one missing sentence, which has been added.
The same agent compared the statement and the definitions with the first Lean proof and with the arXiv source of the paper. A
third AI agent, with no part in the package, compared the statement with the printed question. It matches; one wrong quotation in a
comment was found and corrected. No human expert has reviewed this work.

Released under the Apache License 2.0; see [`LICENSE`](LICENSE).
