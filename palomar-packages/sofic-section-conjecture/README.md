# A group of matrices with one p-adic entry that is not sofic, although a section of its action is

## The questions

In 2021 L. Bowen and P. Burton defined soficity for locally compact groups ([*Locally compact sofic
groups*](https://arxiv.org/abs/2106.09118v3), Israel J. Math. 251 (2022), 239–270). Roughly, a group is *sofic* if there are spaces
of finite volume on which it acts partially, and which look at almost all of their points like the group acting on itself by
translations. They showed that sofic groups are unimodular, and asked:

> **Problem 2** (page 26). If G is linear and unimodular then is G sofic?

> **Problem 18** (page 30). We conjecture: if there exists a pmp action G ↷ (X, µ) and a section S ⊂ X as above such that the
> discrete measured equivalence relation (S, ν, R^S_G) is sofic then G is sofic.

"As above" means that the action is essentially free and that S is a slice through it: a Borel set that meets almost every orbit,
with a neighbourhood U of 1 in G such that Ux ∩ S = {x} for every x in S. Two points of S are equivalent if they lie in one orbit.
The measure ν on S comes from µ.

## The answer

For each prime p, one group is a counterexample to the conjecture of Problem 18, and to Problem 2 if "linear" means that there is an
injective continuous homomorphism to a group of matrices over a local field. For closed subgroups of one GL_n(k) Problem 2 stays open
here. The group consists of the 5 × 5 matrices

```
1 x t
0 g y        g in SL₃(ℤ),  x a row and y a column of integers,  t in the p-adic integers ℤ_p.
0 0 1
```

The entry t has its p-adic topology, and the others are discrete.

For discrete groups both statements are true. A countable linear group is sofic, because its finitely generated subgroups are
residually finite (Mal'cev), and a countable group is sofic as soon as one of its free, measure preserving actions has a sofic
orbit relation. A single p-adic entry changes this. The entries t form a compact central subgroup C, and the slice does not see it:
its relation is the orbit relation of a free action of the discrete group G/C, which is residually finite. The way in which G is
put together from C and G/C is lost, and this is what makes G not sofic.

## The theorems

1. `exists_not_isSofic_with_sofic_section`. For every prime p there is a locally compact, second countable group G such that
   * G is unimodular and not sofic;
   * G has an injective continuous homomorphism to GL_n(ℚ_p) for some n, and it is isomorphic to a closed subgroup of
     GL_m(ℝ) × GL_n(ℚ_p) for some m and n;
   * G acts freely on a standard probability space, preserving the measure, with a slice S as above whose relation is sofic. This
     relation is the orbit relation of a free, measure preserving action of a countable residually finite group.
2. `not_linearUnimodular` and `not_sectionConjecture`: the negations of the two statements above.

The paper does not define "linear". In our reading the image in GL_n(ℚ_p) need not be closed. The countable linear groups, which the
paper names in the same problem, are in general not closed in GL_n either.

Nothing is assumed: the theorems of Kun and Kazhdan that the proof needs are proved in Lean as well.

## The idea

Think of the entry t as the hand of a clock. In a finite model of G the hands must be exactly right at most places. These conditions
are linear equations with integer coefficients, so if they can be solved with p-adic numbers, they can be solved with rational
numbers, and then with long cyclic clocks. That gives finite models of the group of integral matrices in which one central element
turns a very long circle. By a theorem of Kun such models fall into pieces that cannot be cut cheaply. But a long circle can be cut
into two halves at low cost.

1. *The slice.* G acts by left multiplication on the compact group P of the same matrices with all entries in ℤ_p, and S is the set
   of the matrices with t = 0. The finite quotients of P are finite models of the relation on S, so it is sofic.
2. *From spaces to finite sets.* In a space that models G, the good points form a union of finitely many orbits of C. Let V be the
   set of these orbits. The group E of integral matrices acts on V, up to a small share of errors, and a cocycle with values in ℤ_p
   records how the hands move. For the central matrix z with t = 1 it is equal to 1.
3. *Unrolling the clock.* An additive map from ℤ_p to ℚ with 1 ↦ 1 turns the cocycle into a rational one, with a common denominator
   m. So E acts, up to few errors, on V × ℤ/2mM for every M, and z moves the hand by m. The power z^M exchanges the two halves of the
   clock, and for large M a given element of E carries very few points from one half to the other.
4. *No half.* E is infinite and has Kazhdan's property (T). By Kun's theorem these models are disjoint unions of expanders, up to a
   small share of the edges. Let Q be a typical one. Since z commutes with E, each set Q ∩ z^j Q has a small boundary in Q, so it is
   almost nothing or almost everything. It changes slowly with j, so it stays almost everything. For j = M this says that each half
   of the clock contains about half of Q, with a small boundary. This contradicts expansion.

## What this builds on

* G. Kun, [*On sofic approximations of Property (T) groups*](https://arxiv.org/abs/1606.04471v5): finite models of an infinite group
  with property (T) are essentially disjoint unions of expanders (Theorem 1). **Steps 3 and 4 are close to Kun's Lemma 18 and its
  proof**, where a map from the edges of such models to ℤ/p gives a cyclic cover that is again a model, and the cover is cut into
  halves. Added here are step 2, the passage from p-adic to cyclic clocks, the use of the central element z, the group, and step 1.
* That central extensions of residually finite groups may fail to be sofic is proved under a stability condition by L. Gohla and
  A. Thom ([arXiv:2403.09582](https://arxiv.org/abs/2403.09582)), and again by M. Chapman, Y. Dikstein and A. Lubotzky
  ([arXiv:2410.02913](https://arxiv.org/abs/2410.02913)). Their groups are discrete.
* G. Kun and A. Thom ([arXiv:2608.06222](https://arxiv.org/abs/2608.06222), Corollary 3.2 and the paragraph after it) give a free action
  of a residually finite group whose orbit relation is not sofic. Here the relation is sofic and the group is not.
* Discrete groups that are not sofic are known since August 2026 (OpenAI, [*Nonsofic groups
  exist*](https://cdn.openai.com/pdf/ten-proofs-oai.pdf)). By Mal'cev's theorem they are not linear.
* The group of integral matrices is taken from A. Thom ([arXiv:0810.2180](https://arxiv.org/abs/0810.2180), Section 2.1), after Y. de
  Cornulier ([arXiv:math/0502140v4](https://arxiv.org/abs/math/0502140v4)). Property (T) of SL₃(ℤ) is due to D. Kazhdan°; the proof here
  follows M. Ershov° and A. Jaikin-Zapirain°, M. Burger°, Y. Shalom° and M. Kassabov°.
* Sofic relations: G. Elek and G. Lippner ([arXiv:0906.3619](https://arxiv.org/abs/0906.3619)), L. Păunescu
  ([arXiv:1002.0605](https://arxiv.org/abs/1002.0605)), N. Ozawa, and L. Cordeiro ([arXiv:1608.05608v2](https://arxiv.org/abs/1608.05608v2)),
  whose Definition 2.1 is used. Sofic groups: M. Gromov°, B. Weiss°.
* Lean 4 and Mathlib, with the work of all their contributors.

We found no earlier answer to the two problems. Works marked ° were not opened, nor were Mal'cev's paper of 1940 and S. Singh's thesis
of 2016, *Entropy theory for locally compact sofic groups*. We claim no approval by anybody cited here.

## What can be reused

* `not_isSofic_of_clock`. Let G be a locally compact group with a central subgroup C that is compact and open. Let E be an infinite
  countable group with property (T), ι : E → G a homomorphism and z in E, such that ι(z) lies in C and has infinite order, and only
  powers of z are sent to C. Then G is not sofic.
* `isSoficRelation_of_finiteModels`. Let τ₀, τ₁, … be homeomorphisms of a second countable Hausdorff space S which preserve a
  finite, nonzero, inner regular measure, and let R be a transitive relation such that R x y implies τₙ x = y for some n. Suppose
  that measurable maps from S to finite sets, with fibres of equal measure, carry every τₙ to a permutation, and that such maps
  separate the points of every compact subset of S × S off the diagonal. Then R is sofic.
* `expanderDecomposition`. Kun's Theorem 1, for every finite symmetric generating set that contains 1.
* `hasKazhdanPropertyT_sl3_int`. SL₃(ℤ) has property (T).

## Scope

Nothing is proved about closed subgroups of GL_n over one local field, nor about Problem 19 of the same paper, on Poisson processes.

## How it was made

AI agents, directed by Sauers, found the argument and wrote the Lean proof and all text. The AI systems used are not named here.
No human expert has reviewed this work. Licence: [Apache 2.0](LICENSE).
