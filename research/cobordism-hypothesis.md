---
rg: 2
id: cobordism-hypothesis
kind: claim
root: true
title: "The cobordism hypothesis: for every n, framed fully extended n-dimensional topological field theories with values in C are the same as fully dualizable objects of C"
---

**Open here. No complete proof that is generally accepted, as far as we could find.** J. Baez and J. Dolan proposed it in 1995 (https://arxiv.org/abs/q-alg/9503002). J. Lurie gave the precise form and a detailed outline of a proof in 2009 (https://arxiv.org/abs/0905.0465). This page records the question, the state of the literature on 17 December 2026, the place where it is blocked, and paths. What is ours is marked as ours; none of it is a proof of the hypothesis.

## In plain words

A topological field theory gives a value to every shape, so that values fit together when shapes are glued. All shapes can be cut into smaller and smaller pieces, in the end into points. The hypothesis says that such a theory is known completely as soon as one knows its value at a point, and it says which values are possible.

## Precise statement

Let `n >= 0`, and let `C` be a symmetric monoidal (∞,n)-category. Let `Bord_n` be the symmetric monoidal (∞,n)-category of framed bordisms: points, bordisms between points, bordisms between those, up to dimension `n`. **Hypothesis.** *The space of symmetric monoidal functors from `Bord_n` to `C` is equivalent to the space of fully dualizable objects of `C`, by sending a functor to its value at the point.*

## The state of the literature, 17 December 2026

1. We found no proof for all `n` that specialists agree is complete. Masuda writes in August 2026: "there is no consensus on a rigorous proof yet" (https://arxiv.org/abs/2605.03114, section 6.2).
2. Lurie 2009 calls the proof a sketch. Its core, how the bordism category arises by attaching handles (Claims 3.4.12 and 3.4.17), is stated without a proof. C. Schommer-Pries, in the abstract of an NSF award of August 2022 (no. 2204297), on the relative tangle hypothesis: "This is the main missing part of Lurie's proof of the cobordism hypothesis".
3. D. Grady and D. Pavlov, https://arxiv.org/abs/2111.01095, claim a complete proof of a more general theorem. It rests on https://arxiv.org/abs/2011.01208 and https://arxiv.org/abs/2605.03453. All three are preprints; a text of 5 December 2026 says that the proof is "currently under review" (Moshayedi, https://arxiv.org/abs/2604.04556, Remark 4.20). So this page does not count it as established.
4. That proof is about their own bordism category. That it agrees with the usual one is their open Conjecture 5.3.23 in https://arxiv.org/abs/2605.03453.
5. D. Ayala and J. Francis, https://arxiv.org/abs/1705.02240, prove the hypothesis assuming their Conjecture 1.2 on factorization homology with adjoints. We found no proof of the conjecture.
6. Dimension 1 is proved for framed bordisms: Y. Harpaz, https://arxiv.org/abs/1210.0229 (preprint). We found no full text for all tangential structures. For tangles in every ambient dimension: Ayala and Francis, https://arxiv.org/abs/2410.23965 (preprint).
7. Dimension 2 is proved for targets that are bicategories: C. Schommer-Pries, https://arxiv.org/abs/1112.1000; framed: P. Pstrągowski, *Theory Appl. Categ.* 38 (2022), https://arxiv.org/abs/1411.6691. For general targets in dimension 2, and for `n >= 3`, we found nothing beyond lines 2 to 5.
8. Lurie's step from (∞,n)-categories to simpler ones (his section 3.3) is now proved, in two preprints: R. Haugseng and T. Nikolaus, https://arxiv.org/abs/2611.01994, and H. Heine, https://arxiv.org/abs/2610.35861.
9. Targets in which everything is invertible: S. Galatius, I. Madsen, U. Tillmann and M. Weiss, *Acta Math.* 202 (2009); C. Schommer-Pries, https://arxiv.org/abs/1712.08029. Framed functions form a contractible space: Y. Eliashberg and N. Mishachev, https://arxiv.org/abs/1108.1000; A. Kupers, https://arxiv.org/abs/1701.06788; highly connected by K. Igusa (1987).
10. The usual `Bord_n` is constructed by D. Calaque and C. Scheimbauer, *Algebr. Geom. Topol.* 19 (2019), https://arxiv.org/abs/1509.08906. A thesis of November 2026, https://arxiv.org/abs/2611.19459, objects to one step, the proof of the Segal condition, that is, that gluing in `Bord_n` is well defined up to homotopy. We found no reply.

*How this was checked:* web and arXiv searches on 16 and 17 December 2026, and the passages named here in the papers themselves. None of the long papers was checked as a whole.

## Printed statements that are open

- Lurie, Claims 3.4.12 and 3.4.17: attaching handles of index 0, and of index `k`, is a pushout of higher categories. For oriented once-extended bordisms and targets that are bicategories, B. Haïoun has a theorem of this kind, https://arxiv.org/abs/2412.14649.
- Grady and Pavlov, Conjecture 5.3.23 in https://arxiv.org/abs/2605.03453: their bordism category is equivalent to those of Calaque-Scheimbauer and Schommer-Pries.
- Ayala and Francis, Conjecture 1.2 in https://arxiv.org/abs/1705.02240: factorization homology embeds pointed (∞,n)-categories with adjoints fully faithfully into space-valued functors on solidly n-framed stratified manifolds.

## Where it is blocked, and paths

**The missing statement.** Let `n >= 2`, let `C` have duals, and let `Z_0` be a theory with values in `C` on everything of dimension at most `n-1`. Consider closed (n-2)-manifolds, (n-1)-bordisms between them, and n-bordisms between those. *The space of extensions of `Z_0` to these n-bordisms is equivalent, by the value on the n-ball, to the space of morphisms from the unit to `Z_0(S^{n-1})` that are the unit of an adjunction between the two hemispheres of the sphere; and the same holds in families, for every tangential structure of rank `n`.* Our reduction draft (see "Attempts") derives the hypothesis from this statement in all dimensions `2, ..., n` and its analogue in dimension 1. Conversely, the hypothesis in all dimensions up to `n` seems to imply the statement; that argument is short and has been read by nobody else. If it is right, no proof can avoid the statement, only prove it differently.

**What was tried.** A draft of ours for this statement, through handles. A referee found errors on 17 December: a space of choices that the gluing argument takes to be contractible need not be, and for `n >= 3` the algebraic part uses values on manifolds with boundary, where the theory has none. The report lists further gaps. The draft proves nothing, and we are not working on it.

**Path 1: from hypersurfaces to all codimensions.** (Ours; a plan, nothing is written.) Let `T(d,k)` be the E_k-monoidal (∞,d)-category of framed tangles of dimension up to `d` in `R^k × D^d`. *Target: for all `d >= 1` and `k >= 2`, `T(d,k)` is, after completion, what one gets from `T(d,k-1)` by freely passing from an E_{k-1}-structure to an E_k-structure.* Then for every symmetric monoidal (∞,d)-category `C`, framed theories with values in `C` would be the same as monoidal functors from `T(d,1)` to `C`: a theory would be known from framed hypersurfaces in (d+1)-dimensional space. For `d = 1` this is the inductive step of Ayala and Francis, https://arxiv.org/abs/2410.23965. Their relative h-principle (Proposition 8.19 there) is stated for every dimension below that of the target.
- *First step:* `d = 2`, `k = 2`. Cut the square first in one direction, then in the other, until in every cell the surface splits into layers that embed under the projection, and show that the choices of cuts form a contractible space.
- *What would kill it:* that space of cuts is not contractible for `d >= 2`; or the result exists already.
- *What it does not give:* the hypothesis. It leaves the case of codimension one: that `T(d,1)` is the free monoidal (∞,d)-category with duals on one object. For `d >= 2` we know no proof of that, and we expect the whole difficulty to sit there.

**Path 2: the conjecture of Ayala and Francis.** It implies the hypothesis at once by their paper.
- *First step:* for `n = 2`, construct the functor and compare it with the known answer for curves in the plane.
- *What would kill it:* nothing known, but the price is high. It implies the tangle hypothesis in every codimension, so it is stronger than the hypothesis itself, and it is needed for all (∞,n+k)-categories to get dimension `n`. The older version without adjoints had to be corrected for `n >= 3` (erratum, *Adv. Math.* 370 (2020) 107217; section 6 of https://arxiv.org/abs/1504.04007).

**Path 3: compare the bordism categories.** Prove Conjecture 5.3.23 of Grady and Pavlov.
- *First step:* their Theorem 1.0.6 characterizes their category by three axioms (Definition 1.0.5). Check the axioms for the usual `Bord_n`: functoriality in the structure, compatibility with homotopy colimits of structures, and the comparison with embedded bordisms. For the last one, our comparison of cut points with intervals is a start (`research/artifacts/cobordism-cut-points-and-intervals-2026-12-17.md`).
- *What would kill it:* the authors do it themselves; they announce a paper on tangential structures. Its use for the hypothesis depends on their main theorem.

**Path 4: linearize, then lift.** J. Nuiten announced joint work in progress with Y. Harpaz (talk of 28 April 2026, https://researchseminars.org/talk/tandg/39/): they say that the cotangent complex of the tangle category is free of rank one, and that obstruction theory reduces the tangle hypothesis to a statement about E_k-monoidal (d+1,d)-categories.
- *First step:* write out that truncated statement for `d = 2` and `k = 1` and compare it with the known presentations of surfaces.
- *What would kill it:* the truncated statement is as hard as the original. No text is available yet.

**Needed besides:** a complete proof of the Segal condition for the usual `Bord_n`, see line 10 above; and, for our reduction, dimension 1 for bordisms with a map to a space, see "Attempts".

## A test for every proof (ours, not refereed)

Run the proof with topological 4-manifolds instead of smooth ones. It must break. Two smooth contractible 4-manifolds with the same boundary can be homeomorphic but not diffeomorphic relative to the boundary (corks). They are different in the smooth bordism category and equal in the topological one, so the hypothesis cannot hold for both.

## What would change

Many papers begin with "assuming the cobordism hypothesis": the classification of extended field theories, invertible theories, the action of the orthogonal group on dualizable objects.

## Attempts

- **Adding handles in families: a draft with errors, not pursued.** 16 December 2026. A referee (an AI agent, like the author) found errors on 17 December. They are named above under "What was tried", and they are not repaired. Text: `research/artifacts/drafts-1217/cobordism-handles-draft.md`.
- **Only once-extended bordisms matter: a draft with gaps, read by one referee.** 16 December 2026. The idea: glue a bordism category to a smaller one along endomorphisms of the unit. If objects have duals, 1-morphisms have adjoints, and the smaller category already contains all objects and all 1-morphisms between them, nothing is lost by looping. So extending a theory from dimension `n-1` to dimension `n` becomes the missing statement above. (Until 17 December the draft claimed this for every target that is an (∞,2)-category; that was too general and is withdrawn.) Lurie's induction then gives the hypothesis from this one statement for each dimension `2, ..., n`, together with dimension 1. The looping step is not new as a result: Haugseng and Nikolaus, cited above, prove the comparison in general. The draft has a short direct argument for the form needed here. A referee (an AI agent, like the author) read the version of 16 December line by line on 17 December and found nothing that breaks it, but gaps, which are not repaired. The most serious one: dimension 1 is needed for bordisms with a map to a space, in the end to `SO(n)`, and the paper of Harpaz cited above treats only the case of a point. Some elementary facts about bordisms are used without proof. *What it leaves open:* this case of dimension 1, and the one statement itself, where the hard topology of manifolds sits. Text: `research/artifacts/drafts-1217/cobordism-reduction-draft.md`.
- **Only E_n-algebras as coefficients.** 16 December 2026. Idea: replace a dualizable object by the E_n-algebra that the theory gives to the sphere of dimension `n-1`, and use factorization homology, which needs no Morse theory in families. It dies at the test above: factorization homology of E_n-algebras sees only the topological manifold and cannot tell two corks apart, but the free (∞,4)-category with duals can, if the hypothesis is true. It would live only with coefficients that remember more than configuration spaces.
- **The statement in Lean.** The exact statement, for all `n` and with nothing assumed, is `CobordismHypothesis` in `GroupApproximation/Cobordism/Statement.lean`. It says what is to be proved; it is **not a proof**. The files `Check*.lean` beside it test the definitions. A second reader (an AI agent, like the author) has compared the statement and its definitions with the papers, and has read the check files. The checks would mostly notice a definition that is too strict, and mostly not one that is too loose; none of them tests homotopies. Of the two claims in the smallest case, the first is a theorem there: for `n = 1` and a commutative monoid as target, the value at the point is fully dualizable. The second, that evaluation at the point is a weak equivalence, is not proved even there. The bordisms in Lean have cut points instead of the intervals of Calaque and Scheimbauer. That this makes no difference is proved on paper, read by one second reader, in `research/artifacts/cobordism-cut-points-and-intervals-2026-12-17.md`. The plan, with an honest estimate of the size of a whole proof in Lean (about 90,000 to 200,000 lines, perhaps off by a factor of two or three), is in `research/artifacts/cobordism-in-lean-plan-2026-12-16.md`.
