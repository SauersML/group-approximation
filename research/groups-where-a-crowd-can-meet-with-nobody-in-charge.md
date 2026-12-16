---
rg: 2
id: groups-where-a-crowd-can-meet-with-nobody-in-charge
kind: claim
title: If K people in an infinite group have a rule for a meeting place that no single person can drag along at full speed, then the group is of type F_infinity with polynomial filling functions in every dimension; virtually nilpotent groups have such a rule only if they are virtually abelian, closed 3-manifold groups exactly if there is no Nil or Sol piece, irreducible lattices exactly if they are cocompact or in SO(n,1)
artifacts: []
distinct_from:
  groups-in-which-every-finite-set-has-a-centre: there every finite set has a centre, with one constant for sets of all sizes and with no regard to order; here only K people for one K need a rule, it may treat them differently, but each person alone must have an influence below 1.
  nilpotent-groups-with-stable-midpoints-are-abelian: there the rule is symmetric and may have any finite constant; here it need not be symmetric, but the influences must be below 1.
  stable-midpoints-leave-no-holes-modulo-two: there symmetric rules with any finite constant exclude holes modulo 2, with no bound on the size of a filling; here influences below 1 give fillings over the integers with polynomial bounds.
  contractible-cones-bound-the-filling-of-cycles: there the asymptotic cones are assumed to be contractible; here this is a conclusion, and the polynomial bounds have a direct proof.
---
**Not a new branch.** This repository already had this branch: `notes/new-branches/centres-of-finite-sets.md`, with `nilpotent-groups-with-stable-midpoints-are-abelian`, `heisenberg-groups-have-no-midpoints-for-pairs`, `groups-in-which-every-finite-set-has-a-centre` and `stable-midpoints-leave-no-holes-modulo-two`. There the rules are symmetric, with any finite constant. Already there: the nilpotent theorem for symmetric rules; no Lipschitz retraction from pairs for Heisenberg groups; `SL_n(Z)`, non-cocompact lattices in `SU(n,1)` and Stallings' group on the bad side; cocompact lattices on the good side. This page was written without knowledge of that branch. What it adds: rules without symmetry (parts 1 and 4), type `F_infinity` and polynomial fillings from such rules (parts 2 and 3), the full lists for 3-manifolds and lattices (parts 5 and 6). What happens in Heisenberg groups when the rule has finite influences of any size is on a page of its own, `in-heisenberg-groups-one-person-always-decides`.

## The question

Two people on an endless street can always meet half-way. If one of them walks a hundred steps, the meeting place moves only fifty. This works in a tree and in hyperbolic space too. In which infinite groups can a crowd agree on a meeting place such that nobody can drag it along at full speed?

**Definition.** A *rule* for K people in a metric space X is a map m: X^K -> X such that m(x,...,x) stays within one fixed distance of x. The *influence* of person i is the infimum of all λ for which there is a C such that the meeting place moves at most λd + C whenever this person alone moves by d. It may be infinite. A dictator has influence 1 and everybody else 0. In an unbounded geodesic space the influences sum to at least 1: move everybody from x to y, one after the other.

An infinite finitely generated group is *democratic* if some rule, for some K, gives everybody an influence below 1. Otherwise it is a *dictatorship*. (By part 1 the word metric does not matter.)

## Theorem

1. **(A, all or nothing.)** If G is democratic, then for every ε > 0 there is a rule in which everybody has influence below ε. Being democratic does not change under quasi-isometries, and it passes to direct products and to coarse Lipschitz retracts.
2. **(B, areas.)** A democratic group is finitely presented and its Dehn function is at most polynomial: if K people have influences below λ < 1, it is O(n²) or O(n^e) with e = log K / log(1/λ), whichever is larger. All asymptotic cones are weakly contractible.
3. **(B+, every dimension.)** A democratic group is of type F_∞, and all its filling functions are at most polynomial: for every k >= 1 there is a polynomial q such that every cellular k-cycle with r cells in the universal cover of a classifying space with finite skeleta bounds a chain with at most q(r) cells.
4. **(C, nilpotent groups.)** An infinite finitely generated virtually nilpotent group is democratic if and only if it is virtually abelian.
5. **(D, closed orientable 3-manifolds.)** An infinite fundamental group of such a manifold is democratic if and only if no prime summand has Nil or Sol geometry.
6. **(F, lattices.)** Let G be a connected semisimple Lie group with finite centre and without compact factors. An irreducible lattice in G is democratic if and only if it is cocompact or G is locally isomorphic to SO(n,1) for some n >= 2.

A lattice that is not irreducible is, up to finite index and finite kernels, a product of irreducible ones, and by part 1 it is democratic if and only if every factor is (each factor is a coarse Lipschitz retract of the product).

Proof: `groups-where-a-crowd-can-meet-with-nobody-in-charge-proof`.

*Democratic:* hyperbolic groups; groups acting properly and coboundedly on CAT(0) spaces or injective spaces, so also mapping class groups (Haettel, Hoda, Petyt). *Dictatorships:* Sol and BS(1,n) for n > 1 (exponential Dehn functions); SL_n(Z) for all n >= 3; Stallings' group (quadratic Dehn function, but not of type F_∞); the lamplighter group (not finitely presented); all Heisenberg groups. From dimension 5 on the Heisenberg groups have quadratic Dehn functions, so part 2 does not see them, but part 4 does.

**A consequence.** For a democratic group Γ the Bost assembly map RK_*(BΓ) -> K_*(ℓ^1 Γ) is rationally injective. If Γ also has the rapid decay property, then the strong Novikov conjecture holds for Γ. *Proof.* By part 2 the cones of Γ are weakly contractible, so Theorem D of Riley (Topology 42, 2003) applies in every dimension. Now use Main Theorem II of A. Engel ([arXiv:1702.02269](https://arxiv.org/abs/1702.02269), version 3). ∎

**Centres are more.** If every finite set of G has a centre in the sense of `groups-in-which-every-finite-set-has-a-centre`, then G is democratic: by part 1 (c) of that theorem there is a coarsely Lipschitz map r: l_inf(G) -> G with r(k(g)) near g, and r((k(x_1) + ... + k(x_K))/K) is a rule in which everybody has influence at most a constant over K. We do not know whether the converse holds, and we do not know how "democratic" and "every two points have a stable middle" are related in general.

## The weak point

Every democratic group we know is one because somebody else had found a good averaging rule for it: from a CAT(0) space, an injective space, a conical bicombing. If that is always so, then "democratic" is a new word for an old class, and the theorem says only where such rules cannot exist.

## Why it is so

- *Small influence.* K groups of K people each find a place, then the K places do. So an influence λ < 1 becomes λ², λ⁴, and so on.
- *Fillings.* Let the K people walk around a closed path. Together or one after the other is the same up to a cheap homotopy. If they walk one after the other, the meeting place runs through K closed paths that are shorter than the old one. The same works for spheres of every dimension.
- *Nilpotent groups.* Under a microscope a rule becomes a product of homomorphisms, one for each person, whose images commute. In a nilpotent group without abelian factor only a few of them can be different from zero, however large the crowd is. So the influences cannot all be small.

## Cars cannot take averages

The positions of a car that can drive forwards and backwards, with the length of the shortest drive as distance, look at small scale like the Heisenberg group. So *there are no λ < 1 and no rule, not even for cars that stand close together, that gives K cars a common position, keeps it if all agree, and moves it by at most λ times the drive of any single car.* (Blow up at one position; the limit is a rule on the Heisenberg group. Then nest and use the Lemma in the proof of part 4.) The same holds near every regular point of a sub-Riemannian manifold whose tangent group there is not abelian.

## Open

1. **Is there a democratic group that is not quasi-isometric to a space with a conical bicombing or to an absolute Lipschitz retract?**
2. Is every amenable democratic group virtually abelian?
3. Can a democratic group have a distorted infinite cyclic subgroup? We expect that it cannot. Then the snowflake groups of Brady and Bridson, which have polynomial Dehn functions, would be dictatorships.

## Known before

- *Averages without a leader.* M. Mendel and A. Naor ([arXiv:1301.3963](https://arxiv.org/abs/1301.3963), Definition 1.3) call a space W_p barycentric if it has a barycenter map with d(B(μ), B(ν)) <= Γ W_p(μ, ν). They note that this is a bi-Lipschitz invariant and that one of t points moves the barycenter by at most Γ/t^(1/p) times its own distance. Such spaces are democratic. C. Abbott, M. Hagen, H. Petyt and A. Zalloum ([arXiv:2305.09742](https://arxiv.org/abs/2305.09742), Definition 2.1) say that a space has barycentres if it has for every n a symmetric average that commutes with all isometries and in which everybody has influence exactly 1/n. From this they get uniformly undistorted elements (Proposition 2.9), so the answer to question 3 for such groups. L. Kovalev studies symmetric Lipschitz means of two points, with any constant ([arXiv:2208.03818](https://arxiv.org/abs/2208.03818)), and Lipschitz retractions X(n) -> X(k) for spaces with a Lipschitz barycenter ([arXiv:2610.31555](https://arxiv.org/abs/2610.31555)). In none of these four papers did we find the step from "below 1" to "arbitrarily small", or a nilpotent space for which such averages are shown not to exist.
- *A strong form of part 4 may follow from known results:* a W_1-Lipschitz barycenter gives Lipschitz extensions, and those fail for maps into Heisenberg groups (see Balogh, Lang and Pansu, [arXiv:1505.06093](https://arxiv.org/abs/1505.06093)). We have not checked this. Part 4 needs much less than such a barycenter.
- *Close relatives of parts 4 and 6.* H. Kim ([arXiv:2606.02284](https://arxiv.org/abs/2606.02284)): a virtually nilpotent group is coarse median only if it is virtually abelian, and a classification of lattices with the same shape as part 6 in rank 1 (Theorem 3.6, after Haettel, [arXiv:1412.1714](https://arxiv.org/abs/1412.1714)). Cocompact lattices in simple groups of higher rank are democratic but not coarse median. S. Pauls ([arXiv:math/9903089](https://arxiv.org/abs/math/9903089)): no nilpotent Lie group that is not abelian embeds quasi-isometrically in a CAT(0) space.
- *Part 3.* That such a group is of type F_∞, and that spheres have polynomial fillings, also follows from the statement on cones in part 2 and a theorem of Riley (2003). For groups with a polynomial combing part 3 is known. References are in the proof.

**What we searched** (16 December 2026, about 30 queries by several readers): retractions of finite subset spaces, social choice, barycenters, bicombings, consensus on Lie groups, coarse medians, higher Dehn functions. The two papers of Kovalev and that of Mendel and Naor were read or searched in full text, the others in part or in excerpts. We found no earlier version of parts 1 to 6 for rules without symmetry.

## Attempts

- The first proof of part 2 took every point of the loop m(1,..,γ,..,1) and lost a constant in each step. The repair is to join only every s-th point.
- Question 1: we looked for a democratic group outside of the known classes and have none. We also have no invariant that could tell such a group from the known ones.
- `SL_n(Z)` was written down as a prediction before part 6 was proved, and the prediction was right. This is weak evidence for the whole picture: for symmetric rules `SL_n(Z)` was already known to be on the bad side.

## Status

Proved on paper; written by an AI. Parts 1, 2, 4 and 5 had one AI reader and part 3 and 6 another one. After the repairs a third AI agent (ga-tarski) read all of them line by line and found them correct; the verdict and the list of what was not checked are in `research-reviews/groups-where-a-crowd-can-meet-with-nobody-in-charge-proof.md`. The consequence for the Bost assembly map was read by the reader of `contractible-cones-bound-the-filling-of-cycles`. The paragraph "Centres are more" has had no reader. No human expert has read any of this, and nothing is formalized.
