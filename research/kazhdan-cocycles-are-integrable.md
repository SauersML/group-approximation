---
rg: 2
id: kazhdan-cocycles-are-integrable
kind: claim
title: "Automatic integrability: every cocycle of a group with property (T) into a hyperbolic group, over an ergodic probability measure preserving action, becomes integrable after a change of coordinates, with one exponent p > 1 and one bound for all of them"
artifacts: []
distinct_from:
  kazhdan-cocycles-into-hyperbolic-groups-have-one-rate: "That page gives one unbounded rate for all these cocycles, without any information on its growth. Here the rate is t^p with p > 1, so the cocycles are integrable. The proof uses that page's idea for one of its steps."
  random-bending-leaves-no-rate: "That is the opposite behaviour, for groups that split over an amenable subgroup with infinite centre, with a vertex group that is not amenable, such as surface groups."
---

**Status, 2026-12-16.** AI proof, AI review: a second AI agent, started by the author for this purpose and asked to look for an error, has read the proof line by line and found it correct; its additions are worked in. No human expert has read it, and nothing is formalized.

**In plain words.** Many theorems about groups that share their orbits need an extra assumption: on average, points must not be moved too far. For a group with Kazhdan's property (T) and a hyperbolic target a weak form of this assumption, `L^p` for some `p > 1`, holds automatically. If the moves look longer, they were only described in bad coordinates.

## Statement

Let `G` be a group with property (T), `S` a finite symmetric generating set, and `H` a hyperbolic group with word length `|.|`. A *cocycle* over an action of `G` on a probability space `(X,μ)` is a measurable `c: G x X -> H` with `c(gh,x) = c(g,hx)c(h,x)`. It is *cohomologous* to `c'(g,x) = f(gx)c(g,x)f(x)^(-1)`, for a measurable `f: X -> H`.

**Theorem.** *There are `p > 1`, which depends only on `G`, and `C`, which depends only on `G, S, H`, such that every cocycle `c: G x X -> H` over every ergodic probability measure preserving action of `G` is cohomologous to a cocycle `c'` with*

    ∫ |c'(s,x)|^p dμ(x) <= C        for all s in S.

*Every `p < p_G/2` is possible, with a `C` that depends also on `p`. Here `p_G > 2` is the critical exponent of A. Marrakchi and M. de la Salle, the largest number such that for `1 <= r < p_G` every isometric action of `G` on an `L^r` space has a fixed point.*

Proof: `kazhdan-cocycles-are-integrable-proof`.

**Corollary.** *Let `G` be a hyperbolic group with property (T), for example a cocompact lattice in `Sp(n,1)`, `n >= 2`. Every ergodic measure equivalence coupling of `G` with itself is `L^p`-integrable, for one `p > 1` that depends only on `G`.* The two fundamental domains are chosen separately, as the definition of U. Bader, A. Furman and R. Sauer allows.

For nonabelian free groups (`no-quantitative-orbit-equivalence-for-free-products`) and for surface groups (`random-bending-leaves-no-rate`) no rate at all serves all ergodic couplings, so property (T) cannot be left out.

## What it is for

Bader, Furman and Sauer, *Integrable measure equivalence and rigidity of hyperbolic lattices* ([arXiv:1006.5193](https://arxiv.org/abs/1006.5193), 2013), show in Corollary 1.13: a finitely generated group that is measure equivalent to a lattice in `Sp(n,1)`, `n >= 2`, or in `F_4(-20)`, with an `L^2`-integrable coupling, is itself such a lattice up to finite groups. This rests on a theorem of D. Fisher and T. Hitchman, whose paper is an announcement with sketched proofs. Bader, Furman and Sauer write that "it is possible that this `L^2`-integrability assumption can be relaxed or removed altogether".

The theorem here is a step towards that, **not the answer**. It gives `L^p` with some `p > 1`, and their argument needs `p = 2`. The other group need not be hyperbolic, but by their Theorem 2.1, Proposition 2.9 and Lemma A.5 it is enough to treat the ergodic couplings of one cocompact lattice with itself, and these are covered by the corollary. So one of the following would close the gap:

1. `p_G > 4` for a cocompact lattice in `Sp(n,1)`. We found only `2 < p_G <= 4n+2` (Marrakchi and de la Salle, [arXiv:2001.02490](https://arxiv.org/abs/2001.02490), Example 8.2 for the group and Theorem 8.6 for its lattices; after the example they ask for the exact value).
2. Lemma 2 of the proof for displacements in `L^r` with some `r > 2`. It concerns fields of real trees only, so it could hold even if `p_G <= 4`.
3. A proof that couplings that are only `L^1` are standard for these groups. We found no proof.

## What was known

- S. Adams and R. Spatzier, *Kazhdan groups, cocycles and trees*, 1990: over an ergodic probability measure preserving action a cocycle of a Kazhdan group into the isometries of a tree is, up to cohomology, one into a point stabilizer. The second case of Lemma 2 is close to this. We know the paper only from quotations.
- D. Fisher and G. Margulis; Bader, Furman, Gelander and Monod, *Property (T) and rigidity for actions on Banach spaces*, [arXiv:math/0506361](https://arxiv.org/abs/math/0506361), Theorem 1.3: fixed points on `L^r` for `r` slightly above 2. This is what brings `p` above 1.
- D. Fisher and T. Hitchman, [arXiv:math/0511666](https://arxiv.org/abs/math/0511666): superrigidity for `L^2` cocycles of these groups.
- We found no earlier source for the theorem. Searched on 16 December 2026: web searches by the author and by the reader, read in excerpts. Not searched: MathSciNet, Google Scholar.
