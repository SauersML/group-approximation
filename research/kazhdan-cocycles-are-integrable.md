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

**Status, 2026-12-17.** AI proof, AI review: a second AI agent, started by the author for this purpose and asked to look for an error, has read the proof line by line and found it correct; its additions are worked in. Two more AI readers have since read it from the beginning and found it correct. No human expert has read it. In Lean, with no `sorry` and only the three standard axioms, are the theorem with an exponent `p > 1` that depends only on `G`, but without the common bound `C` and without the range `p < p_G/2` (`integrabilityStatement` in `GroupApproximation/Taut/Integrable/Final.lean`), and the corollary with `L^1` in place of `L^p` (`kazhdanStatement` there).

**In plain words.** Many theorems about groups that share their orbits need an extra assumption: on average, points must not be moved too far. For a group with Kazhdan's property (T) and a hyperbolic target a weak form of this assumption, `L^p` for some `p > 1`, holds automatically. If the moves look longer, they were only described in bad coordinates.

## Statement

Let `G` be a group with property (T), `S` a finite symmetric generating set, and `H` a hyperbolic group with word length `|.|`. A *cocycle* over an action of `G` on a probability space `(X,μ)` is a measurable `c: G x X -> H` with `c(gh,x) = c(g,hx)c(h,x)`. It is *cohomologous* to `c'(g,x) = f(gx)c(g,x)f(x)^(-1)`, for a measurable `f: X -> H`.

**Theorem.** *There are `p > 1`, which depends only on `G`, and `C`, which depends only on `G, S, H`, such that every cocycle `c: G x X -> H` over every ergodic probability measure preserving action of `G` is cohomologous to a cocycle `c'` with*

    ∫ |c'(s,x)|^p dμ(x) <= C        for all s in S.

*Every `p < p_G/2` is possible, with a `C` that depends also on `p`. Here `p_G > 2` is the critical exponent of A. Marrakchi and M. de la Salle, the largest number such that for `1 <= r < p_G` every isometric action of `G` on an `L^r` space has a fixed point.*

Proof: `kazhdan-cocycles-are-integrable-proof`.

**Corollary.** *Let `G` be a hyperbolic group with property (T), for example a cocompact lattice in `Sp(n,1)`, `n >= 2`. Every ergodic measure equivalence coupling of `G` with itself is `L^p`-integrable, for one `p > 1` that depends only on `G`.* The two fundamental domains are chosen separately, as the definition of U. Bader, A. Furman and R. Sauer allows: each of the two cocycles depends on one of the domains only.

The change of coordinates is necessary. Without it the statement is false as soon as `X` has no atoms, some `s` in `S` moves points and `H` is infinite: let `c` be integrable, `A` a set of positive measure with `sA` disjoint from `A`, and let `f` be 1 outside `A` and so large on `A` that `|f|` is not integrable. Then the cocycle changed by `f` is not integrable.

For nonabelian free groups (`no-quantitative-orbit-equivalence-for-free-products`) and for surface groups (`random-bending-leaves-no-rate`) no rate at all serves all ergodic couplings, so property (T) cannot be left out.

## What it is for

Bader, Furman and Sauer, *Integrable measure equivalence and rigidity of hyperbolic lattices* ([arXiv:1006.5193](https://arxiv.org/abs/1006.5193), 2013), show in Corollary 1.13: a finitely generated group that is measure equivalent to a lattice in `Sp(n,1)`, `n >= 2`, or in `F_4(-20)`, with an `L^2`-integrable coupling, is itself such a lattice up to finite groups. This rests on a theorem of D. Fisher and T. Hitchman, whose paper is an announcement with sketched proofs. Bader, Furman and Sauer write that "it is possible that this `L^2`-integrability assumption can be relaxed or removed altogether".

The theorem here gives `L^p` with some `p > 1`, for ergodic couplings of one cocompact lattice with itself, and by their Theorem 2.1, Proposition 2.9 and Lemma A.5 it is enough to treat these. Their argument needs `p = 2`. The page `quaternionic-lattices-are-measure-equivalence-rigid` gives another argument, for which `L^1` is enough. Together the two pages remove the assumption.

## What was known

- S. Adams and R. Spatzier, *Kazhdan groups, cocycles and trees*, 1990: over an ergodic probability measure preserving action a cocycle of a Kazhdan group into the isometries of a tree is, up to cohomology, one into a point stabilizer. The second case of Lemma 2 is close to this. We know the paper only from quotations.
- D. Fisher and G. Margulis; Bader, Furman, Gelander and Monod, *Property (T) and rigidity for actions on Banach spaces*, [arXiv:math/0506361](https://arxiv.org/abs/math/0506361), Theorem 1.3: fixed points on `L^r` for `r` slightly above 2. This is what brings `p` above 1.
- D. Fisher and T. Hitchman, [arXiv:math/0511666](https://arxiv.org/abs/math/0511666): superrigidity for `L^2` cocycles of these groups.
- A cocycle that is cohomologous to an integrable one is called *quasi-integrable* by D. Fisher and G. Margulis, *Local rigidity for cocycles* ([arXiv:math/0303236](https://arxiv.org/abs/math/0303236), p. 19). There integrability is an assumption.
- We found no earlier source for the theorem. Searched on 16 and 17 December 2026: the web, arXiv, DataCite with Zenodo, GitHub, Semantic Scholar. Not searched: MathSciNet, zbMATH, Google Scholar, OpenAlex, MathOverflow.
