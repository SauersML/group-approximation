---
rg: 2
id: convergence-actions-come-from-hyperbolic-spaces
kind: claim
title: "Every convergence action on a perfect compact metrizable space comes from a proper isometric action on a hyperbolic space with this boundary (Ding and Zalloum)"
---

**REPORTED, not refereed (2026-12-16).** This is a theorem of the authors named here and not a result of this repository: Lihuang Ding and Abdul Zalloum, [*Recognizing convergence actions as proper isometric actions on hyperbolic spaces*](https://arxiv.org/abs/2610.36211), arXiv 2610.36211v1, 26 October 2026, Theorem 1.2 and Corollary 1.3.

**Statement.** Let `G` be a group with a convergence action on a compact metrizable space `M` without isolated points. Then there are a geodesic hyperbolic space `X`, a proper action of `G` on `X` by isometries, and a `G`-equivariant homeomorphism from `M` to the Gromov boundary of `X`.

In particular (`G` trivial) every such space `M` is the Gromov boundary of a hyperbolic space. The paper notes that this case is contained in an earlier result of Bonk and Schramm.

**The question it answers.** A question of Kapovich, who asked it for actions with all orbits dense and for actions up to quasi-isometry. The answer is yes, without density and with isometries. For actions that are cocompact on triples Bowditch had shown that `G` is hyperbolic with boundary `M`.

**What it gives us.** It applies to the groups in `convergence-actions-with-invariant-top-class-uniform` whose boundary has no isolated points: each of them acts properly by isometries on a hyperbolic space with that boundary, whether or not the action is cocompact on triples. The space `X` need not be a Cayley graph of `G`, and the action on `X` need not be cocompact.
