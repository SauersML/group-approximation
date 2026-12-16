---
rg: 2
id: quasi-isometry-of-groups-is-universal-k-sigma
kind: claim
title: "Sorting finitely generated groups by their large-scale shape is as hard as it can be: quasi-isometry is a universal K-sigma equivalence relation (conjectured by S. Thomas, 2008)"
---

**In plain words.** Two finitely generated groups have the same shape from far away if they are quasi-isometric: distances agree up to a bounded factor and a bounded error. Gromov's programme asks to sort all finitely generated groups by shape. Is there a list of data that one can compute from a group and that decides its shape? For small families there are beautiful answers. For all groups the answer is no, in a strong sense: whatever kind of label one tries, numbers, sequences of numbers, graphs up to isomorphism, metric spaces up to isometry, algebras up to isomorphism, the shapes of groups are more complicated than the labels. Every other sorting problem of the same type ("the same up to a bounded error") can be translated into the question whether two groups have the same shape.

**The words.** The finitely generated groups with a finite list of generators form a Polish space (Grigorchuk). An equivalence relation `E` *reduces* to `F` if there is a Borel map `f` with `x E y` if and only if `f(x) F f(y)`: whoever can sort by `F` can sort by `E`. A relation is *K-sigma* if it is a countable union of compact sets. Quasi-isometry is one: for each pair of constants the condition is closed, and there are countably many pairs. *Universal* means that every K-sigma equivalence relation reduces to it. Rosendal's standard example is

`E`: sequences `x` with `1 <= x(n) <= n`, where `x E y` if the differences `|x(n) - y(n)|` are bounded.

**Theorem.** Quasi-isometry on the space of finitely generated groups is a universal K-sigma equivalence relation. More precisely: there are a finitely generated torsion-free group `G` and central extensions `1 -> Z -> G_x -> G -> 1`, one for each sequence `x` as above, which depend continuously on `x`, such that

`G_x` and `G_y` are quasi-isometric if and only if the differences `x(n) - y(n)` are bounded.

**The question.** S. Thomas, *On the complexity of the quasi-isometry and virtual isomorphism problems for finitely generated groups*, Groups Geom. Dyn. 2 (2008), 281-307, Conjecture 1.9. He proved the statement for connected 4-regular graphs in place of groups. For groups it was known that quasi-isometry is not smooth (no real number is a complete invariant), and he wrote that very little else was known; even whether the relation is essentially countable was open.

**Consequences.**

1. *(Conjecture 1.6 of the same paper.)* Quasi-isometry is strictly more complex than virtual isomorphism, that is, isomorphism up to finite index and finite kernels. Thomas showed that the second relation is K-sigma and not universal.
2. *No labels.* Quasi-isometry of finitely generated groups does not reduce to the orbit relation of any continuous action of a Polish group. So there is no Borel way to attach to each group a countable structure (a graph, a countable group, a ring), a separable complete metric space, a compact metric space, or a separable C*-algebra, such that two groups are quasi-isometric exactly when the attached objects are isomorphic, isometric, homeomorphic, isomorphic. (Kechris and Louveau: the relation `E_1` does not reduce to an orbit relation; `E_1` is K-sigma.) This is already so for torsion-free groups with centre `Z` and one common quotient by the centre.
3. *Everything can be translated.* For instance there is a Borel map that sends each compact metric space `Y` to a finitely generated torsion-free group `G(Y)` such that `G(Y)` and `G(Y')` are quasi-isometric if and only if `Y` and `Y'` are bi-Lipschitz equivalent, because bi-Lipschitz equivalence of compact metric spaces is K-sigma (Rosendal showed that it is universal, too).
4. *Bi-Lipschitz equivalence of groups* is universal in the same sense. The groups `G_x` are not amenable, and for such groups quasi-isometric and bi-Lipschitz equivalent mean the same (K. Whyte, Duke Math. J. 99 (1999)).

**What the theorem does not say.** It does not forbid good answers for smaller classes: nilpotent groups, lattices, hyperbolic groups, fundamental groups of 3-manifolds. It says that a sorting theorem for *all* finitely generated groups cannot exist, so a good theorem has to begin with a class.

**What we do not know.** The groups `G_x` are not finitely presented; there are only countably many finitely presented groups, and for them the right question is one of computability. Is quasi-isometry still universal for amenable groups, for solvable groups, for groups without free subgroups?

**Status.** Proved in `quasi-isometry-of-groups-is-universal-k-sigma-proof` from `central-extensions-qi-iff-classes-agree-up-to-scale`; the second page says how far its proof has been checked. We made six web searches on 16 December 2026 (quasi-isometry together with K-sigma, universal, Borel reducibility, countable structures, essentially countable, Thomas) and looked at our own graph; the conjecture appears in all sources we saw as open, the latest of them a list of slides from 2011, and we found no answer. We had no citation index. No priority is claimed.
