---
rg: 2
id: bernoulli-shift-is-not-the-largest-tempered-action
kind: claim
title: For every nonamenable exact group the Bernoulli shift is strictly below the largest tempered action (Problem 10.23 of Burton and Kechris for exact groups)
distinct_from:
  smooth-actions-not-weakly-contained-in-bernoulli: that treats actions of the group itself by Lipschitz maps, and Problem 10.23 for groups with free subgroups; this treats Lipschitz factors of other groups that act inside the orbits, and all exact groups.
  burton-kechris-tempered-actions-koopman-bernoulli: that imports the definition of tempered actions; this shows that tempered actions need not be weakly contained in the Bernoulli shift.
---
All groups are countable, and all actions preserve a probability measure on a standard space. `s_Γ` is the Bernoulli shift of `Γ` on `[0,1]^Γ`. Weak containment, tempered actions and doubling spaces are as on the page `smooth-actions-not-weakly-contained-in-bernoulli`. A group is *exact* if it acts amenably on a compact space. Amenable groups, linear groups and hyperbolic groups are exact. Groups that are not exact are known, but they are hard to construct.

**Theorem A.** Let `Γ` be an exact group, and let `Γ` act freely on `(Z, ζ)` such that the action is weakly contained in `s_Γ`. Let `Z_1 ⊂ Z` be a subset of positive measure, and let `Λ` be a nonamenable group that acts freely on `Z_1` and preserves `ζ`, such that each `Λ`-orbit lies in a `Γ`-orbit. Then there is no `Λ`-equivariant map from `Z_1` to a compact doubling metric space `Y` with the following two properties: each element of `Λ` acts on `Y` by a Lipschitz map, and the image `η` of `ζ` satisfies `η(B) <= r^c` for some `c > 0` and all balls `B` of small radius `r`.

The condition on `η` says that the measure has positive dimension. It holds for Haar measure on a torus and for smooth measures on manifolds.

So the entropy obstruction of the earlier page holds for everything that acts inside the orbits, not only for `Γ` itself. One case is the trivial action of `Λ` on `[0,1]`: it follows that, up to a null set, `Λ` has at most countably many ergodic components. This case is known: M. Frączyk, *Infinitesimal containment and sparse factors of iid*, arXiv:2512.09301, Theorem 1.12. For the Bernoulli shift itself it is part of a theorem of I. Chifan and A. Ioana (*Ergodic subequivalence relations induced by a Bernoulli action*, arXiv:0802.2353), without exactness.

**Theorem B.** Let `Γ` be a group that contains a nonamenable exact subgroup. Then there is a tempered action of `Γ` that is not weakly contained in `s_Γ`.

**Corollary.** Let `Γ` be as in Theorem B. Then there is a free, strongly ergodic action of `Γ` that is not weakly contained in `s_Γ`, so it is not weakly equivalent to `s_Γ`.

**The printed questions.** P. Burton and A. Kechris, *Weak containment of measure preserving group actions*, arXiv:1611.07921v5, page 48, Problem 10.23: "Is it true that for every non-amenable group Γ, s_Γ ≺ a^temp_{∞,Γ}?" Here `a^temp_{∞,Γ}` is the largest tempered action in the order of weak containment, and `≺` means strictly smaller. By Theorem B the answer is **yes for every group with a nonamenable exact subgroup**, so for all nonamenable exact groups and for all groups with a non-abelian free subgroup. We do not know the answer for a nonamenable group all of whose exact subgroups are amenable.

In the same survey, page 19, Problem 3.18: "Is there a non-amenable group Γ such that every strongly ergodic action of Γ is weakly equivalent to s_Γ?" By the Corollary, **no group with a nonamenable exact subgroup is of this kind**. For the other nonamenable groups we do not know the answer.

**The idea.** D. Gaboriau and R. Lyons proved that inside the orbits of the Bernoulli shift of a nonamenable group there is always a free action of the free group `F_2`. Attach to each `F_2`-orbit a random point of the torus `T^2`, on which `F_2` acts by matrices. This gives a new action of `Γ`. It is tempered, since the stabilizers of `F_2` on `Z^2 \ 0` are cyclic. Suppose that it could be imitated by independent random seeds, one at each element of `Γ`. Ask which seeds reveal the point of the torus, digit by digit. This gives a probability measure on `Γ` for each point of the space. If two points are neighbours for `F_2`, then their torus points determine each other up to a bounded number of digits. So for very many digits the two probability measures almost agree. So the free action of `F_2` has almost invariant probability measures along its orbits, and `F_2` would be amenable.

**Where exactness is used.** The measures on `Γ` are found only after averaging over pieces of the space, so in the limit they live on the Stone-Čech compactification of `Γ`. Exactness brings them back to `Γ`. We do not know whether it can be avoided. Frączyk suspects that his Theorem 1.12 can fail for groups that are not exact.

**What is theirs.** The free group inside the orbits: D. Gaboriau and R. Lyons, *A measurable-group-theoretic solution to von Neumann's problem*, arXiv:0711.1643, Theorem 1. Revealing the seeds in random order: E. Csóka, V. Harangi and B. Virág, arXiv:1811.09560. The equivalence of exactness with an amenable action on the Stone-Čech compactification: N. Ozawa, *Amenable actions and exactness for discrete groups*, arXiv:math/0002185. That rigidity of `F_2` acting on `T^2` can be moved to other groups by the theorem of Gaboriau and Lyons is a known method (A. Ioana, *Orbit inequivalent actions for groups containing a copy of F_2*, arXiv:math/0701027; I. Epstein, *Orbit inequivalent actions of non-amenable groups*, arXiv:0707.4215). The action in the proof of Theorem B is Epstein's co-induced action (Theorem 2.1 there; see also A. Ioana, A. Kechris and T. Tsankov, arXiv:0806.0430). Frączyk (arXiv:2512.09301) also combines seeds in random order with exactness, for sets of small measure; the referee of this page sees, in outline, a second derivation of Theorem B from his results. New here, as far as we know: Theorem A for factors that are not trivial, and Theorem B.

**What it does not say.** Nothing about groups all of whose exact subgroups are amenable. For groups with a free subgroup, Theorem B is Corollary 2 of the earlier page. So the gain is for exact nonamenable groups without free subgroups, and we cannot name a group that is known to be of this kind. Nothing about how many weak equivalence classes of tempered actions there are.

**Search** (2026-12-16): the index of this repository; web searches by the author and the referee for the answer to Problem 10.23, for Theorem A and for Theorem B; the papers named above. We found no earlier answer. This is not a priority claim.
