---
rg: 2
id: nilpotent-l56-and-l57-are-not-quasi-isometric
kind: claim
title: The five-dimensional nilpotent groups l_{5,6} and l_{5,7} are not quasi-isometric, so quasi-isometric simply connected nilpotent Lie groups of dimension at most five are isomorphic
---
**In plain words.** Take two five-dimensional spaces in which moving first in one direction and then in another is not the same as moving in the opposite order. They differ in one single rule of this kind, and from very far away they look so similar that nobody had been able to tell them apart. We show that they are different even from far away: a map between them that keeps all large distances, up to a bounded factor, would produce a wave that never breaks and still loses energy, and there is no such wave.

**The two groups.** Let `G` and `H` be the simply connected nilpotent Lie groups whose Lie algebras have a basis `a, b, c, d, e` with the nonzero brackets

- `G`: `[a,b] = c`, `[a,c] = d`, `[a,d] = e` (the model filiform algebra, `l_{5,7}` in de Graaf's list);
- `H`: the same brackets and in addition `[b,c] = e` (`l_{5,6}`).

**Theorem.** `G` and `H` are not quasi-isometric. Hence a lattice in `G` and a lattice in `H` are not quasi-isometric.

**Why this pair.** The conjecture says that two simply connected nilpotent Lie groups are quasi-isometric only if they are isomorphic; for finitely generated torsion-free nilpotent groups, only if their real Malcev completions are isomorphic (asked by Farb and Mosher; Conjecture 19.114 in Cornulier's survey, https://arxiv.org/abs/1212.2229).
The survey says that `G` and `H` seem to be the smallest open case. The two groups have the same asymptotic cone, so Pansu's theorem does not separate them, and isomorphic graded cohomology algebras, so the theorems of Shalom and Sauer do not either. The table in Llosa Isenrich, Pallier and Tessera (https://arxiv.org/abs/2008.01211) lists the same Dehn function `n^5` for both.
Kivioja, Le Donne and Nicolussi Golo (https://arxiv.org/abs/2104.00368, Section 5) also find that this is the only pair of simply connected Lie groups of polynomial growth left open in dimension 5.

**Corollary (dimension at most 5).** Two quasi-isometric simply connected nilpotent Lie groups of dimension at most 5 are isomorphic. By the survey, dimension and growth degree together with the theorems of Pansu and Sauer settle every other pair. (Sauer's theorem is needed for `l_{5,3}` and `l_{5,5}` only; it is about groups with lattices, and both have lattices.)

**What was known before.** The conjecture for all other pairs of dimension at most 5, by the theorems just named. New here is the pair `G`, `H`. The case of dimension 6 is treated in `qi-nilpotent-lie-groups-up-to-dim-six-isomorphic`.

**Idea of the proof.** In `G` the elements `b` and `c` commute, in `H` their commutator is `e`. Look at a quasi-isometry `f` on the planes `z<b,c>` of `G`. The `a`-coordinate `u` of `f` along such a plane grows sublinearly, because the asymptotic cone is rigid. Rescale at a well chosen sequence of scales that tends to infinity. In the limit `u` is a continuous function of the `b`- and
`c`-coordinates `(V,W)` of the image, on the whole plane, and it solves Burgers' equation `u_V + u u_W = 0`. Either the extra bracket `[b,c] = e` makes this solution lose the energy `u^2/2` at a constant positive rate, or the scales were chosen so that the solution is not constant. Both are impossible: a continuous solution on the whole plane is constant and loses nothing.

**Status of the full conjecture (checked 2026-12-16).** It is open as far as we know. K. Das (https://arxiv.org/abs/2611.12009v1, 9 November 2026) announces a proof for finitely generated torsion-free nilpotent groups. We cannot use it yet, because two printed statements do not fit together: Theorem 1.1 there says that integrable measure equivalent groups of this kind have isomorphic Malcev completions, while Corollary 1.5 of T. Delabie, C. Llosa Isenrich and R. Tessera (https://arxiv.org/abs/2505.17865) says that groups with the same asymptotic cone are integrably measure equivalent. Lattices in two groups that are not isomorphic but have the same cone, such as `l_{5,6}` and `l_{5,7}`, contradict one of the two. It may be a matter of a missing hypothesis. We have not written to any of the authors. An earlier result of this kind in
version 1 of Kyed and Petersen (https://arxiv.org/abs/1503.04068) was removed by its authors in version 2 because of a flaw in the proof. We searched the web, arXiv and, through web search only, Zenodo, and found no earlier proof for this pair.
