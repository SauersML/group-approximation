---
rg: 2
id: abelian-by-line-cone-first-deformation-qi-invariant
kind: claim
title: For nilpotent groups whose asymptotic cone has an abelian normal subgroup of codimension one, the first brackets that the cone forgets are a quasi-isometry invariant; in particular no other simply connected nilpotent Lie group is quasi-isometric to such a cone
---
**In plain words.** Some spaces look like a stack of flat sheets that slide over each other as one moves forward. Seen from far away the sheets are perfectly flat. The theorem says: if the sheets of the true space are slightly twisted, then the first trace of the twist can still be recognised from far away, although the usual distant picture does not show it.

**Setting.** `C` is a Carnot group with Lie algebra `Ra + V`, `V = V_1 + V_2 + ...` an abelian ideal, `N = ad(a)` on `V` of rank at least 2. These are all Carnot groups with an abelian normal subgroup of codimension 1, except `R^k` and (Heisenberg group) `x R^k`. For a simply connected nilpotent Lie group `G` with asymptotic cone `C` let `n_g` be the ideal over `V_1`, let `e(G) >= 1` be the largest number with `[n_g ∩ g^i, n_g ∩ g^j]` in `g^(i+j+e)` for all `i, j`, and let `psi_G : V_i x V_j -> V_(i+j+e)` be the maps induced by the bracket. If `n_g` is abelian, `e(G)` is infinite. (See `qi-two-speed-limits-give-conservation-laws`.)

**Theorem.** Let `G` and `H` be simply connected nilpotent Lie groups with the same asymptotic cone `C` of this kind. If `G` and `H` are quasi-isometric, then `e(G) = e(H)`, and if this number is finite, there is a graded automorphism of `C` that carries `psi_G` to `psi_H`.

**Corollary 1 (rigidity).** A simply connected nilpotent Lie group that is quasi-isometric to `C` is isomorphic to `C`. A finitely generated group that is quasi-isometric to `C` has a subgroup of finite index that is a lattice in `C`. This holds for `R^k` and (Heisenberg group) `x R^k` too, where it was known.

**Corollary 2 (the filiform case).** For the model filiform group `C = L_n`, `n >= 3`, a graded automorphism multiplies `psi` by a number. So the theorem contains `filiform-cone-first-deformation-is-qi-invariant`, and the proof does not use Xie's theorem on `L_n`.

**Corollary 3 (dimension 6).** Four of the six cones in dimension 6 that belong to several groups are of this kind. In de Graaf's list the theorem separates: `l_{6,3}`, `l_{6,5}`, `l_{6,10}` from each other; `l_{6,25}` from `l_{6,23}`; `l_{6,7}`, `l_{6,12}`, `l_{6,13}` and the pair `l_{6,6}, l_{6,11}` from each other; `l_{6,15}`, `l_{6,17}`, `l_{6,18}` from each other. No cohomology ring is needed. Some of this was known: Betti numbers separate `l_{6,10}` and `l_{6,13}` from the others with the same cone (survey, Section 19), and the real cohomology ring separates all these pairs except `l_{6,6}, l_{6,7}` and `l_{6,17}, l_{6,18}` (`qi-nilpotent-lie-groups-up-to-dim-six-isomorphic`). For `l_{6,6}` and `l_{6,11}` the first terms agree, and the theorem says nothing.

**Relation to known results.** By Pansu's theorem the cone is a quasi-isometry invariant. The conjecture that quasi-isometric simply connected nilpotent Lie groups are isomorphic is open, as far as we know (for an announced proof see `nilpotent-l56-and-l57-are-not-quasi-isometric`). The theorem gives the first term beyond the cone, for cones of this kind. The later terms are not reached.

 - Y. Cornulier (On sublinear bilipschitz equivalence of groups, https://arxiv.org/abs/1702.06618, Question 1.23 and the paragraph after it) asks for `f = 1` whether a group that is not Carnot can be quasi-isometric to its asymptotic cone. Corollary 1 says no if the cone has an abelian normal subgroup of codimension 1. For other cones the question stays open here.
 - The pair `l_{5,6}`, `l_{5,7}` (Corollary 2, `n = 4`) is called the smallest case that seems to be open in Cornulier's survey https://arxiv.org/abs/1212.2229, Section 19, and it is mentioned as not known in https://arxiv.org/abs/2512.18463, Section 4.4.
 - M. Amann (https://arxiv.org/abs/1710.04542, Theorem A) proves rigidity for several families with the theorems of Pansu and Sauer. As far as we see, the groups there with a cone of our kind are of class 2, where Pansu's theorem is enough, or the filiform group of dimension 4.

We searched our own graph, the web and arXiv, and Zenodo only through web search (2026-12-16), and found no earlier proof of the theorem or of Corollary 1.

**In coordinates.** One can always choose the basis such that `[a,v] = Nv` holds exactly in `g` and not only in the cone; see the end of `abelian-by-line-cone-invariant-via-two-speed-limits`. So the whole difference between `G` and `C` lies in the brackets of `n_g`, and `psi_G` is its first term.
