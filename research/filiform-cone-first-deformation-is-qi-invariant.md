---
rg: 2
id: filiform-cone-first-deformation-is-qi-invariant
kind: claim
title: For nilpotent groups whose asymptotic cone is a model filiform group, the first bracket that the cone forgets is a quasi-isometry invariant; so model filiform groups are quasi-isometrically rigid
---
**In plain words.** Look at a space from farther and farther away: small bends and twists disappear, and only a coarse picture is left. Two different spaces can have the same coarse picture. The theorem says that, for the spaces treated here, one more detail can still be seen from far away: the first twist that the coarse picture has lost, if one looks at different distances in different directions.

**Setting.** The model filiform group `L_n` is the simply connected Lie group whose Lie algebra has a basis `a, y_1, ..., y_n` with the nonzero brackets `[a,y_i] = y_(i+1)` for `i < n`. Let `n >= 3`. Let `G` be a simply connected nilpotent Lie group with asymptotic cone `L_n`; by Pansu's theorem this means that the graded Lie algebra of the lower central series of the Lie algebra `g` of `G` is that of `L_n`. Then `g` has a basis `a, y_1, ..., y_n` with

`[a,y_i] = y_(i+1)`, `[a,y_n] = 0`, `[y_i,y_j] = sum over k > i+j of c_ij^k y_k`.

The cone forgets all the `c_ij^k`. Let `e(G) >= 1` be the smallest value of `k-i-j` with `c_ij^k` not 0 (`e(G)` is infinite if there is none, that is, if `G = L_n`). If `e = e(G)` is finite, put `psi_G = (c_ij^(i+j+e))_(i,j)`, the first deformation term.

**Theorem.** Let `G` and `H` be simply connected nilpotent Lie groups with asymptotic cone `L_n`, `n >= 3`, with bases as above. If `G` and `H` are quasi-isometric, then `e(G) = e(H)`, and if this number is finite, `psi_G` is a real nonzero multiple of `psi_H`.

(Isomorphic groups are quasi-isometric, so in particular `e(G)` and the class of `psi_G` up to multiples do not depend on the basis.)

**Corollary 1 (rigidity).** A simply connected nilpotent Lie group quasi-isometric to `L_n`, `n >= 1`, is isomorphic to `L_n`. A finitely generated group quasi-isometric to `L_n` has a subgroup of finite index that is a lattice in `L_n`.

**Corollary 2 (dimension 6).** The groups `l_{6,15}`, `l_{6,17}`, `l_{6,18}` of de Graaf's list are pairwise not quasi-isometric. They are all the groups of dimension 6 with cone `L_5`; they have the same Betti numbers (Cornulier, https://arxiv.org/abs/1212.2229, Section 19) and the same Dehn function `n^6` (Llosa Isenrich, Pallier and Tessera, https://arxiv.org/abs/2008.01211).

**Corollary 3 (a continuous family in dimension 7).** For real `s` let `G_s` have the brackets `[a,y_i] = y_(i+1)` for `i <= 5`, `[y_1,y_2] = y_4`, `[y_1,y_3] = y_5`, `[y_1,y_4] = (1-s) y_6`, `[y_2,y_3] = s y_6`. All `G_s` have the cone `L_6`, and `G_s`, `G_s'` are quasi-isometric only if `s = s'`. For rational `s` they contain lattices.

**Corollary 4 (many parameters).** Let `n >= 4`, `1 <= e <= n-3` and `2e + 6 > n`, and let `K` be the integer part of `(n-1-e)/2`. For every nonzero vector `(a_1, ..., a_K)` there is exactly one group with cone `L_n` whose only nonzero `c_ij^k` have `k = i+j+e` and for which `c_(k,k+1)^(2k+1+e) = a_k`. Two of these groups are quasi-isometric if and only if they are isomorphic, if and only if the vectors are proportional. So the quasi-isometry classes form a real projective space of dimension `K-1`.

For `n = 4` the theorem says again that `l_{5,6}` and `l_{5,7}` are not quasi-isometric (`nilpotent-l56-and-l57-are-not-quasi-isometric`); the proof here is shorter and does not need Burgers' equation, but it uses Xie's description of the bilipschitz maps of `L_n`.

**Idea of the proof.** The asymptotic cone looks at all directions at the same scale. Look instead at scale `S` in the direction `a` and at a much larger scale `T` in the direction `y_1`. If `T` is about `S^(e+1)`, the group itself, seen in this way, converges to a group in which the first deformation term is still visible. A quasi-isometry can bend the lines in the direction `y_1` towards `a`, but only by an amount that is small against `T`. Choose `S` as large as this
amount. Then the quasi-isometry converges to a map between the two limit groups. This limit turns out to be a homomorphism. So it respects `psi`, and it does not bend the lines at all.

**What it does not say.** The later terms of the deformation are not reached, so the full conjecture (quasi-isometric simply connected nilpotent Lie groups are isomorphic) stays open for groups with cone `L_n` in general. We searched our own graph, arXiv and the web, and Zenodo only through web search (2026-12-16), and found no earlier proof of the theorem or of Corollary 1 for `n >= 4`. In Corollary 2 the real cohomology ring already separates `l_{6,15}` from the other two, but `l_{6,17}` and `l_{6,18}` have isomorphic rings (`qi-dim-six-via-cup-cubic-and-two-speed-rescaling`). We did not check the rings in Corollaries 3 and 4. The theorem is a special case of `abelian-by-line-cone-first-deformation-qi-invariant`, which has a different proof of the main step. For the other graded filiform cone see `second-filiform-cone-first-deformation-qi-invariant`.
