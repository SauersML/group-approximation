---
rg: 2
id: leighton-with-few-mistakes-from-f2xf2
kind: route
title: The common structures on a product of two trees form an action of a lattice, and finite models of this action are almost common covers
target: leighton-with-few-mistakes-for-square-complexes
requires:
  - f2xf2-in-paunescu-class
  - product-tree-lattices-in-paunescu-class-iff-f2xf2
  - almost-common-covers-transfer-soficity
---

Conditional route. Read backwards: if two complexes over the same product of two trees have no almost common finite covers, then `F_2 x F_2` has a nonsofic action.

Let `U = T_d x T_e`. As `X ~ X'` for every finite cover `X'` of `X`, we may assume that `Gamma = pi_1(X)` and `Lambda = pi_1(Y)` preserve the two factors. Both are cocompact lattices in `G = Aut(T_d) x Aut(T_e)` and act freely on `U`. Let `pi_X : U -> X` and `pi_Y : U -> Y` be the coverings.

**The action.** `Gamma` acts on `G/Lambda` with its invariant probability measure `mu`. A point `g Lambda` gives the covering `q_g : U -> Y`, `q_g(u) = pi_Y(g^(-1) u)`, and `q_(gamma g)(u) = q_g(gamma^(-1) u)` for `gamma` in `Gamma`. So `G/Lambda` is a space of coverings of `Y` by `U`, and `Gamma` shifts them.

**What one point sees.** Let `D` be a finite set of vertices of `U`, one over each vertex of `X`. The star of a vertex is the union of the closed cells that contain it. Let `Phi(g Lambda)` be the restriction of `q_g` to the stars of the vertices of `D`. It takes finitely many values. If `gamma` moves a cell of one of these stars into another
one, the values `Phi(x)` and `Phi(gamma x)` satisfy a compatibility condition, by the formula above. There are finitely many such `gamma`, because `Gamma` acts properly; let `S` be the set of these.

**Finite models.** By the first two required claims the action of `Gamma` on `(G/Lambda, mu)` is sofic. So for every `delta > 0` there are a finite set `V`, permutations of `V` for finitely many elements of `Gamma`, including `S`, which multiply correctly at all but a share `delta` of the points, and a map `phi` from `V` to the values
of `Phi`, such that for `gamma` in `S` the pairs `(phi(v), phi(gamma v))` have the same distribution as the pairs `(Phi(x), Phi(gamma x))` up to `delta`. In particular the compatibility conditions hold at all but a small share of the points `v`.

**The complex.** Choose `D` as the vertex set of a lift of a maximal tree of the 1-skeleton of `X`. As in step 1 of `almost-common-covers-transfer-soficity-proof`, the permutations give a finite complex `Z'` with vertex set `V x D` and a nowhere folded map to `X`, right at all but a small share of the vertices: `(v,u)` is joined to
`(gamma^(-1) v, u')` when `u` is a neighbour of `gamma u'`. At a vertex `(v,u)` the value `phi(v)` gives a map from the star to `Y`, right at `(v,u)`. If all conditions hold at
`v` and at the neighbouring points, these maps agree on common cells. Remove from `Z'` the vertices where a condition fails or where the map to `X` is not right, with all cells that contain them. The degrees in `Z'` are bounded, so all but a small share of the remaining vertices keep their full star. On what remains there are maps to `X` and to `Y`,
nowhere folded, and right at all vertices with full star. So `X ~ Y`. QED
