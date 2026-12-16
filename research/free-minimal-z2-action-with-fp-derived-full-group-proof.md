---
rg: 2
id: free-minimal-z2-action-with-fp-derived-full-group-proof
kind: route
title: "m unit squares side by side are a fundamental domain for the lattice spanned by (m, tau) and (0,1)"
target: free-minimal-z2-action-with-fp-derived-full-group
requires:
  - fp-simple-amenable-polygon-exchange-groups
---

Notation is that of `fp-simple-amenable-polygon-exchange-groups`: `O = Z[tau]`, the allowable lines, the space `X`, and the groups `F_m` and `A_m`.

**The cut plane.** Bounded polygons in the plane with edges on allowable lines, up to their edges, form a Boolean ring. Let `P` be its Stone space. It is locally compact, and its compact open sets are these
polygons. Translations by `O^2` permute the allowable lines, so `O^2` acts on `P`. Every point `p` of `P` has a location `loc(p)` in the plane, the only point in the closures of the interiors of all polygons that belong to `p`. There is such a point,
because these polygons are bounded and any finitely many of them have a common part with interior. There is only one, because there are arbitrarily small allowable rectangles. The map `loc` is continuous and commutes with translations. If `loc(p)` lies in the open interior of a polygon `U`, then `p` belongs to `U`.
The lines `x = 0`, `x = 1`, `y = 0`, `y = 1` are allowable, so the unit square is a compact open subset of `P`, and it is `X`.

**The lattice.** Let `L` be the subgroup of `O^2` spanned by `(m, tau)` and `(0,1)`.

- *The quotient is `Z^2`.* `O^2` is free abelian with basis `e_1 = (1,0)`, `e_2 = (tau,0)`, `e_3 = (0,1)`, `e_4 = (0,tau)`. Another basis is `e_1`, `e_2`, `e_3`, `m e_1 + e_4`, and the last two span `L`. So `G = O^2 / L` is
  free abelian of rank 2.
- *The squares are a fundamental domain.* Let `Q_i = [i-1, i) x [0,1)` for `i = 1, ..., m`. Given `(x,y)` there is exactly one integer `k` with `x - km` in `[0,m)`, and then exactly one integer `l` with
  `y - k tau - l` in `[0,1)`. So every point of the plane is moved by exactly one element of `L` into the union of the `Q_i`.
- *This holds in `P` too.* The edges of the translates of the `Q_i` are allowable, and a bounded polygon meets only finitely many translates. So `P` is the disjoint union of the translates under `L` of the compact open set
  `Q_1 u ... u Q_m`.

Let `Y_m = P / L`. By the last point `Y_m` is homeomorphic to `Q_1 u ... u Q_m`, hence to `{1,...,m} x X`, where `Q_i` is identified with `{i} x X` by the translation by `(1-i, 0)`. So `Y_m` is a Cantor set.
`G` acts on it by translations.

**The action of `G` is free.** Suppose `v` in `O^2` fixes the class of `p`. Then `v + p = p + l` for some `l` in `L`. Taking locations gives `v = l`, so `v` is trivial in `G`.

**It is minimal.** Let `p` be a point of `P` and `U` a nonempty polygon. `O^2` is dense in the plane, so some `v` in `O^2` moves `loc(p)` into the open interior of `U`. Then `v + p` belongs to `U`. So every orbit meets every nonempty open set.

**The full group is `F_m`.** An element of `[[G ~ Y_m]]` is a homeomorphism that has a finite clopen partition on whose pieces it is a translation by an element of `G`.
- Let `v` represent such an element of `G`. After cutting a piece finitely often, it lies in one `Q_i`, and one element `l` of `L` brings its image under `v` back into one `Q_j`. In the coordinates `{1,...,m} x X` the
  map is then `(i,x) -> (j, x + g)`, where `g` is the class of `v - l` modulo `Z^2`. So it lies in `F_m`.
- Conversely, let `(i,x) -> (j, x + g)` be a piece of an element of `F_m`. After cutting it finitely often, it is the translation by one vector of `O^2` from a part of `Q_i` to a part of `Q_j`. So it is a translation by an element of `G`.

Hence `[[G ~ Y_m]] = F_m`, and its commutator subgroup is `A_m` by part 1 of the cited theorem.

**Conclusion.** Take `m` large enough for parts 3 and 4 of the cited theorem. Then `A_m` is infinite, simple, amenable and finitely presented, and `F_m` is amenable. The quotient `F_m / A_m = H_1(F_m; Z)` is a finitely generated
abelian group, so it is finitely presented. An extension of a finitely presented group by a finitely presented group is finitely presented, so `F_m` is finitely presented. ∎
