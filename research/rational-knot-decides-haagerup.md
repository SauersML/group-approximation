---
rg: 2
id: rational-knot-decides-haagerup
kind: claim
title: "Two finitely generated nilpotent groups glued along a common subgroup have the Haagerup property if there is no rational knot, and exactly then if the subgroup lies in an abelian normal subgroup on both sides"
distinct_from:
  fuse-or-knot: "That is about finite groups and exact fusion. This is about infinite nilpotent groups, up to finite groups, and the knot forbids proper actions on Hilbert spaces."
  fusion-along-layers: "That gives the positive half by a filtration that has to be found. This finds the filtration and proves the negative half."
---

**Slogan.** Linear algebra over the rational numbers decides whether the glued group acts properly on a Hilbert space.

## The algorithm

Let `P` and `Q` be finitely generated nilpotent groups with a common subgroup `S`, and `G = P *_S Q`. A *compatible pair* `(A,B)` consists of normal subgroups `A` of `P` and `B` of `Q` with `A ∩ S = B ∩ S`. Let `V(A,B)` be the sum of the rational vector spaces `A/[P,A] ⊗ Q` and `B/[Q,B] ⊗ Q`, with the two images of `A ∩ S` identified.

Start with `(P,Q)`. Replace `(A,B)` by the kernels of `A -> V(A,B)` and `B -> V(A,B)`, and repeat until `V(A,B) = 0`. This happens after finitely many rounds, because each round lowers a Hirsch length. The last pair is a *rational knot* if `A` or `B` is infinite.

## Theorem

**(1)** *If there is no rational knot, then `G` has a normal subgroup with solvable quotient that acts on a tree with finite stabilizers. So `G` has the Haagerup property.*

**(2)** *Suppose that `S` lies in an abelian normal subgroup of `P` and in an abelian normal subgroup of `Q`. If there is a rational knot `(A,B)`, then `U = A ∩ S` is infinite, and no unitary representation of `G` whose coefficients tend to 0 has almost invariant vectors. So `G` does not have the Haagerup property. More exactly: every unitary representation of `G` with almost invariant vectors has a nonzero vector that is fixed by `U`.*

So under the hypothesis of (2): *`G` has the Haagerup property exactly if there is no rational knot.*

## Why it is true

Take a unitary representation of `G` with almost invariant vectors and look at it on `U`. It gives measures on the characters of `U` near the trivial one, so on the directions in the dual space of `U`. Almost invariance under `P` pushes these measures to the directions that come from `A/[P,A]`, and almost invariance under `Q` to those from `B/[Q,B]`. The two sets of directions meet exactly if `V(A,B) != 0`.

## Examples

- **Two Heisenberg groups along `Z^2`.** Straight: no knot. Crossed: `(S,S)` is a rational knot. This is the known example, since `S` is normal and `G` acts on it through `SL_2(Z)`.
- **`S` not normal.** Let `P = Z^3 x| <a>` with `a e_3 = e_3 + e_2`, `a e_2 = e_2 + e_1`, `a e_1 = e_1`, and let `Q = Z^3 x| <b>` be the same group with basis `f_1, f_2, f_3`. Glue along `Z^2`.
  - *Straight,* `e_1 = f_1` and `e_3 = f_3`: fold `Q` onto `P`; the group is free-by-nilpotent and has the Haagerup property.
  - *Crosswise,* `e_1 = f_3` and `e_3 = f_1`: here `A/[P,A] ⊗ Q` is spanned by `e_3` and `B/[Q,B] ⊗ Q` by `f_3 = e_1`, for `A = B = Z^3`. The common part `<e_1, e_3>` maps onto both together, so `V = 0`, and this is a rational knot. The group does not have the Haagerup property, although `S` is not normal in `P` or in `Q`.

## Where it stops

- In (2) the abelian hypothesis is used: measures on characters need an abelian group. **Open:** is (2) true without it? For normal nilpotent subgroups relative property (T) can be tested on the largest abelian quotient (see [arXiv:1702.01801](https://arxiv.org/abs/1702.01801), of which we saw excerpts only); perhaps this helps.
- The factors must be nilpotent. For polycyclic factors the actions on the layers need not be unipotent.

## Credit

The method of (2), measures on a projective space, is Burger's criterion for relative property (T) for `Z^n x| D` (J. reine angew. Math. 413, 1991). New here, as far as we know, is that it also works when the common subgroup is not normal, and that linear algebra decides. For groups that act on trees with all stabilizers `Z^n` there is a criterion by the linear image, [arXiv:1212.6765](https://arxiv.org/abs/1212.6765), of which we saw excerpts only. We made two web searches on 16 December 2026 and did not find the statement; it may be known.
