---
rg: 2
id: op-squarepeg-paired-wild-arcs
kind: claim
title: A Jordan curve whose wild part consists of arcs that are similar in pairs or symmetric in themselves inscribes a square
---
**Setting.** `J: T -> C` is a Jordan curve. Its *wild set* `B` is the closed set of parameters at which `J` is not
locally monotone (definition in `op-squarepeg-mod2-count-lemma`).

**Statement.** Suppose there are finitely many pairwise disjoint closed subarcs `G_1, ..., G_m` of `T` (not points) such that `B`
lies in the union of their interiors, an involution `j -> j'` of `{1, ..., m}` (fixed points allowed), and
similarities `S_j` of the plane, orientation preserving or reversing, with

- `S_j(J(G_j)) = J(G_{j'})` and `S_{j'}` is the inverse of `S_j`;
- if `j = j'`, then `S_j` is not the identity on `J(G_j)`.

Then `J` inscribes a square, and even one whose corners appear along `J` in their order round the square.

**Remarks.** Nothing is assumed about the regularity of `J` on the arcs `G_j`: every point may be wild, the length
may be infinite, and `J` need not be Liouville regular, so the case is not contained in `op-squarepeg-liouville-regular`. (For arcs
of positive area there are squares anyway, by Lebesgue's density theorem.) If `j = j'`, then `S_j` is the rotation by
a half turn about, or the reflection in a line through, a point of the arc. Examples:

1. `J` contains two disjoint arcs `W, W'`, arbitrary except that they are similar to each other, and is locally
   monotone at all other points and at the ends of `W, W'`.
2. `J` contains an arc that is mapped to itself by a half turn, or by a reflection that exchanges its ends, and is locally monotone at all
   other points and at the ends of this arc. Only the arc is symmetric, not the curve; compare `op-squarepeg-symmetric-curves`, where the
   whole curve is.

With `m = 0` this is Stromquist's theorem.
