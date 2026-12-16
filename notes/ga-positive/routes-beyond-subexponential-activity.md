# Soficity of V_d(G) beyond subexponential activity: what was tried (2026-12-15)

Lane ga-positive. Nothing here is reviewed; these are working notes, not claims. The established case is
`subexponential-activity-rn-groups-are-sofic`. Not decided there: `V_d(G)` for a self-similar `G` of exponential activity, for
example `Z^2` with an expanding integer matrix, the lamplighter group, free groups, or a Kazhdan group. Some groups of
exponential activity are sofic for other reasons, for example the group flipping every letter; see the claim.

Notation: `k^(v)` is the element acting as `k` in `G` on the cylinder of `v`. The basic relation is
`k^(v) = pi * prod_x (k|_x)^(vx)`, with `pi` in `V_d` permuting the children of `v` as `k` does.

1. **Labels on pointers instead of pushing down.** Let a pointer carry a label in `G`, or in a finite quotient, and
   let `k^(v)` only change the label of the pointer to the cell at `v`. The two sides of the basic relation then differ
   by a change of frame of that cell. The path from the root does not see it, but every other pointer to the cell
   does, and in a random pointer structure a cell has about `d` incoming pointers. To repair this one needs an action
   of a copy of `V_d(G)` on nodes with `G`-frames that extends prefix replacement up to finitely many nodes. For
   `k` fixing the first level the left side puts the label `k` on `v` and the right side puts none there. I found no
   such action, and for level-transitive recurrent `G` a counting argument with `(G,G)`-bisets suggests there is none.
   Amenability of `G` does not help with this point.
2. **Labels in finite quotients.** Pushing a label through a cell loses one level of precision. For faithful infinite
   `G` no finite quotient is closed under taking sections, so the loss cannot be avoided exactly. Letting precision
   vary from cell to cell fails too: after a rotation a cell must be more precise than its new children, and by
   symmetry that has probability at most about 1/2.
3. **Cutting at a fixed depth `N`.** `h^(N) g^(N)` and `(hg)^(N)` differ by an element of `V` supported at depth about
   `N`. It is not close to the identity in any model of `V`, so depth gives no small error.
4. **Marks with a higher density, or dependent marks.** The proof needs no mark near the root with probability close
   to 1, so the density must tend to 0, and then the open part of a tree of branching number above 1 is infinite with
   positive probability. `V` acts highly transitively on nodes, so an invariant random marking should be a mixture of
   independent ones; dependent marks do not look like a way out.
5. **The negative side for Kazhdan `G`.** Compare the sizes of the expander components of `G^(v)` and `G^(vx)` in a
   sofic model. Conjugacy in `V_d(G)` makes them equal in distribution, and commuting copies force the component of a
   product to be large. This gives a contradiction only if the first-level stabilizer has large orbits in the
   *product* of the components of its sections. For arithmetic groups the sections at different letters are conjugate
   over the rationals, so modulo a coprime number the orbit is a graph and not the product, and nothing contradicts.
   Consistently, `kazhdan-subgroups-of-rover-nekrashevych-groups-are-rf` leaves no obvious property (T) obstruction.

**Suggested next test cases.** `V_4(Z^2)` for the matrix `2I`, and `C({0,1}^omega, H) x| V` for a sofic `H` that is not
locally embeddable into finite groups. The second is the same problem with the recursion `h -> (h,h)`. For `H` locally
embeddable into finite groups it should be sofic, by approximating `H` with finite groups `Q` and embedding
`C({0,1}^omega, Q) x| V` in `V`.
