# Soficity of V_d(G) beyond subexponential activity (2026-12-15)

Lane ga-positive. Working notes, not claims; nothing in this file is reviewed. Three cases are established elsewhere:
`subexponential-activity-rn-groups-are-sofic`; `expanding-matrix-rn-groups-are-sofic`, which covers `Z^r` with any
expanding integer matrix, in particular `V_4(Z^2)`; and `amenable-self-similar-rn-groups-are-sofic`, which covers every countable amenable `G`. An earlier version of this file listed `V_4(Z^2)` as open and
described five routes that failed for it. Four of them were attempts to prove soficity. They fail for one reason, and
the second theorem gets around it.

Notation: `k^(v)` is the element acting as `k` in `G` on the cylinder of `v`. The basic relation is
`k^(v) = pi * prod_x (k|_x)^(vx)`, with `pi` in `V_d` permuting the children of `v` as `k` does.

## The common reason

Each route keeps a cell of the pointer structure whole when a group element cuts it. Then `k` has to be pushed down and
stopped somewhere, on a finite set of cells chosen in the same way for all states:

1. *Labels on pointers*: stop at `v` itself. The two sides of the basic relation then differ for the other pointers into the cell.
2. *Labels in finite quotients*: stop where the precision is used up, one level per push.
3. *Cutting at a fixed depth*: stop at depth `N`. The error is a nontrivial element of `V`.
4. *Denser or dependent marks*: stop at the marks.

No such choice can be asymptotically equivariant when the active set of `k` is large. Sketch for `V_4(Z^2)`: the words where the
translation by `(1,0)` has a nontrivial section are the cells that meet the line `{-1} x Z_2`. Elements of `V_4` that preserve this line
act on it through all of `V_2`. An asymptotically invariant random finite partition of the line into cells would give an
invariant mean on a `V_2`-set with finite stabilizers, so `V_2` would be amenable, which is false. For the one-dimensional odometer the active set is a
point, only the scalings at that point act, and stopping works.

## The way around it

Do not stop. Let a cell be a finite torus of frames, and when it is cut, move what is attached to it frame by frame, by
the honest action on pairs (point, scale). The loss of precision in route 2 becomes an error at the boundary of a
fundamental domain, which is small because `Z^r` is amenable. So the obstruction was in the models, not in the group, and it is not
the start of a proof that `V_4(Z^2)` is not sofic.

## The negative side for Kazhdan G (still without result)

Compare the sizes of the expander components of `G^(v)` and `G^(vx)` in a sofic model. Conjugacy in `V_d(G)` makes them equal in
distribution, and commuting copies force the component of a product to be large. This gives a contradiction only if the first-level
stabilizer has large orbits in the *product* of the components of its sections. For arithmetic groups the sections at different letters are
conjugate over the rationals, so modulo a coprime number the orbit is a graph and not the product, and nothing contradicts. Consistently,
`kazhdan-subgroups-of-rover-nekrashevych-groups-are-rf` leaves no obvious property (T) obstruction.

## What to try next

- *Amenable `G` in general*: done, see `amenable-self-similar-rn-groups-are-sofic`. The place of an object in a cell and the orientation of the cell are recorded separately, and the orientation is read off from tokens by an approximately
  equivariant map to `G`.
- *Non-amenable `G`*, for example free groups or `SL_n(Z)`: not decided. The approximately equivariant maps do not exist, so the method stops exactly there. The proof uses the map only to know which element of `G` an orientation stands for, up to finitely many
  translations. One would need a finite model of a cell in which sections `k -> k|_x` make sense up to a small error although `G` is not amenable.
- `C({0,1}^omega, H) x| V` for a sofic `H` that is not locally embeddable into finite groups: the recursion is `h -> (h,h)`. For amenable `H` the method above should apply, because it uses only that `H` acts with few fixed points on finite sets; if `H` is not
  residually finite, approximate actions are needed. Not written down.
- *Letterwise groups* `V_d(H)`, `H <= Sym(d)` finite, are settled in the literature: they embed in `V` (Bodart, D'Angeli, Perego and Rodaro, arXiv:2608.02111, Theorem B), so they are sofic.

## 2V embeds in no V_d(G) (sketch by a referee agent, not reviewed)

Found while looking for a contradiction to the amenable theorem; `G` is any self-similar group. Let `nu(g)` be the number of classes of maps `u -> pu`, modulo `G`, that `g` moves out of or into this set, and `tau(g) = lim nu(g^n)/n`, which is invariant under conjugation.

1. A finitely generated subgroup of `V_d(G)` either contains an element with `tau > 0`, or has a finite-index subgroup that embeds in some `G^n` and so is residually finite.
2. For a clopen set `S` in the first coordinate let `a_S` in `2V` act as `a` in `V` on the second coordinate over `S`. For proper nonempty `S` all `a_S` are conjugate, so `tau(a_S)` is a constant `t`. For disjoint `S_1,...,S_n` the products of the `a_(S_i)` over
   nonempty subsets all have this same value.
3. On `Z^n` the function `tau` is a finite sum of `w_j |phi_j|` with integer-valued homomorphisms `phi_j` and `w_j >= 1`. Averaging over random subsets gives `t >= c sqrt(n)` for all `n`, if `t > 0`. So `t = 0`.
4. The copy `{a_S : a in V}` of `V` is not residually finite, which contradicts 1.
