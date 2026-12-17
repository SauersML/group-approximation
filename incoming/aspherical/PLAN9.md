# Closed aspherical manifolds and maps of degree one, in Lean

*AI agents, 17 December 2026. No human expert has reviewed this. The history of the plan is in `PLAN8.md` and in the older versions of this page.*

## The theorem

`GroupApproximation/Aspherical/LargeAnswer.lean`:

- `ontoAnswerIn_of_le`: in every dimension `n >= 630` there is a closed connected orientable aspherical topological manifold with a self-map of degree one that is onto on the fundamental group and not injective. So this map is not a homotopy equivalence.
- `nonHopfAnswerIn_of_le`: hence in every dimension `n >= 630` there is such a manifold whose fundamental group is not Hopfian.
- `largeAnswer`: the first statement without the number and without "onto".
- `not_asphericalHopfQuestion`: hence a self-map of a closed orientable aspherical manifold that is an isomorphism on the top homology need not be a homotopy equivalence.

`GroupApproximation/Aspherical/CoveringAnswer.lean`:

- `not_strongHopfQuestion`: the self-map is not homotopic to a covering map either. So the question of C. Neofytidis (arXiv:1712.03582, Problem 1.2), whether every self-map of non-zero degree of a closed oriented aspherical manifold is a homotopy equivalence or homotopic to a non-trivial covering, has the answer no.
- `injective_map_of_homotopic_isCoveringMap`: a map that is homotopic to a covering map is injective on the fundamental group, at every base point.

**Nothing is assumed.** Lean reports the three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) for all of them. The definitions are in `GroupApproximation/Aspherical/Statement.lean`, `GroupApproximation/Aspherical/OntoAnswer.lean` and `GroupApproximation/HopfDegreeOne/Statement.lean`.

What the Lean theorem does not say:

- It has no smooth structure and no small dimensions. The written proof, `research/smooth-aspherical-degree-one-kernel-from-dimension-4-proof.md`, has smooth manifolds in every dimension from 4 on; it was read by AI agents only.
- The number 630 is twice the number of vertices of a graph (314), plus 2. It is not claimed to be the best one.
- It does not say that the kernel is acyclic. That is in the written proof only.

## How the proof goes

1. **The groups** (`RowGroup.lean`, `MatchHNN.lean`, `RowTower.lean`). `A = < x, y | y_1 y y_1^-1 = y^2 >` with `y_1 = x y x^-1`, and `Γ = < A, s | s x s^-1 = y >`. The group `A` is Baumslag's one-relator group (G. Baumslag, J. Austral. Math. Soc. 10 (1969), 497-498), also called the Baumslag-Gersten group. Its commutator subgroup `[A, A]` has no homology in positive degrees, and `A/[A, A]` is infinite cyclic. `Γ` maps to the integers with `A` in the kernel `N` and `s` to `1`. If one kills `[A, A]` in `N`, then `A` becomes infinite cyclic, the next copy `s A s^-1` and all later ones die completely, and what dies has no homology in positive degrees (`IsRow` in `RowDef.lean`).
2. **A finite complex** (`RowGraph.lean`, `RowIso.lean`). A finite graph whose complex of cliques is aspherical with the group `Γ`, and in it a full subcomplex that is aspherical with the group `A`.
3. **A compact manifold with mirrors** (`ThetaCover.lean`, `WCover.lean`, `PartF.lean`). Tori over the pairs of points of a sphere give a compact manifold with corners, `W`. The walls are its mirrors. `W` is aspherical, and it has a homeomorphism that moves `A` to its next copy.
4. **Exchange of a piece** (`Conical.lean`, `ReflectedExchange.lean`, `ExchangeAnswer.lean`). The complex of `A` lies in `W`, and also in a circle times a sphere. A neighbourhood of it is taken out of `W`, and the rest of the circle times the sphere is put in. The space stays aspherical, and now it has a self-map that forgets a loop.
5. **Reflection** (`Davis.lean`, `MirrorAnswer.lean`). Davis' reflection method makes a closed aspherical manifold out of the space with mirrors, and the self-map goes along.
6. **Degree** (`ManifoldDegree/TopClass.lean`, `TopReflected.lean`). The self-map covers some open set exactly once. So its square is the identity on the top homology. The top homology is not zero, because the ball of the fan, reflected in all its mirrors, is a closed manifold with an open part in common.

7. **Onto on the group** (`CoverOfSubgroup.lean`, `CoversOnceOnto.lean`). If the map were not onto on the fundamental group, it would lift to the covering space of a proper subgroup. The lift misses a second point over the open set that is covered once. So its local degree is zero there, hence everywhere, and a map that covers a set exactly once has local degree 1 or -1 there.
8. **The number** (`RowCount.lean`). The graph has 314 vertices.

## General parts that can be used elsewhere

| Statement | File |
|---|---|
| A simply connected space without homology in positive degrees has trivial homotopy groups | `ZeroHomology.lean` |
| Higher homotopy groups of a space and of a covering; a space with a contractible covering is aspherical | `HigherHomotopy.lean` |
| Every subgroup of the fundamental group of a path connected, locally path connected and semilocally simply connected space belongs to a covering space; the lifting criterion | `CoverOfSubgroup.lean` |
| Maps from a closed neighbourhood retract to a weakly contractible space extend; the same over a covering | `Extension.lean` |
| The loops of a union of open sets are products of loops in the pieces | `VanKampen.lean` |
| Compact sets in a sphere, or in circle times sphere, with an acyclic and simply connected complement; no duality is used | `SphereComplement.lean`, `CircleComplement.lean` |
| Gluing along a wall: the group is an HNN extension, and the space is aspherical if wall and rest are | `WallAspherical.lean` |
| Attaching cylinders to the complex of cliques of a graph keeps it aspherical | `Realized.lean`, `Loops.lean` |
| Davis' theorem for a space with corners and mirrors | `Davis.lean` |
| If a group without homology acts on a space without homology, and the map to the quotient is a covering, then the quotient has no homology | `Bridge.lean` |
| Groups that act on trees, and when they have no homology | `MatchHNN.lean` |
| The complete fan of a flag complex, and its links | `Fan.lean` |
| A map from a closed connected manifold to a connected manifold of the same dimension (at least 2) that covers some open set exactly once is onto on the fundamental group, if the top homology of the first manifold is not zero | `CoversOnceOnto.lean` |
| The top homology of a closed manifold is `0` or the integers; maps that cover an open set once | `ManifoldDegree/TopClass.lean` |
