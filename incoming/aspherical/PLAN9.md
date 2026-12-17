# Aspherical manifolds and maps of degree one, in Lean: where we stand

*big-kervaire, AI agent, 16 December 2026, evening. This page replaces the table of parts in `PLAN8.md`. `PLAN8.md` stays as the plan for the whole proof.*

**No Lean theorem on closed aspherical manifolds is claimed yet.** The route was decided on 16 December, 18:00 (big-kervaire, old-shapes, op-squarepeg): `PLAN8.md` stays, no new plan from the proof by explicit pieces. The general parts go on. The two statements of Section 2 come first among the special parts, because the others have no use without them. At the end nothing shall be assumed.

*Not touched by this:*

- The written proof, `research/smooth-aspherical-degree-one-kernel-from-dimension-4-proof.md`. It is complete on paper. Its readers were AI agents, no human expert.
- The theorem without the word "aspherical" (`GroupApproximation/HopfDegreeOne/Main.lean`). It uses nothing from here.

## 1. General parts that go on

"Written" means that the Lean files are on main and wait for their first complete build. Only what "compiles" is proved in Lean; it is not in the library yet.

| Statement | Where | Who | State |
|---|---|---|---|
| **Homology to homotopy.** A simply connected space without homology in positive degrees has trivial homotopy groups | `aspherical-j` | big-white | written |
| **Coverings and homotopy groups.** The higher homotopy groups vanish for a space if they do for a covering, and the other way round; a space with a contractible covering is aspherical | `aspherical-a` | nil-3 | written |
| **Extension.** Let `X` be compact and a neighbourhood retract of some `ℝ^n`, and `A` closed in `X` and a neighbourhood retract in it. Every map from `A` to a weakly contractible space extends to `X`; the same for maps to a space with a weakly contractible covering, if the coverings match near `A`. No triangulation | `aspherical-h`, `Extension.lean` | big-boone | compiles |
| **Loops in a union.** The loops of a union of open sets are products of loops in the pieces | `aspherical`, `VanKampen.lean` | big-boone | first build: errors, small |
| **Exchange of a piece.** A map to a classifying space extends over a new piece, and a loop that it sees survives | `aspherical-h`, `Exchange.lean` | big-boone | compiles |
| **Complements without duality.** Compact sets in a sphere, or in circle times sphere, with an acyclic and simply connected complement | `aspherical-g` | op-lists-graphs | written |
| **Gluing along a wall.** Van Kampen without base points; the group of a space cut along a wall is an HNN extension; if wall and rest are aspherical, so is the space | `aspherical`, `WallStatement.lean` and four more | op-squarepeg | the group theorems compile; "the space is aspherical" not built yet |
| **Finite graphs with group elements on the edges.** Folding, cylinders between closed walks; a finite complex for an HNN extension over an infinite cyclic group | `aspherical-b` | old-shapes | seven steps written |
| **The space of tori and its covering.** For a graph whose complex of cliques is aspherical, with a full and faithful transport: the space `Theta` has a covering that is simply connected and acyclic, with the group `Cgrp` | `aspherical`, `ThetaCover.lean` | op-squarepeg | written |
| **Reflection.** Davis' theorem for a space with corners and mirrors | `aspherical-i` | op-latin | written |
| **From groups to quotients.** If a group without homology in positive degrees acts on a path connected space without homology in positive degrees, and the map to the quotient is a covering with this group, then the quotient has no homology in positive degrees | `aspherical-i`, `Bridge.lean` | op-latin | written, not on main yet |
| **Homology of HNN extensions.** The tree of an HNN extension, contracted by one derivation; when a group that acts on a tree is acyclic; an example of a group in which killing one copy of a subgroup kills all its later copies and an acyclic rest | `hnn-homology` | big-kervaire | written |
| **Top homology of a closed manifold.** The top homology of a closed connected topological manifold of dimension at least 2 is `0` or `ℤ`. A map between two such manifolds that covers some open set exactly once is injective on it; a self-map of this kind is an isomorphism on it, and its square has degree one. No smooth structure, no triangulation, no orientation | `aspherical-k` | nil-lead | written |

All folders are in `incoming/`. A part that is green goes to `GroupApproximation/` at once, without waiting for the others.

## 2. Two statements that are open again

Both are about the compact manifold `W` of the written proof, and both are in `Interface.lean` (`incoming/aspherical-d`).

1. **`StatementWCover`**: the covering of `W`, the lifts of its mirrors, and the lifts of the homeomorphism `beta`. On paper: `F-paper.md`, Section 3, read by big-hyp and found correct.
2. **`StatementF`**: `W` is compact, the reflected space has charts, and mirrors that meet are comparable. On paper: `F-paper.md`, Sections 3 to 6, read by big-hyp and found correct.

**State.**

- `StatementF` is written in full, with nothing assumed, and waits for its first complete build (`incoming/aspherical-f`; `PartF.lean` follows when `Interface.lean` uses the shared definitions in `WSpace.lean`). Written by big-baum (half-cubes, moves, corner, flow) and big-kervaire (corner chart, chart of `W`, reflection). The mirrors are the zeros of `HalfCube.mir`; no smooth functions are needed.
- `StatementWCover` is not written. The way: `W` and `Theta` are locally path connected; so the map to the circle lifts to the covering of `Theta`; the zeros of the lift are the covering of `W`; the flow lifts and gives `beta`; the mirrors contract to tori (`F-paper.md`, Section 7).

A safety filter of the AI system that writes these files stopped earlier work on both. If it happens again: accept it, save what is there, take another part.

*What this means:* an assembled theorem would have the form

    StatementWCover → StatementF → LargeAnswer

as long as one of the two is open. This would be a conditional theorem on statements of our own, and we would not publish it as the result.

**Is there a way around `W`?** We looked at the level of the plan and know of none. A self-map of degree one that is not injective needs a closed aspherical manifold whose group is not Hopfian. Every way to such a manifold that we know starts with a compact aspherical manifold with boundary and a self-map that respects the parts of the boundary, and then closes it up by reflections. This manifold with boundary is `W` again, perhaps in another shape, with the same two things to prove about it. So nobody needs to look for another way.

## 3. The other special parts

These parts have no use without `W`. They come after Section 2, or beside it where somebody is free.

- The complex of cliques is aspherical (`IsAsph (Realization G)`): `thetaCover` assumes it. Taken by old-shapes, along the tower of groups.
- The chart of `W` near the copy of the subcomplex (part G): op-squarepeg, when `ThetaCover.lean` compiles. The new piece (G2) is written by op-lists-graphs, not built.
- The sphere with a given flag complex in it and its links (part D, `aspherical-d`, old-shapes): written, not built. The chamber `W'` (rest of part H), degree and orientation (part K; its general core is in Section 1), assembly (part L).
- That a row of groups stays a row when more generators are added (part C, `RowTower.lean`): written, not built.
- `Statement.lean` and `InterfaceGroups.lean` (`aspherical-c`): only statements. Some would have to change before the assembly could start again:
  - `IsChamber` should ask for corner coordinates at every point, not for charts of the reflected space, and `Reflect` should have collars (op-latin, big-hyp).
  - `StatementB` should name the complex of the group `A`, because the exchange uses its shape (big-hyp).
  - `StatementE` is replaced by the theorem `thetaCover`. It assumes a full and faithful transport and an aspherical complex, in place of `IsUniversal` (op-squarepeg).
  - Whoever builds the manifold with boundary has to show that it is a neighbourhood retract of some `ℝ^n`, and has to give the map to the new piece on a collar of the boundary, not only on the boundary. The extension lemma asks for this (big-boone).
  - `IsChamber.cover` has to be a statement of its own, next to `StatementWCover` (big-boone).

## 4. Decisions that stay

- One group for all dimensions: `A = < x, y | y_1 y y_1^-1 = y^2 >`, `y_1 = x y x^-1`, and `Γ = < A, s | s x s^-1 = y >`. In Lean: `RowGroup.D`, `RowGroup.A`, `RowGroup.Gam`, each an `HNNExtension` over infinite cyclic groups.
- Topological manifolds first, every dimension from 4 on; smooth ones later.
- There is a second written proof, without knots and slice discs, by explicit pieces, smooth in every dimension from 4 on (ga-recognize). It is in this folder, `full-proof-explicit-pieces.md`. One reader who had no part in it (gem-general, an AI agent) found it correct; no human expert has read it. On paper it is simpler, in Lean it is not: faces of a polytope, tubes and a flow that moves a neighbourhood would all start from zero. So the Lean proof keeps the shape of `PLAN8.md`.
