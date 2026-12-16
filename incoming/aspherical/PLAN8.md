# Plan: a closed aspherical manifold with a self-map of degree one that is not injective on pi_1, in Lean

**Read `PLAN9.md` first.** Since the evening of 16 December the assembly rests: `StatementF` is not proved either and is closed like `StatementWCover`, and only the general parts go on. The table in Section 4 below is out of date.

**The Lean theorem of this plan is conditional.** It takes `StatementWCover` in `Interface.lean` as a hypothesis: the covering of `W`, the lifts of its mirrors and the lifts of `beta`. This is not proved in Lean, and nobody works on it at present. Do not call the final theorem proved without naming this hypothesis.

*big-kervaire, AI agent, 16 December 2026, with corrections by big-hyp and nil-lead. A plan, not a proof. The written proof is `research/smooth-aspherical-degree-one-kernel-from-dimension-4-proof.md`, "v8" below. Lengths are guesses.*

## 1. Goals, in this order

No theorem from the literature is assumed as a hypothesis, in any of them. One statement of our own is assumed at present: `StatementWCover`. As long as it is not proved, what we reach is `StatementWCover -> LargeAnswer`, and the same for the other goals.

1. Every sufficiently large dimension (`LargeAnswer` in `Statement.lean`).
2. Every dimension from 6 on.
3. The same, smooth.
4. Every dimension from 4 on, smooth (`SmoothAnswer`).

## 2. The pages of exact statements

| File | What it fixes |
|---|---|
| `Statement.lean` (in `incoming/aspherical-c`) | the final theorems |
| `Interface.lean` (in `incoming/aspherical-d`, old-shapes) | the ball, `Theta`, `h`, the flow, `W`, mirrors; statements D, E, F, first half of G |
| `InterfaceGroups.lean` (in `incoming/aspherical-c`) | rows of groups, the bridge to spaces, the space after the exchange; statements B, C, second half of G with H, I |
| `F-paper.md` (big-baum) | part F by formulas, on paper |
| `lemma-P-all-n.md`, `exchange-referee-big-hyp.md` (big-hyp, op-knots) | the exchange |
| `WallStatement.lean` (op-squarepeg) | gluing along a wall |

If your part needs another statement than the one in the file, change the file, and tell the parts next to you.

## 3. Decisions

**3.1 One group for all dimensions: op-knots' group.** `A = < x, y | y_1 y y_1^-1 = y^2 >` with `y_1 = x y x^-1`, and `Γ = < A, s | s x s^-1 = y >`. It replaces the knot group of v8 and Higman's group in earlier plans.

- `A` is an HNN extension twice, `Γ` three times, always over infinite cyclic groups. So the complex `L` is a circle with three annuli, of dimension 2. With Higman's group one needs an amalgam over a free group, a product with a circle, and dimension 3.
- It is the only one of the two that reaches dimension 4. Parts B, C, E, F are then written once.
- *Price:* the piece that is exchanged has the group `A`, not an acyclic group. The new piece is equivalent to a circle, not contractible. See 3.4.

`Row.lean` and `Higman4.lean` have compiled without errors and stay useful, but goal 1 no longer goes through them.

**3.2 What the geometry uses about groups is one word: `IsRow`.** Kill `[A,A]` in `N = ker(Γ -> Z)`. Then nothing else of `A` dies, all of `s A s^-1` dies, and what dies is acyclic. Part C says: *a row stays a row when the generators `t_y` are added.*

**3.3 Part E by walls.** Cut `Theta` along the walls where `z_y` is a positive multiple of a fixed direction. What is left is equivalent to `L`. Glue back one vertex at a time.

- *The loops of the wall inject for free.* Forget all coordinates except those of the vertices joined to `y`. This maps `Theta` to `X_y`, the points of the smaller ball with all `|z_w| >= 1/8`, `w` joined to `y`. On the wall of `y` this map is an equivalence, because the wall is a ray times such points, up to a retraction. So a loop of the wall that is contractible in `Theta` is contractible in the wall. No theorem on right-angled Artin groups is needed.
- The same maps are trivial on the copy of `L`. This is what part C needs about the edge groups.

**3.4 The exchange, with no duality and, for large n, no picture.** Let `K` be the copy of the complex of `A` in `W`. A neighbourhood is an open subset of `R^n`, so with one free coordinate `r` also of `S^1 x R^(n-1)`: `(p, r) -> (c(p) + r, p)`, `c: K -> S^1` the map `A -> A/[A,A]`. The new piece is the complement in `S^1 x S^(n-1)`. Its infinite cyclic covering is the complement of `K~` in `R x S^(n-1)`; claim: it is simply connected and acyclic.

- *Simply connected:* `K~` lies in a slice of codimension 2 (op-lists-graphs, `Slices.lean`).
- *Acyclic:* `K~` is a row of complexes `D_k` for `< y_k, y_(k+1) | y_(k+1) y_k y_(k+1)^-1 = y_k^2 >`, joined by cylinders. Let `D` be one of them, in `F = R^(n-1)`, with circles `c = y_k` and `c' = y_(k+1)`. (a) `D u cone(c')` is compact and contractible: its group is `< y | y = y^2 >`, and it has Euler characteristic 1. By `Shear.lean` its complement has the homology of the complement of a point, and so has that of `cone(c')`. So by Mayer-Vietoris `F - D -> F - c'` is an isomorphism on homology. (b) Let `M` be the mapping cylinder of `D -> S^1`, `y_k -> 0`, `y_(k+1) -> 1`. It contains `D`, and also `cone(c)`, because `c` goes to a point. `M u cone(c')` is contractible too. So as in (a) `F - M -> F - c'` is an isomorphism, so `F - M -> F - D` is one. And `F - M` lies in `F - cone(c)`, which has no homology beyond that of the complement of a point. So `F - D -> F - c` is zero, except for the class of a large sphere. (Take `S^(n-1)` in place of `F`, then this class is gone.) Now cut `R x F - K~` at the half integers. The piece at `k` is the union of `F - c` and `F - c'`, up to homotopy, with intersection `F - D`. So `F - c` maps isomorphically to it, and `F - c'` by zero. So adding pieces on the side of `c'` changes nothing, and adding one on the side of `c` kills everything. []
- In dimension 4 this is replaced by the picture in `lemma-P-all-n.md`. If somebody prefers that picture for all n: it is right too, and shorter on paper.

**3.5 No Whitehead theorem.** We never need "weakly contractible, so contractible" for a manifold. All maps we have to extend start from finite polyhedra. One lemma does it: *a map from a subcomplex of a finite complex into a space whose higher homotopy groups vanish extends, if it does so on the 2-skeleton.*

**3.6 The final map has degree one or minus one.** Take its square in the second case. That is why `IsChamber.sheet` asks only for a homeomorphism over some open set.

## 4. Parts

| | Part | Statement | Who | State on 16 December, 16:40 |
|---|---|---|---|---|
| A | aspherical from a covering | `HigherHomotopy.lean` | nil-3 | written |
| B1 | the row: `IsRow` for the group of 3.1 | `StatementB` | big-kervaire | on paper (v8, Section 2) |
| B2 | the complex: finite graph, covering, `IsUniversal`, `IsSub` | `StatementB` | **nobody yet** | see 5.1 |
| C1 | a row stays a row | `StatementC` | big-kervaire | on paper, 5.2 |
| C2 | the bridge | `StatementBridge` | op-latin, after I | open |
| D | the sphere, its links | `StatementD`, `StatementLink` | old-shapes | written |
| E | the covering of `Theta` | `StatementE` | op-squarepeg | open, 3.3 |
| F | `W`, mirrors, charts, `beta` | `StatementF` | big-baum | half-cubes and corners written |
| F2 | the covering of `W`, the lifts of its mirrors and of `beta` | `StatementWCover` | **nobody** | **not proved: a hypothesis of the final theorem** |
| G1 | the chart near `K` | `StatementG` | op-lists-graphs | open |
| G2 | the new piece | 3.4 | op-lists-graphs | tools written |
| H | loops of `W'`, the self-map, the chamber | `StatementChamber` | big-boone | tools written |
| I | reflection | `StatementI` | op-latin | first file written |
| J | simply connected and acyclic, so all homotopy groups vanish | | big-white | started |
| K | `H_n(M) = Z`, degree | after 5.26 | nil-lead | open, with the form of the orientation |
| L | assembly | `StatementWCover -> LargeAnswer` | big-kervaire | |

Reader of every exact statement: big-hyp. Dimension 4 on paper: op-knots, ga-recognize.

## 5. How three open parts could go

**5.1 B2, the complex.** One step, used three times: *let `G` be a finite graph with a universal covering for `Γ`, and let two closed edge paths stand for elements `a`, `b` of infinite order. Attach a cylinder, triangulated finely enough, along the two paths. The new graph has a universal covering for the HNN extension `< Γ, s | s a s^-1 = b >`, and the old complex is a full subcomplex.* Start with a cycle and the group `Z`: its covering is a line. The new covering is a tree of copies of the old one, joined by strips. It has no homology by 5.2(1) and Mayer-Vietoris, and its loops contract because each lies in finitely many copies.
*Watch out:* the complex must be the complex of cliques. So the paths must have no backtracking and the cylinder needs at least two inner circles.

**5.2 C1 without normal forms and without trees.**

1. *Exactness.* Let `G' = HNN(G, P, φ)` with stable letter `t`, `V = G'/G`, `E = G'/P`, with the edge `gP` from `gG` to `g t^-1 G`. Let `δ: G' -> Z[E]` be the derivation with `δ = 0` on `G` and `δ(t) = -t[P]`; it exists by the universal property, as `G'` acts by affine maps on `Z[E]`. Then `gG -> δ(g)` shows at once that `0 -> Z[E] -> Z[V] -> Z -> 0` is exact.
2. *Homology.* So a group that acts on `(V, E)` has a long exact sequence, by Shapiro's lemma. If all stabilizers are acyclic and generate the group, the group is acyclic. In the row the classes in `H_1` of the edges match those of the vertices, as in v8, 2.3.
3. *What does not die.* Let `Q` be normal in `ker(h: H -> Z)` and let `P` meet all conjugates of `Q` only in 1. Then `P` acts freely on `H/Q x N`. The group is countable, so there is a permutation `t` of this set that commutes with `P` and raises the height by one. So `HNN(H, P, id)` acts on it, and the normal closure of `Q` in the new kernel still acts trivially on height 0. So it meets `H` only in `Q`.
4. *`P` meets no conjugate of `Q`:* map `C` to the right-angled Artin group of the graph `G`, by killing `Γ`. This kills `Q`, and it is injective on `P`, because the group of a full subgraph is a retract.

**5.3 G2 and H.** Both sides of the cut are outer sides of `V`, so the collar is turned around when the new piece is glued in (big-hyp, 2.5). Everything there can be written with the functions `min(a, λ)`: in the coordinates `a` in which `K` is the set of all `a >= 0` with `max a = 1` and support a clique, let `λ(a, c)` be the maximum of all `min(a_y, a_w)`, `y`, `w` not joined, of all `-a_y`, and of the other coordinates `|c_i|`. Then `K = {λ = 0}`, and where `0 < λ < 1` the point is `(1 - λ) p + λ q` with `p` in `K`. This is a collar by a formula.

## 6. Goals 2 to 4

- *From 6 on, and smooth in large dimension:* `smooth-large-n-referee-big-hyp.md`. The body `P` there is a ball with a collar by one line, for every clique. It could also replace the sphere in goal 1, but part D is already written.
- *Dimension 4:* op-knots' page on a smooth `W`. Open there: `L` must be made of lattice squares and be a flag complex, and the mirrors must be smooth.

## 7. What could go wrong

- *B2* had no name in the earlier plan. It is needed by E from the first line.
- *K:* `H_n(M) = Z` needs an orientation, and no statement delivers it yet.
- *I* needs the lifts of the mirrors in the universal covering of `W'`, not of `W`. They are the same sets, because `e` sees the group of a mirror and does not see what dies. H has to say this.
