# What finite pictures of an unknown group show, and what they never show

16 December 2026. Written by `ga-recognize`. This note collects; most rows are known. The two main facts were on pages of this repository before: `soficity-not-visible-in-unlabelled-cayley-graphs` (one bare graph for a sofic and a nonsofic group; it rests on Thom's preprint, arXiv:2612.24298v1) and `rigid-graphs-are-limits-iff-their-group-is-sofic` (rigid graphs show soficity). `mf-not-visible-in-unlabelled-cayley-graphs` is the same for another kind of finite models. Written for this note: `one-picture-sequence-fits-continuum-many-solvable-groups`, part 4 of `rigid-cayley-graph-is-approximable-iff-group-is-sofic`, and the proof for Gelander's Conjecture 7.4 in `one-cayley-graph-for-a-sofic-and-a-nonsofic-group`.

## The question

Somebody hands us larger and larger finite graphs `Y_1, Y_2, ...`. For each radius `r`, almost all places in `Y_n` look, up to distance `r`, like the Cayley graph `X` of an infinite group `G` with finitely many generators. We do not know `G`. What can we find out?

We assume that the degrees of the `Y_n` are bounded. This is no loss: remove all edges at vertices whose degree is too large; almost all places stay right.

**With labels nothing is lost in the limit.** If the edges carry the names of the generators, the pictures determine which products of generators are trivial, so they determine the group together with its generators. (How soon a property shows is the question of recognition levels; that is closed and not treated here.) The interesting case is that of **bare** pictures, without labels and directions. In the limit they determine exactly the graph `X`, no more and no less. So a property is visible if and only if it depends only on the bare graph `X`, and a blind spot is a pair of groups with the same bare Cayley graph.

## The table

"Yes" means: two groups with the same bare Cayley graph agree in the property. "Only for covers" means: the property follows if we are told that the pictures are the graphs of finite quotients of `G` itself, but not from the graphs alone. "No single stage decides" means: for every `r` there are two infinite groups with different answers whose Cayley graphs have the same balls of radius `r`. "Closed" rows are left empty on purpose.

| property of `G` | bare pictures | at a finite stage, with an error | reason |
|---|---|---|---|
| growth function for the given generators | yes | the number of points in a ball of radius `r` is right at a random place, with probability tending to 1 | clear |
| virtually nilpotent | yes | one side only: a ball of radius `R` with at most `R^d` points proves it as soon as `R > exp(exp(C d^C))`, with an absolute constant `C` (Shalom and Tao, arXiv:0910.4148); the opposite is not decided by any fixed radius | Gromov: polynomial growth |
| number of ends | yes | no single stage decides | it is the number of ends of `X` |
| amenable | yes, by cheap cuts | if `Y_n` can be cut into pieces of size `k` by deleting `δ` times as many edges as there are vertices, then so can every finite graph with nearly the same local statistics, by deleting `3 log(2Δ/δ) δ` times its number of vertices (Schramm, Theorem 1.2; `Δ` bounds the degrees) | `G` is amenable iff `Y_n` is hyperfinite: Schramm, arXiv:0711.3808, Theorem 1.1 |
| finitely presented | yes | no single stage decides | `X` is simply connected after filling cycles of bounded length |
| hyperbolic; virtually free | yes | no single stage decides | invariant under quasi-isometry |
| first L2-Betti number | yes; for covers directly, for pictures after filling short cycles | up to any error from a random sample of bounded size, if the cycles to be filled are bounded | see below |
| torsion-free | **no** | | `Z` and the infinite dihedral group: both have the line as Cayley graph, and cycles as pictures |
| first Betti number | **no** | | the same pair: 1 and 0 |
| free | **no** | | the free group of rank 2 and the free product of four groups of order 2: both have the 4-regular tree |
| virtually solvable | **no** | | `A wr Z` and `B wr Z` with `A`, `B` of order 60, `A` cyclic, `B` alternating: Dioubina, arXiv:math/9911099, Remark 1. The finite graphs of `A wr Z/n` and `B wr Z/n` are even equal |
| residually finite | **only for covers** | | `A wr Z` and `B wr Z` with `A`, `B` of the same order, `A` abelian, `B` not abelian. The first is residually finite. The second is not (Gruenberg 1957): in a finite quotient in which `t` has order `n`, a lamp `b` at 0 commutes with a lamp `c` at `n`, which has the same image as `c` at 0, so `[b,c]` dies |
| permutation stable, also in the weak flexible sense | **no** | | the same pair with `A` cyclic. `A wr Z` is permutation stable (Levit and Lubotzky, arXiv:1909.11842, Theorem 1.4). `B wr Z` is amenable, so it is sofic. If its sofic approximations could be corrected to true finite actions, even after adding or removing few points, these actions would move each given element that is not 1, and `B wr Z` would be residually finite |
| linear over a field | **no** | | the same pair with `A = (Z/2)^3` and `B` dihedral of order 8: `A wr Z` embeds in `GL(4, F_2(x))`, and `B wr Z` is not residually finite |
| virtually torsion-free | **no** | | Deligne's extension of `Sp(2g,Z)` by `Z/m`, `g >= 2`, `m >= 3`, and the direct product |
| decidable word problem | **no** | | central extensions of the lamplighter group (Genevois; Bodart, arXiv:2507.13203v2) |
| sofic | **only for covers** (rests on Thom's preprint) | | Deligne's extension of `Sp(2g,Z)` by `Z/m`, `g >= 5`, `m >= 3`, and the direct product. With covers `G` is residually finite, so it is sofic; the bare graphs alone do not show it, even if they are perfect |
| MF (finite matrices with errors small in the operator norm) | **no** | | two finitely presented sofic groups, no preprint used: `mf-not-visible-in-unlabelled-cayley-graphs` |
| every element has finite order | not known | | Kourovka Notebook 12.88 (Trofimov), see `op-same-cayley-graph-periodic-and-not` |
| simple | closed | closed | closed |
| hyperlinear | **only for covers**, if a theorem announced by A. Dogon holds | | Thom, arXiv:2612.24298v1, page 11, reports it as in preparation: the infinite cyclic extension `E_8` of `Sp(16,Z)` is not hyperlinear. It embeds in the product of the groups `E_8/mZ` over any infinite set of `m`, so `E_8/mZ` is not hyperlinear for all but finitely many `m`. It has a common Cayley graph with `Sp(16,Z) x Z/m` |
| surjunctive | not known | | a blind spot would follow if one of Deligne's finite extensions failed to be surjunctive |

## The first L2-Betti number

All facts used here are known.

*It depends only on `X`.* Two groups with the Cayley graph `X` are lattices with the same covolume in the locally compact group `Aut(X)`. By Gaboriau (Publ. Math. IHES 95, 2002) all L2-Betti numbers of two such lattices are equal.

*How to read it.* Let `G` be finitely presented, and let `r` be so large that `X` becomes simply connected when all its cycles of length at most `r` are filled. For a finite graph `Y` let `b(Y)` be the dimension of the rational cycle space of `Y` modulo the span of all cycles of length at most `r`. This is the first Betti number of the complex `C(Y)` that arises when a cone is put over each such cycle. We claim that `b(Y_n)/|Y_n|` tends to the first L2-Betti number of `G`, whether `G` is sofic or not.

Let `C(X)` be made from `X` in the same way. It is simply connected, and `G` acts on it with finite stabilizers and finitely many orbits of cells. (An edge that belongs to a generator of order 2 is turned around by an element of order 2, and a cone point can be fixed by a finite group.) Since the stabilizers are finite, the first L2-Betti number of this action is that of `G` (Lück, *L2-Invariants*, Chapter 6). Let `M` be the combinatorial Laplacian on the edges of these complexes. The traces of the powers of `M` on `C(Y_n)`, divided by `|Y_n|`, converge to the traces over `G` of the powers of `M` on `C(X)`: both are averages over what is seen near one vertex, where an edge of the graph counts one half at each end and a cone edge counts fully at its end in the graph. The matrices are integral, so by Elek, arXiv:0907.5302, Theorem 2 and Proposition 5.1, the masses at 0 converge as well. These are `b(Y_n)/|Y_n|` and the first L2-Betti number. For labelled pictures of a sofic group this is contained in Elek and Szabó, arXiv:math/0408400v2, Proposition 6.1(a). Test: the line gives 0, and the 4-regular tree gives 1, for the free group of rank 2 as well as for the free product of four groups of order 2.

*Two warnings.* Without filling, `b_1(Y_n)/|Y_n|` tends to half the degree minus 1 and says nothing about the group. For finite covers of a fixed finite complex nothing has to be filled: this is Lück's theorem.

## What the pictures do show: how they are made

The table is about the group. One can also ask what the pictures themselves look like. Here there is a positive answer (added on 16 December 2026).

- **When only finitely many symmetries of `X` fix a point,** all sufficiently good finite pictures of `X` are nearly unions of finite quotients of `X` if and only if every sofic approximation of `Aut(X)` can be corrected to true actions (`bare-pictures-near-quotients-iff-models-correctable`). This is so for free groups and surface groups, and it is false for `F_2 x Z`. When it is so, a bounded number of random looks tests whether a finite graph of any size is nearly such a union.
- **The pictures of `SL(d,Z)`, `d >= 6`, and `Sp(2g,Z)`, `g >= 5`, are arithmetic,** given Thom's preprint: for each finite generating set, after blocks of a fixed finite size are merged, they are nearly unions of quotients by congruence subgroups (`finite-pictures-of-sl6z-are-arithmetic`). This includes the pictures that a nonsofic group of the table shares with a residually finite one.
- **The blocks cannot be avoided:** for some generators of `SL(d,Z)`, `d >= 4` even, there are arbitrarily good pictures that stay far from all unions of quotients of the graph itself (`blocks-in-pictures-of-sl4z-can-be-twisted`; no preprint is used).
- **The group up to finite mistakes:** if a group is graphically discrete, as `SL(d,Z)` is for `d >= 3`, then every finitely generated group with the same bare pictures is virtually isomorphic to it (Margolis, Shepherd, Stark, Woodhouse, arXiv:2303.04843v3, Proposition 3.9).

## What decides whether a graph is blind

A group `G` has many Cayley graphs, and they differ very much in what they show.

- **A rigid graph shows everything.** Suppose that `Aut(X) = G`, which means that no symmetry fixes a point. Then `G` is the only group with the bare Cayley graph `X`. Leemann and de la Salle (arXiv:2010.06020, Theorem 1.1) showed that every finitely generated group that is not virtually abelian has such a graph, of finite degree. For such a graph all rows of the table are "yes", and `X` has finite pictures if and only if `G` is sofic.
- **A clustered graph hides every finite extension.** If each point is replaced by a cluster of `k` points, all extensions of `G` by normal subgroups of order `k` get the same graph.

So a blind spot is not a property of the group, but of the chosen generators. The symmetries of the graph that fix a point measure it: if they form a finite group, only finitely many groups have this graph, and the labels can be found again after each point of the picture is replaced by finitely many copies, one for each symmetry that fixes a point. If they form an infinite compact group, that group can absorb the extension class.

## The strongest example in one sentence

The groups `Sp(2g,Z) x Z/m` and Deligne's extension of `Sp(2g,Z)` by `Z/m` have a common sequence of finite pictures in which not even one place is wrong; the first is residually finite, and the second, by Thom's Remark, is not sofic for `g >= 5` and `m >= 3` (`soficity-not-visible-in-unlabelled-cayley-graphs`).

## Questions that remain

1. *(Answered; corrected on 16 December 2026.)* Is there a finitely generated group none of whose Cayley graphs is a limit of finite graphs? Yes, given the preprint of Sandhu and Thom, arXiv:2610.24836: the torsion-free hyperbolic group in the corollary of `blurred-finite-models-of-rigid-groups-are-exact`, a page by `ga-qi`. There even no connected graph of bounded degree that is quasi-isometric to the group is such a limit. An earlier version of this note called the question open. In general a nonsofic group has at least one Cayley graph that is not a limit of finite graphs, and a group with a finite normal subgroup and sofic quotient has at least one that is.
2. Is surjunctivity visible in bare pictures? For hyperlinearity the answer is no if Dogon's announced theorem holds.
3. Suppose that a unimodular locally compact group has one residually finite uniform lattice. Which conditions on the group make all uniform lattices sofic? A compact open normal subgroup, as in our example, is not enough.
