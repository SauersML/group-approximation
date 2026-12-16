# How many yes/no questions does infinity need?

Programme C, 2026-12-16. Main open question: `five-yes-no-questions-do-not-need-infinity`. Names in `code` are pages in `research/`.

*Correction, later the same day:* the first version of this note gave the bounds 4 and 214 and called four questions open. Gao, Yu and Zhi had already proved more ten days earlier. Our searches had missed their paper.

## For a curious person

Two players sit in separate rooms. A referee asks each of them a yes/no question and pays them according to the two answers. They may not talk, but they may share entangled particles. With more particles they can sometimes do better. **Is there a game in which infinitely much entanglement beats every finite amount by a clear margin?**

For a long time nobody knew. In 2020 Ji, Natarajan, Vidick, Wright and Yuen showed that such games exist. Theirs is enormous. This autumn much smaller ones were written down.

So a new question can be asked, one with a number as its answer: **how small can such a game be?** Since this month we know that four questions are never enough and that eight are enough (Gao, Yu and Zhi). So infinity begins to matter at 5, 6, 7 or 8 questions, and nobody knows for certain at which.

It also matters *which* questions the referee combines. Draw a dot for every question and a line between two dots if they are asked together. For some drawings no payment rule whatsoever makes infinite entanglement useful. We call these drawings **tame**. If you remove a line from a tame drawing, or shrink a line to a point, it stays tame. A famous theorem of Robertson and Seymour then says that a *finite list* of forbidden drawings decides everything. We do not know a single drawing on that list for certain. But each of them must contain one of the two small drawings in the lower row.

![Six small graphs: K4, the 5-cycle, the gem and the domino are tame; the 3-sun and K4 with a subdivided edge are open](small-quantum-games-graphs.svg)

*"Better" here means better by a margin, not just harder to reach.* There are games whose best value no finite strategy reaches, although finite strategies come as close as one likes. That is a different phenomenon, and it is conjectured for a famous game with three questions for each player, the inequality I3322 (Pál and Vértesi, arXiv:1006.3032).

## For an expert

A *yes/no game* on a finite graph `H` has a bias `b_i` for every vertex and a coupling `r_ij` for every edge. A strategy is a family of symmetries `X_i` (`X_i = X_i*`, `X_i^2 = 1`) in a von Neumann algebra with a faithful tracial state `τ`, and it earns

    F(X) = Σ b_i τ(X_i) + Σ r_ij τ(X_i X_j).

`v_fin` is the supremum over matrix algebras, `v_inf` the supremum over all tracial algebras. These are the synchronous finite-dimensional and commuting-operator values.

**Definitions.**
- `N` is the smallest number of vertices of a game with `v_fin < v_inf`.
- `H` is *tame* if `v_fin = v_inf` for all games on `H`.
- `δ(n)` is the largest value of `v_inf - v_fin` over games with `n` vertices and `Σ|b_i| + Σ|r_ij| = 1`.

By Russell's theorem the existence of a single group that no matrices can imitate already implies that `N` is finite. So `N` and `δ` turn the yes-or-no question "does Connes' embedding problem fail?" into a number and a function: how early does it fail, and by how much?

### First theorems

| Statement | Page |
|---|---|
| **`5 ≤ N ≤ 8`.** A theorem of Gao, Yu and Zhi (arXiv:2612.09484), not ours | `infinity-needs-5-to-8-yes-no-questions` |
| Tame graphs are closed under minors, and tameness is decided block by block. If two questions meet all pairs, there is a closed formula for the value, and 2×2 matrices reach it | `yes-no-games-tame-graphs-are-minor-closed` |
| Every cycle is tame. The value is the larger of two numbers: the best value with fixed answers, and the best value of the game without biases. No mixture of biases and entanglement does better | `yes-no-games-on-cycles-do-not-need-infinity` |
| **Every graph without a `K_4`, gem or domino minor is tame.** The gem is a 5-cycle with two chords from one vertex, the domino a 6-cycle with a long chord. One lemma is checked by an exact computation | `yes-no-games-without-k4-gem-domino-minor-are-tame` |
| **The gem and the domino are tame too.** A game can need infinity only if its graph has the 3-sun (a triangle with a triangle on each side) or `K_4` with one subdivided edge as a minor. All fans and ladders are tame. (For graphs that contain `K_4` this uses the theorem on four questions.) | `yes-no-games-without-3-sun-split-k4-are-tame` |
| For three symmetries `A, B, C` matrices can copy the full joint laws of `(A,B)` and `(A,C)` together with the number `τ(BC)`. This is the tool for the line above | `two-pair-laws-of-symmetries-have-matrix-models` |
| **Infinity needs an expander.** In a best strategy of a game with `v_inf - v_fin = δ > 0` every finite-dimensional piece leaks, by at least a fixed multiple of `δ` per dimension. So slow growth of the algebra excludes a margin | `yes-no-games-that-need-infinity-have-a-gap` |
| On the 3-sun infinity can win only if all three outer triangles are frustrated (the product of the three couplings is negative), and then each pair of middle questions meets at one single angle, apart from parts where they commute | `yes-no-games-on-the-3-sun-and-frustration` |
| **An outer question must be torn.** On the 3-sun infinity can win only if at some outer question the bias and the two couplings are the sides of a triangle: none of the three outweighs the other two. So without biases at the outer questions it never wins there | `yes-no-games-on-the-3-sun-and-bias-triangles` |
| Three subspaces that meet pairwise at one fixed angle: there is no list of what they can generate, anything fits in. Still matrices can copy the dimensions if the subspaces are small or in full contact | `three-subspaces-at-one-angle-generate-anything`, `three-subspaces-dimensions-copied-in-two-cases` |
| All graphs without a `K_4` minor are tame if and only if matrices can copy the three pair laws of three symmetries | `yes-no-games-no-k4-tame-iff-pair-laws-copy` |
| If the couplings come from a tree, for instance if all pairs count alike, then `v_fin = v_inf` for any number of questions | `tree-coupled-yes-no-games-do-not-need-infinity` |

All but the first are our own proofs, each read by one AI referee and by no outside expert. They explain several known facts at once: Russell's theorem on three questions is the graph `K_3`, and the five-question example of Dykema, Paulsen and Prakash, where no finite strategy is best, is a game in which all pairs count alike. There finite strategies still come as close as one likes.

**The tool: a conserved current.** For a best strategy the operators `K_ij = r_ij (X_iX_j - X_jX_i)` add up to zero at every vertex, like electrical currents (this relation is known, from Dykema, Paulsen and Prakash and from Russell), and `K_ij` anticommutes with `X_i` and `X_j`. Where one current flows through a whole path, the biases along the path earn nothing, and the game becomes one about vectors. Where it vanishes, neighbours commute. Several independent currents can be handled when the graph can be cut into triangles of which each shares at most two sides with others: then the triangles are copied into matrices one by one and glued.

Without biases nothing happens: if all `b_i = 0`, then `v_fin = v_inf` (Tsirelson). Infinity needs both biases and couplings.

### Explicit separations known today

| Source | Size | Gap |
|---|---|---|
| Ji, Natarajan, Vidick, Wright, Yuen, arXiv:2001.04383 | one game; the authors expect at most `10^20` questions, not proved | 1 against at most 1/2 |
| Gao, Yu, Zhi, arXiv:2610.10248 | linear system: 1,417,152 equations, 1,889,684 variables, three per equation; checked in Lean | infinite value 1; the finite value is below 1 by at least `2^(-2^50003)` |
| `linear-system-of-232-equations-separates-quantum-models`, from Brin's group `2V` | linear system: 232 equations, 191 variables, three or four per equation; or 414 and 379 with three per equation | infinite matrices solve it; for finite ones of any size the error is at least `10^-440` (`explicit-gap-for-linear-systems-from-2v`) |
| `linear-systems-as-yes-no-games-with-unit-payments`, from the same system | a yes/no game with 2035 questions, written down, all payments `±1` | infinite value 3312, finite value at most `3312 - 10^-900` (same page) |
| Wang, Zhi, arXiv:2610.01536 | polynomial in 6 variables, 33 monomials, degree 72 | large, but with enormous coefficients |
| J. Wang, arXiv:2611.02604 | quadratic polynomial in 214 variables, hence a yes/no game | the same |
| Gao, Yu, Zhi, arXiv:2612.09484 | a yes/no game with eight questions exists; checked in Lean | no number given |
| Cleve, Culf, Taller, arXiv:2607.06876 | yes/no games, not explicit | a fixed constant (our reading of their undecidability theorem) |

The two rows from `2V` are results of this project, each read by one AI referee and by no outside expert. The numbers come from a proof of our own that counts how often each equation is used; so `δ(2035) ≥ 10^-904`. This is tiny, but it is a number, for a game that fits on a few pages. The sister page [few-questions-few-equations.md](few-questions-few-equations.md) tells how that list of equations works.

So today a game has either few questions or a gap one could see, never both. If the players may give long answers and only perfect play counts, three questions for one player and four for the other are enough (`three-by-four-questions-capture-synchronous-games`). Fu, Miller and Slofstra (arXiv:2101.11087) prove that for some fixed numbers of questions and answers no algorithm decides which correlations are quantum.

## A counted game from 2V

Brin's group `2V` swaps pieces of Cantor squares, and matrices cannot imitate it. It has a presentation by 185 involutions and 227 equations in which each equation is a product of three or four commuting involutions. Five more equations, with one minus sign, say that one of the swaps is not the identity.

- *Size:* one player gets one of 232 equations and answers with one of at most 8 assignments, the other gets one of 191 variables and answers yes or no. This is not a yes/no game in the sense of this page, because the first player's answers are longer.
- *Infinite strategy:* perfect, in the group von Neumann algebra of `2V`.
- *Gap:* explicit. Matrices of any size solve the equations at best up to an error of `10^-440` (`explicit-gap-for-linear-systems-from-2v`). In the game, with all question pairs equally likely, finite strategies lose with probability at least `10^-1772` (`matrix-gap-of-a-linear-system-bounds-its-game`).
- *Fewer questions:* the same equations give a game with three and four questions and about 17 million possible answers. There finite strategies lose with probability at least `10^-1880` (`explicit-gap-for-the-three-by-four-game-from-2v`).

Exact statements are in `linear-system-of-232-equations-separates-quantum-models`. The page for general readers is [few-questions-few-equations.md](few-questions-few-equations.md).

## A relative of these games (by ga-reduced)

Fourteen equations in four unitary matrices `a, c, k, u`: in every finite size the three matrices `a, c, k` determine a further element, `u^(-1) d u` with `d = kck`, with an error that does not depend on the size. Some infinite systems with a trace leave it open (`fourteen-equations-force-an-unknown`). It is not a game yet, and no margin is known.

## Open problems

1. **Can five yes/no questions separate?** (`five-yes-no-questions-do-not-need-infinity`) If not, what about six and seven? Gao, Yu and Zhi mention a proposed argument for six that they had not yet verified.
2. **Is the 3-sun tame? Is `K_4` with one subdivided edge?** These are the smallest open graphs. For the 3-sun one statement on three subspaces would be enough (`three-subspaces-with-one-angle-per-pair`): if they meet pairwise at one angle each, can matrices copy the dimensions of all the parts? Two cases are done (`three-subspaces-dimensions-copied-in-two-cases`). Left are games with three frustrated outer triangles in which some outer question is torn between its bias and its two neighbours. (The first version of this list had the gem and the domino; both are tame, `yes-no-games-without-3-sun-split-k4-are-tame`.)
3. **Can the three pair laws of three symmetries always be copied by matrices?** (`pair-laws-of-three-symmetries-have-matrix-models`) This is Horn's problem for products. If yes, every graph without a `K_4` minor is tame. If no, some triangle with several further questions on each side is not tame.
4. **A game with at most 1000 questions and a gap of at least 1/1000** (`yes-no-game-with-few-questions-and-visible-gap`). Today we have 2035 questions and `10^-900`. How does `δ(n)` grow?
5. **One graph on the forbidden list.** Any single minimal graph that is not tame, with a proof.

## Who can use this

- *People who bound quantum values with a computer.* The usual hierarchy of semidefinite programs (Navascués, Pironio, Acín) converges to `v_inf`. On a tame graph this is the true finite value, so the bound can be trusted. For all graphs together no algorithm computes the finite value (Cleve, Culf, Taller).
- *Experimenters and theorists of quantum devices.* `N` says how simple a test could be, in principle, that tells infinite from finite entanglement. The tame graphs say which tests are useless for this.
- *Operator algebraists.* `N` is the smallest size at which the failure of Connes' embedding problem can be seen in first and second moments alone.
- *Graph theorists and optimizers.* Tameness is a minor-closed property that comes from quantum games and whose forbidden minors are unknown. The formulas solve a noncommutative version of Max-Cut with fields on the graphs above.

## What is already known, and what we searched

The bounds 5 and 8 are due to Gao, Yu and Zhi (arXiv:2612.09484). The equivalence of Connes' problem with two-answer synchronous games is due to Russell (arXiv:1910.01696). The translation between strategies and traces is due to Paulsen, Severini, Stahlke, Todorov and Winter and to Kim, Paulsen and Schafhauser. The tree theorem rests on the theorem of Bercovici, Collins, Dykema, Li and Timotin on Horn's problem in finite factors. Graph minors were used for *perfect* strategies of linear system games by Paddock, Russo, Silverthorne and Slofstra (arXiv:2205.04645). We found no earlier version of the statements on tame graphs, cycles and trees (web and arXiv, 2026-12-16). MathSciNet and zbMATH were not checked.

## Attempts

- Graphs of treewidth two: see the sections Attempts of `yes-no-games-without-k4-gem-domino-minor-are-tame` and `yes-no-games-tame-graphs-are-minor-closed`. The gem and the domino, where the first attempts failed, are now settled. What is left is a triangle with something glued to all three sides.
- Five questions by the growth of an algebra, with random coefficients: the computed numbers grow exponentially, so the method that works for four questions does not seem to carry over. See the section Attempts of `five-yes-no-questions-do-not-need-infinity`.
- An explicit gap from the group in `lamp-rooms-group-has-no-matrix-imitation`: we used its proof, but for Brin's group `2V`, where a short list of equations was at hand. See `explicit-gap-for-linear-systems-from-2v`. For the lamp group itself we have not counted anything.
