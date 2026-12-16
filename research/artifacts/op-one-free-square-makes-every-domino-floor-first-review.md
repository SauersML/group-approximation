VERDICT: correct
REVIEWER: domino-ref-1
PROVER: op-fluids

This verdict is for the second version, with the id `op-one-free-square-makes-every-domino-floor`. My verdict on the first version, with the id `op-one-free-square-turns-every-domino-floor-into-every-other`, was "gap": half a sentence was missing in the proof of "The direction of time", and one sentence outside the theorems was false. Both are repaired. I compared the two versions line by line and read section 5 once more.

Second version (sha256):

- claim `16d15e3cddf7a984ebeb79f5094228f62ffb4045f482f51e92cc1c4f03e72c71`
- proof `38ac12b99df3b82ffa799ace4f80511dae837e4c521ad8a0615c363a9bd49851`
- README `a38a24c5e754f0a6ab92152b635053642be05aeb7e24d1d8df8b6a5ba994d1c8`
- journey.svg `aaf9961e3393ead0245e6c342582c8ccfecd6b2e664d26e1070355b950e22ab5` (not changed)

First version (sha256):

- claim `28729815011eac4123b3f620f750ad25ffea1c46c70f9ad8261305ca6c546a42`
- proof `2ed88071106bab68c28d985da8b76faf0a2259886432d534119629fc43513237`
- README `c6fd0fa182e21877507d5ede6f84a9c9042de7bad8662349a013e05d02816b9b`

## What I checked, with my own reasons

**1.1.** On a line in direction `i` the `k` cells of `S` have positions of one parity, so `a_1 − 1, a_1 + 1, …, a_k + 1` are `k + 1` different neighbours. Neighbours on different parallel lines are different. Loomis and Whitney gives the rest. Correct. This is the only place where the colour of `S` matters.

**1.2.** A white cell outside `F` that is next to a partner of a cell in `Q` is in `Q`, so `∂B ⊆ Q ∪ F`. If `Q` is finite, then `|Q| + |Q|^{(d−1)/d} ≤ |Q| + |F|`, so `|Q| ≤ |F|^{d/(d−1)} ≤ |F|²` because `d ≥ 2`. The distance is at most `2 + 2(|Q| − 1) = 2|Q|`. At most `2d − 1` arrows end at a cell, so König's lemma applies. The black cells on the way are partners of white cells outside the `N`-closed set `F`. Correct, also for empty `F`.

**2.1.** The weights: a pair `{s, t}` outside `T` closes with a simple `T`-path from `T(t)` back to `s` to a true cycle (at least one arrow, since `T(t) ≠ s`). Each `T_j` is a covering of `Λ`, so the weights at a cell add up to 1, and every pair in `{|x| ≤ L}` has weight at least `1/(m+1)`, because its cycle stays in `{|x| ≤ L + ℓ} ⊆ Λ`. First case: the pairs `{b, w}` for different `k` are different and are not among the pairs that go to `S`. So `|∂S ∩ Λ| ≥ |S| + (L − r)/(m+1) ≥ |S| + |F|`, and at most `|F|` cells are lost in `F`. Second case: "no such neighbours" means exactly that a pair in `R_k` lies in `S ∪ ∂S` or outside, and `R_k` is connected for `d ≥ 2`. I checked both subcases with the partners, inside with `M` and outside with `T`; they stay on their side of `R_k`, in `Λ` and outside `F`, and they are different. The count of white against black cells in the last subcase is right. Correct.

**Section 3.** I went through the plan with all indices. The points where such a proof can break all hold:

- `N_n[k_n]` makes sense, because `w_i ∉ Λ_n` for `i ≥ k_n`, and `Λ_n` is `T`-closed, so the partners of these `w_i` are outside too.
- `N_n Δ N_{n+1}` is finite, lies in `Λ_{n+1}` and does not meet `F_n`.
- 1.2 may be used with `F_{n−1}`, because `N = M'` on `F_n ⊇ F_{n−1}`, and `c_0 ∉ F_n` has distance more than `2|F_{n−1}|²` from `F_{n−1}`.
- The path `P` leaves the ray at its last cell on the ray. So its other black cells are not partners of ray cells, and they are unchanged when the hole comes. `P` may use cells `w_i` with `i < k`; this does no harm, since in `N[k]` they are covered as in `N`.
- Around `C` the first `p` moves meet unchanged dominoes, since `P` and `C` have only `c` and `N(c)` in common. The last move uses `{N(c), s}` and sets the hole on `s`. The way back restores `P` and the ray.
- Stage `m` does not touch `F_{m−1}`. So a cell in `F_n` is touched only in the stages `0, …, n`, that is, finitely often, and at the end of stage `n` it is covered as in `M'`.

**Section 4.** The columns `T` are liquid: cross streets go both ways, and `y` and `y + e` have different parity, so both directions along the rows can be reached. The inverse of a move is a move. A journey run backwards touches the same cells, so the two halves together touch every cell finitely often. Theorem 1 is correct.

**Section 5.** `∂Q ⊆ Q'` holds, so a wall pair has its black cell in `A` and its white cell outside. Both infinities follow from 1.1. This part does not need that `M` is periodic, and the second version says so. For a move through `t ∈ A` the number `z` changes by `[s ∉ Q] − [s' ∉ Q]`, so `z + [hole ∉ Q]` does not change; for `t ∉ A` nothing happens in the wall and `s, s' ∉ Q`. At the start `z' ≤ 1`, because the ray cells in `Q` are a first piece `w_0, …, w_m` of the ray. Part 2 of Theorem 2 is correct. The floor with two dominoes in the wall exists: an infinite set of pairs contains two that are as far apart as we like, and then exchanging the dominoes along the cycle of one pair does not destroy the other pair.

**The direction of time** (second version). The pair `{x, b}` is far from the only domino of `L` in the wall, so it is not a domino of `L`, and its cycle contains the arrow `x → L(b)`. If `L(b) ∉ Q`, then `{b, L(b)}` is in the wall, next to the pair, which is excluded. So this arrow enters `Q`, and as the cycle is closed, another arrow `s → s'` leaves `Q`. Its black cell `t` is a neighbour of `s ∈ Q`, so `t ∈ A`, and `{t, s'}` is a domino of `L` in the wall within the diameter of the cycle. The argument also covers the case that `L` has no domino in the wall. Correct.

**The remark on the strip** (open question 2). Let `f` be the number of dominoes across a vertical cut with white left cell, minus the number with black left cell. In the three possible kinds of moves at the cut `f + [the white hole is on the left]` does not change. So one passage changes `f` by `+1`, `−1` or `0`. Correct.

**Computer tests** (my own programs):

- 1.1: 6000 random sets and the obvious good sets (balls, cubes) for `d = 2, 3`. No violation.
- Gluing: `M` = the frozen floor "every white cell with its right neighbour", and a floor in which this direction changes from diagonal to diagonal; `T` = columns. For `d = 2`, `r ≤ 9` and `d = 3`, `r ≤ 3` a covering of `Λ ∖ F` exists as soon as `L` is about `2r`, far below the bound of the proof.
- Section 3 played move by move, three stages, `d = 2` (two target floors) and `d = 3` (one), up to 5100 moves in a stage. Every move was checked against the definition, the result was compared cell by cell with `N_{n+1}[k_{n+1}]`, and the ball `F_{n−1}` was never touched.
- Flips: see point 2 under "Settled". With height functions that agree at the origin, I went from the columns to two frozen floors on balls of radius 2, 5, 10 by ordinary flips. In the later steps no corner in the finished balls was flipped.
- Section 5: **not tested by computer.** A test of the number `z'` by random journeys was written, but it was stopped before it gave any result. Section 5 is checked by hand only, as described above.

**Not checked here:** the remark that a periodic floor of the plane is liquid if and only if somewhere two dominoes form a square. It is a theorem of the other page, which has its own referee. The claim page and the README state it, but no proof here uses it.

## The weakest point

Section 5 is checked by hand only. In particular the half sentence that repairs "The direction of time" follows my own proposal; I have checked it again, but I know of no check by a second referee. Theorem 1 and part 1 of Theorem 2 do not depend on section 5.

About novelty: in the plane the theorem of Bodini, Fernique and Rémila (2007) has the same shape as Theorem 2, for flips instead of a hole. The page now says so. What is new, as far as we found, is one hole that must travel and must not disturb finished regions (1.2 and "The moves"), all dimensions `d ≥ 2`, and the journey without a first step.

## Required corrections

None.

## Settled in the second version

1. *Proof, "The direction of time".* It was not said why the arrow at the pair in the wall leads into `Q`. The reason is now given.
2. *Claim, "Who can use it".* The first version said that the usual flips cannot remove the slope and the frozen parts. In the plane this is false, in the same sense of time: the columns `T` have a bounded height function, so by Theorem 2.2 of Bodini, Fernique and Rémila every covering of the plane is the limit of an infinite sequence of flips that starts from `T`. One such sequence backwards and then another one forwards join any two coverings. The sentence is replaced.
3. *Claim, "Known".* The paper of Bodini, Fernique and Rémila is now cited and compared.
4. *Claim, "A hole in the middle".* The hole is confined there because dominoes only slide and never turn, not because of the covering. Corrected.
5. *Claim, "Gluing".* The theorem of Chandgotia, Sheffield and Wolfram is now quoted with its hypothesis (nearly the same constant mean slope) and its present number, 5.3.5.
6. *Claim, plain words.* "all of them far away" is now "all but finitely many of them far away".
7. *Claim and README, trees.* "exactly one line" is now "at most one line".
8. *README, frozen floors.* The text now says that the free square can choose its way at each step.
9. *Claim, definitions.* The colours are now fixed: white if the sum of the coordinates is even.

Also done: part 2 of Theorem 2 is stated for every floor that is not liquid; the two pairs in the wall do not meet each other's cycles; the sentence on moving along a path is clearer; matchings that leave out one vertex are cited (Aichholzer and others); "stack of bricks" in the README.

## Optional remarks

- Dominoes with labels and one free cell are studied in finite boards by J. Hamersma, M. van Kreveld, Y. Uno and T. van der Zanden, *Gourds: a sliding-block puzzle with turning* (arXiv:2011.00968), and N. Kakimura and Y. Mishima, *Reconfiguration of labeled matchings in triangular grid graphs* (arXiv:2409.11723).
- To send a hole along a path, once around a cycle and back is also the step of the directed-loop (worm) algorithm for dimers (A. W. Sandvik and R. Moessner, *Correlations and confinement in non-planar two-dimensional dimer models*, Phys. Rev. B 73 (2006) 144504, arXiv:cond-mat/0507277).
- README: "nothing but columns" is right up to one half row, which is shifted by one square behind the hole. The picture shows it.

## Sources and earlier work

We found no earlier statement of Theorems 1 and 2 for a hole. Closest: Bodini, Fernique and Rémila (2007), read in full; it is about flips and only about the plane. Theorem 1 does not follow from it at once: one still has to bring the hole to every flip without touching the finished region, which is 1.2 here. For `d ≥ 3` we found nothing that implies the theorems.

Read: Bodini–Fernique–Rémila (full text); Bouttier–Bowick–Guitter–Jeng, arXiv:0706.1016v2 (introduction and all places about moves); Chandgotia–Sheffield–Wolfram, arXiv:2304.08468v3 (statement and outline of the patching theorems 5.3.5 and 8.6.2); Kakimura–Mishima (introduction). Only abstracts or summaries made by a reading tool: V. S. Poghosyan, V. B. Priezzhev and P. Ruelle, *Jamming probabilities for a vacancy in the dimer model*, arXiv:0801.4265 (the same move without turns); Klivans–Saldanha, arXiv:2507.22625 (the box 3×3×2 has 3 flip components, so the quotation is right); arXiv:2508.18457, arXiv:2011.00968, arXiv:cond-mat/0507277, I. Hartarsky, L. Lichev and F. Toninelli, *Local dimer dynamics in higher dimensions*, arXiv:2304.10930.

Not checked: MathSciNet, and the text of Thurston's paper.

Queries:

- Gourds: a sliding-block puzzle with turning, hexagonal grid, one empty cell
- vacancy motion square lattice dimer model dimer slides and rotations monomer dynamics
- reconfiguration of perfect matchings infinite graph local moves flips infinite domino tilings plane
- Bodini Fernique Rémila "Characterizations of flip-accessibility for domino tilings of the whole plane"
- Bodini Fernique Rémila flip-accessibility domino tilings whole plane FPSAC 2007 pdf proceedings "shadows"
- sliding matchings triangular grid graphs gourds puzzle ISAAC 2024 boards with holes near-perfect matching reconfiguration one exposed vertex
- directed-loop algorithm dimer model monomer moves Sandvik Moessner; worm algorithm interacting dimers; pocket Monte Carlo dimers
- infinite graph matchings one exposed vertex moved to infinity augmenting path ray perfect matching locally finite graph
- Chandgotia Sheffield Wolfram "patching theorem" 3D dimer model same mean current interior octahedron annular region tileable
- domino shuffling infinite plane sequence of flips zigzag "infinite" domino tilings Z^2 mixing properties three-dimensional dimer strong irreducibility gluing Hall theorem
- flip-accessibility rhombus tilings whole plane infinite sequence of flips three-dimensional domino tilings whole space Z^3 flips infinite
- "dimer" "single monomer" infinite lattice moves monomer to infinity changes winding number tilt sector ergodic hopping rotation dimer covering cubic lattice
- citing "Flip-Accessibility for Domino Tilings of the Whole Plane" infinite flips tilings plane reachable
