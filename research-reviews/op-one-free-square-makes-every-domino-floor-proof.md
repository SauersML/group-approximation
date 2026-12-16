VERDICT: correct
REVIEWER: domino-ref-2
PROVER: op-fluids

# Review of op-one-free-square-makes-every-domino-floor and its proof

Files as read (sha256):

- claim: `16d15e3cddf7a984ebeb79f5094228f62ffb4045f482f51e92cc1c4f03e72c71`
- proof: `38ac12b99df3b82ffa799ace4f80511dae837e4c521ad8a0615c363a9bd49851`
- picture `journey.svg`: `aaf9961e3393ead0245e6c342582c8ccfecd6b2e664d26e1070355b950e22ab5`

I had read the definitions and statements of an earlier version, for the review of the page on frozen floors, but no earlier version of this proof and no other review of it.

## What I checked, with my own reasons

**1.1.** The cells of `S` on one line in direction `i` have the same parity there, so `k` of them have at least `k + 1` neighbours on the line. Different parallel lines are disjoint. So `|∂S| ≥ |S| + p_i` for every `i`, and Loomis–Whitney gives an `i` with `p_i ≥ |S|^{(d−1)/d}`. Right.

**1.2.** `F` is `N`-closed, so partners of cells outside `F` are outside `F`. A white neighbour `s ∉ F` of `N(s')`, `s' ∈ Q`, is `s'` or has an arrow to `s'`, so it is in `Q`. Hence `∂B ⊆ Q ∪ F`. If `Q` is finite, 1.1 gives `|Q|^{(d−1)/d} ≤ |F|`, so `F` is not empty and `|Q| ≤ |F|^{d/(d−1)} ≤ |F|²`, because `d ≥ 2` and `|F| ≥ 1`. Since `|∂B| > |Q|`, some partner of an `s' ∈ Q` has a neighbour in `F`. Then `c` has distance at most `2 + 2(|Q| − 1) = 2|Q| ≤ 2|F|²` from `F`. This contradicts "more than `2|F|²`". So `Q` is infinite, at most `2d − 1` arrows end at a cell, and König's lemma gives the way. In a tree of shortest ways its cells are different. Right, also for empty `F`.

**2.1, weights.** For a pair `{s, t} ∉ T` the arrow `s → T(t)` exists and is not a loop. A `T`-path back exists because `T` is liquid. The black cells are the partners of different white cells, so the closed way is a cycle, also in the shortest case of length 4. Up to translations there are finitely many pairs, so the diameters are bounded and each cycle meets boundedly many others; so finitely many classes are enough. A pair inside `{|x| ≤ L}` is in `T_0` or lies on one of the cycles, and this cycle is inside `Λ`; so `v ≥ 1/(m + 1)` there. All `T_j` cover `Λ`, so the sums are 1. The numbers `m` and `ℓ` depend only on `T`, so `L ≥ r + (m + 1)|F|` can be chosen after them.

**2.1, Hall's condition.** `Λ ∖ F` has as many white as black cells, since `Λ` is `T`-closed, `F` is `M`-closed and `F ⊆ Λ`.

- First case: all neighbours of `S` in `Λ` are in `∂S ∩ Λ`, so the pairs with a cell in `S` give exactly `|S|`. The pairs `{b, w}` have `w ∉ S`, so they are not among those, and they are different for different `k`. There are `L − r` of them. So `|∂S ∩ Λ| ≥ |S| + |F|`. Right.
- Second case: for neighbours `b, w` in `R_k`, `w ∈ S` gives `b ∈ ∂S`, and `b ∈ ∂S` gives `w ∈ S` by assumption. So `R_k`, which is connected for `d ≥ 2`, `k ≥ 1`, is in `S ∪ ∂S` or disjoint from it.
- Disjoint: a partner differs by at most 1 in `|·|`, and it is not in `R_k`, so `M` keeps `S_1` inside and `T` keeps `S_2` outside. None of these partners is in `F`, because `F` is `M`-closed and lies in `{|x| ≤ r}`, `r < k`. They are different and in `∂S`. Right.
- Contained: the black cells of `R_k` are in `∂S`, so not in `B`; the white ones are in `S`. A partner of a `b ∈ B` is not in `S`, so not in `R_k`. So the partners of `B_1` and `B_2` stay inside and outside, are different, not in `F`, and not in `S`. The count of white and black cells gives (∗). Right. The inner floor is arbitrary, and only the fact that `F` is closed under it is used.

**3, the plan.** `F_{n−1} ⊆ F_n ⊆ Λ_n ⊆ F_{n+1}` and `N_n = M'` on `F_n` make `F_{n−1}` and `F_n` closed under `N_n`, `N_{n+1}` and every floor between them. A cell of `F_m` can be touched only in the stages `0, …, m`, each of which is finite. So the journey is allowed, and its limit is `M'`. The hole must go at least from `w_{k_n}` to `w_{k_{n+1}}` in stage `n`, and `k_n → ∞`, so the sequence does not stop.

**3, a path to `C`.** This is the place where such a proof can go wrong, so I went through it twice.

- `c_0` is on `C`, so not in `F_n`; `F_n` contains all cells with distance at most `2|F_{n−1}|²` from `F_{n−1}`. So 1.2 applies to `F_{n−1}` (not to `F_n`), and for `n = 0, 1` to the empty set.
- The way of 1.2 leaves every finite set, because its cells are different. The ray does too. Far outside the arrows of `T` are arrows of `N`, because `N(s') = T(s')` for `s' ∉ Λ_{n+1}`. White cells of distance 2 are joined by `T`-paths of bounded extent, and the complement of a ball is connected. So `w_i` and `c_j` can be joined outside `Λ_{n+1}`.
- The way that is put together begins on the ray and ends in `C`, and the ray (`i ≥ k`) and `C` have no cell in common. So "the last cell on the ray" and "the first cell after it in `C`" exist, whatever the way does before. After loops have been removed it is an `N`-path of at least one arrow.

**3, the moves.** With the hole at `w_q` the changed cells are the `w_i` and the `T(w_i)` with `i ≥ q`. The other white cells of `P` and of `C` are not among them, so their partners are not either. So the hole can go along `P` to `c`, then around `C`. When it comes to `N(c)` from `c^p`, this cell is covered together with `s`, so the hole goes to `s`, and every domino of `C` is exchanged. The way back undoes `P` and the part of the ray. The result is `(N Δ C)[k]`, which is again of the same kind (`M'` on `F_n`, `T` outside `Λ_{n+1}`). Touched cells: the ray outside `Λ_{n+1}`, `P` outside `F_{n−1}`, `C` outside `F_n`. Right.

**4.** The white cell of the domino `(a, y)` is the left one if and only if the sum of `y` is even. The arrows are as stated, so the streets are one-way with alternating direction, and all cross streets go both ways; `y` has at least one coordinate. So the floor is liquid, with period `K = 2`. A move is undone by a move, the first journey backwards and the second one have the start in common, and each cell is touched finitely often in both. Right.

**5.** `∂Q ⊆ Q'` is right, so a wall pair has its black cell in `A`. The wall is infinite: 1.1 excludes a finite `Q` and a finite set of white cells outside `Q`, and the complement of a ball is connected. Periodicity is not used, so the remark "here `M` need not be periodic" is right.

- The counter `z'`: for `t ∈ A` the pair `{t, x}` is in the wall if and only if `x ∉ Q`, so `z' = z + [s ∉ Q]` becomes `z + [s ∉ Q] − [s' ∉ Q] + [s' ∉ Q]`. For `t ∉ A` no pair at `t` is in the wall, and `s, s' ∉ Q`. So `z'` is constant. At the start at most one arrow of the ray leads into `Q`, and none if `w_0 ∉ Q`; so `z' ≤ 1` in both cases. Two dominoes of the limit in the wall would be there together at some time, so the limit has at most one.
- A floor with two dominoes in the wall: two far pairs, two disjoint cycles, exchange where necessary. Right.
- Direction of time: for a wall pair `{x, b}` far from the only domino of `L` in the wall, `L(b)` must be in `Q`. The cycle enters `Q` and must leave it; the leaving arrow passes through a `t ∈ A` with `{t, L(t)}` in the wall. Contradiction. Right. `L` periodic is used only for the bound on the cycles.

**The claim page.** The plain words agree with the theorems. "All but finitely many of them far away" is right. The sentence that a hole with turns can reach infinitely many squares in every covering follows from 1.1: if `Q` is the set reached from the hole, all its neighbours are partners of cells of `Q` other than the hole, so `|∂Q| ≤ |Q| − 1`, and `Q` is infinite. In open question 2 each crossing of a cut of the strip changes the signed number of dominoes that cross it by 1, with the sign of the direction, so a passage changes it by at most 1. The picture shows what the text says.

## Tests with my own programs

Written by me for this version; all ran to the end and none found a contradiction. I did not read the author's programs.

1. Inequality 1.1 for 6000 random one-coloured sets in dimensions 2 and 3.
2. Sections 2 and 3 with a real hole, move by move: floors were glued into the columns, and two or three stages were carried out, with a random ray. Targets in the plane: two random staircase floors, bricks in one direction, and a floor of four wedges that is not periodic; in space: two floors. After every cycle the complete floor was compared with `(N Δ C)[k]`, and at the end of each stage with `N_{n+1}[k_{n+1}]`. No cell of `F_{n−1}` was touched. Together 143 cycles and 7993 moves. For the size of the sets `F_n` I did not keep the distance `2|F_{n−1}|²`, which would be far too large for a program; the paths were found all the same.
3. The counter of section 5: for bricks in one direction, in dimensions 2 and 3, the set `Q` is a cone; on 150 random journeys in each dimension `z'` was constant and there was never more than one domino in the wall.

Limits of the tests: they say nothing about the infinite journey and about the bound in 1.2. These rest on the proof.

## Weakest point

The path to `C` in section 3. It needs two finished sets, `F_{n−1}` and `F_n`: the cycles avoid the larger one, the paths only the smaller one. As it is written it is right.

## Required corrections

None.

## Optional remarks

- Claim, "Definitions": say what "touched" means, for example after the definition of a move: "The move touches the cells `s`, `t` and `s'`."
- Proof, section 3, "This is possible by 2.1.": add "(a finite set outside of which `N_n` is equal to `T` can be enlarged so that it is `T`-closed and contains `F_n`)".
- Claim, open question 2: "The number of dominoes across the strip, counted with signs" can be misread. Clearer: "Cut the strip across. The number of dominoes that lie on the cut, counted with signs, can change by at most 1 in each passage."

## Sources and earlier work

The sources of this page were checked by another reader; I looked at these places only:

- O. Bodini, T. Fernique, É. Rémila, *Characterizations of flip-accessibility for domino tilings of the whole plane*, FPSAC 2007, read in the version of the proceedings, Section 5: from a tiling that is not "ultimately broken" every tiling can be reached by possibly infinitely many flips; "ultimately broken" ones keep a part of a line for ever. The page describes this correctly. This is the closest earlier work; it has flips at free places in the plane, and no hole.
- N. Chandgotia, S. Sheffield, C. Wolfram, arXiv:2304.08468v3: Theorem 5.3.5 is the patching theorem, for nearly constant flows with a value in the interior, with a thin annulus, by Hall's theorem. Quoted correctly.
- J. Bouttier, M. Bowick, E. Guitter, M. Jeng, arXiv:0706.1016: the dimers slide axially into the vacancy; the sizes of the accessible domains have a power law with exponent 9/8, so their mean is infinite. Quoted correctly.
- O. Aichholzer and others, arXiv:2508.18457 (abstract): one vertex is left out, it gets matched, and another vertex becomes free. This is the move of this page, on finite graphs.
- C. Klivans, N. Saldanha, arXiv:2507.22625: flips do not connect all tilings of a box in dimension 3. Quoted correctly.

We found no earlier statement of Theorems 1 and 2. MathSciNet was not checked.

Queries: "Bodini Fernique Rémila flip-accessibility domino tilings of the whole plane FPSAC 2007"; "Characterizations of flip-accessibility for domino tilings of the whole plane pdf Fernique shadows height functions theorem"; and those listed in the review of the page on frozen floors.
