VERDICT: correct
REVIEWER: domino-ref-2
PROVER: op-fluids

# Review of op-frozen-domino-floors-keep-all-but-one-line and its proof

Files as read (sha256), final version:

- claim: `303b63d6b12775435a6928ca5aab939ba3bd87009183831774d11e69f8a10b9e`
- proof: `c96503f069831d7dec8388591d10a3807da39cb95d79940d7acf5b08a74191da`
- picture `frozen.svg`: `659958f5d4618effc479b2ab58814a65237a820980d078fb5874ae74f4e32550`

First version, on which the reading below and the programs were done:

- claim: `91e8fc9b2f304043dfa1934065c1609771a6f35e88276bae5ce1c511e4748146`
- proof: `6dc91a1f644e469d2665d45f285524b23d9cebe5a0e86b72c81796448ddabea6`
- picture: `467dd240b477d03b12c1c3abb13fa1903175f9156b83d279a80a18414bd679f2`

I compared both versions line by line. In the statements and proofs only the places named under "Corrections made" have changed, and the new name of the page with the definitions. So the reading and the tests hold for the final version. The new picture I compared by eye only; its data were read by program in the first version.

## Mathematics: what I checked, with my own reasons

**(1) ⇒ (2).** An arrow joins different cells, so a way from `s` to `s'` and back is a round trip. Right.

**(2) ⇒ (3).** In a shortest round trip the `s_i` are different, so their partners are too, and `s_1, M(s_2), s_2, …, M(s_1), s_1` is a simple closed curve of length `2k ≥ 4`. The descent is right in all cases:

- If `C` surrounds at least 2 unit squares, no unit square has `C` as its boundary, so the walk around a square in `D` does leave `C`, at a point `x` of `C`, by an edge in `D`. The edge may be a chord; then `x_1` is on `C` at once.
- `x → x_1` is an arrow: `y ≠ M(x)`, so `x_1 ≠ x`. Partners of points on `C` are on `C`, partners of inner points are inside, and an edge at an inner point stays in `D`. So the way stays in `D`.
- First stop on `C`: `x, x_1, …, x_{i−1}` are different (all but `x` inside, no repetition before the stop), the rest is an arc of `C`. The black cells are the partners, so they are different too. The case `x_i = x` can occur only for `i ≥ 2`, and gives a cycle as well. The new cycle contains `{x, y}`, which is not on `C`.
- First stop by repetition: all white cells of the round trip are inside, so all their partners are inside. The new cycle has no point on `C`.
- A simple closed curve in `D` that is not `C` bounds a disc that is a proper part of `D`, so it has fewer unit squares.

As every new cycle lies in `D`, the argument even gives a square inside every alternating cycle, as the page says under "Known".

**(3) ⇒ (1).** The sum of the height changes is `3·1 − 3 = 0` around a black cell and `−3·1 + 3 = 0` around a white one.

- (a) Of the two ways from `p` to `p + v` around one cell, one has black on the left twice (change at most 2), the other white twice (at least −2). Right. If the coordinates of `p − q` have an odd sum they differ in absolute value, and one step in the longer direction leaves an even sum and at most `m` diagonal steps. So `2m + 3` holds.
- (b) `K` even makes the translations keep the colours. `h(p + λ) − h(p)` is constant in `p` and additive, so it is *equal* to `αλ_1 + βλ_2`; the rest is periodic, hence bounded.
- (c) If the white cell of a side between `A` and its complement were in `A`, it would be in `Q`, and then its neighbour is in `A`. So the black cell is in `A`, and it is on the left. `A` is a union of dominoes, so no such side cuts a domino. At every corner the number of incoming sides is the number of outgoing sides, so the way never ends; each step adds 1 to `h`, so it never comes back. Two equal steps in a row would put two neighbouring black cells on the left. So the steps alternate and `n` steps move each coordinate by at most `(n + 1)/2`. The inequality `n ≤ (|α| + |β|)(n + 1)/2 + c` for all `n` gives `|α| + |β| ≥ 2`. The endless way exists whether the boundary of `A` is connected or not. Right.
- (d) A rotation about the centre of a cell keeps the colours and turns `(α, β)` by 90°, so `α, β ≥ 0` can be reached. The `K` diagonal steps add up to `2K`, and each is at most 2, so each is 2. For a black `z` the way with `z` on the left is the lower and then the right side; for a white `z` the way with black cells on the left is the left and then the upper side. So black cells are covered with the left or upper neighbour and white ones with the right or lower neighbour. The colours and the direction are right.
- Squares: in a square of two horizontal dominoes the white cell in the right column is covered with its left neighbour, in a square of two vertical ones the white cell in the lower row with its upper neighbour. Both are excluded.
- Diagonals: the black cell `x + (1, 0)` is covered by `x` from the left or by `x + (1, 1)` from above, by exactly one of them. So the choice is the same for `x` and `x + (1, 1)`, and each choice for the diagonals covers each black cell once. A second proof that these floors are frozen: every arrow `x → x'` changes `x_2 − x_1` by 0 or 2; it is 0 only for steps along the diagonal, all in one direction, because the choice is constant there. So no round trip exists, also for choices that are not periodic.

**Theorem 2.** The floor `M_ρ` is well defined, because the `u_i` and the `M(u_i)` are different. For `t = M(u_i)` with `i ≥ 1` there is an arrow `u_0 → u_i` and so a round trip. For `t = M(u_0)` the tip goes back. Otherwise `t` has its old domino, `M(t) ≠ u_0`, and the ray grows. So the ray model is exact.

- Not bounded from below: at the first time with length `−j` the ray is `… → w_{j+1} → w_j`, since the part below the smallest length so far was never changed. This happens for every `j`, and a given vertex is `w_i` or `M(w_i)` for at most one `i`. So the limit is `M`.
- Bounded from below: a value taken infinitely often, chosen smallest, brings the hole back to the same vertex infinitely often. So the length goes to infinity. In the limit all dominoes along the double ray are exchanged. That *no others* are exchanged is also true: for every large `H` look at the last time with length `H`. The ray is then exactly the final double ray up to `H`, so the floor is `M` outside of it. The final version gives this reason.
- Conversely, `M'` is reached: after the way back to `w_j` the vertices `M(v_1), M(v_2), …` have their old dominoes, because the `v_k` are not among the `w_i` with `i ≥ j`. Some `v_k` can be equal to a `w_i` with `i < j`; that does no harm.

**Theorem 3.** An edge becomes a domino when the hole crosses it from white to black and stops being one when the hole crosses it from black to white. So the total change at an edge is the number of crossings with sign, and this is ±1 or 0 according to the sides on which the hole is for early and late times. A walk in a locally finite tree that leaves every finite set, and in the end stays on one side of each edge, goes to one end. The edges between two different ends are those of the double ray. Every vertex on it has one edge in `M` and one in `M'`. Right. For the other direction the floors `M_ρ` for the rays that end at `u_i` form the passage. On a finite tree, and on a tree with one end, there are no two different floors, so the theorem says nothing there and is true.

**General graphs.** All words used in Theorems 2 and 3 make sense for a connected, locally finite graph with two colours. If `G` is finite or has no floor, there are no starts and no passages, and the theorems are true for empty reasons. Only the word *periodic* does not make sense for a general `G`; the final version says so.

**Is "periodic" needed?** Yes. Cover the white cells `(x, y)` with their right neighbour if `x ≥ |y|`, with the lower one if `y > |x|` or `x = −y < 0`, with the upper one if `−y > |x|`, and with the left one otherwise. This is a floor, no two dominoes form a square, all four directions occur, so it is not a staircase floor. It is frozen by (2) ⇒ (3), and it is a "windmill tiling" in the sense of the thesis of Impellizieri quoted below.

**Open question 1.** An arrow keeps the sum of the coordinates or lowers it by 2. The explicit floor of the final version is right: cover the white cell `x` with `x + e_1`, `x + e_2`, `x + e_3` for `x_1 − x_2 ≡ 0, 1, 2` mod 3. Each black cell is covered once, and `x → x + e_2 − e_3 → x + e_1 − e_3 → x` is a round trip for `x_1 ≡ x_2` mod 3.

## Tests with my own programs

I wrote them on my own and did not read the author's programs. All were run to the end, and none found a contradiction.

1. *All periodic floors with small periods* (Theorem 1). For every lattice of periods that keeps the colours, with at most 12 cells in a fundamental domain, all floors were listed: 1980 pairs of a lattice and a floor. In 1304 of them two dominoes form a square, and for each of these a search in the plane found ways along arrows from one white cell to all classes and to its neighbouring translates, and back, so they are liquid. The other 676 all have the staircase form, and the potential `x_2 − x_1` (turned suitably) shows that they have no round trip. No other case occurred.
2. *The descent in (2) ⇒ (3)*, carried out as written, on 4200 random alternating cycles in random coverings of a 12×12 board (up to 28 unit squares inside, 6541 rounds in all). Each new curve was simple, alternating, inside the old disc and smaller, and the end was always one unit square.
3. *Theorem 2.* 60 random journeys of 1500 moves in random staircase floors: the true floor with a hole agreed with the ray model. In 300 random small frozen graphs all states that can be reached (2517) were exactly those given by directed ways. As a control, in a liquid floor the ray model failed in 40 of 40 trials.
4. *The floor of windmill type* given above: a floor without squares in a box of 81×81 cells, all four directions occur, and the ray model is exact there too.
5. *Theorem 3*, finite version: in 400 random trees the change after a random walk of the hole is exactly the path from its first to its last place.
6. *The floor of `Z³`* given above: each black cell is covered once, sums never grow, round trips exist.
7. *The picture.* Read from the file: in "Before" there is no square, one colour class is covered only to the right or downwards, and the choice is constant along the diagonals. "After" is a floor in the visible part too. The hole goes from the lower right to the upper left, as it must for right and lower neighbours. So the picture agrees with the theorem; only its caption was cut off in the first version.

Limits of the tests: periods with more than 12 cells were not tried, and finite programs cannot test the limits in Theorems 2 and 3; these rest on the proofs.

## Weakest point

Not a step of a proof but the credit: the description of the floors without squares in Theorem 1 was in print before; the final version quotes it. In the proofs the shortest place was "and no others" in the second case of Theorem 2; the final version gives the reason.

## Required corrections

None.

## Corrections made

These were required for the first version. All five are in the final version.

1. **Claim, "What is new and what is known", first paragraph.** The description of the frozen floors is already in the literature and must be quoted. After the sentence that ends with "Ann. of Math. 163 (2006) 1019–1056)." insert:
   "The description of these floors is known too: F. Impellizieri (*Domino tilings of the torus*, master's thesis, PUC-Rio 2015, arXiv:1601.06354, Theorem 2 and Corollary 6.2.1) shows that a floor of the plane in which no two dominoes form a square consists of parallel staircases or is one of the so-called windmill tilings, and that windmill tilings are not periodic. By his Proposition 6.2.2 a periodic floor has no such square exactly when its slope lies on the boundary."
2. **Claim, "In plain words", second paragraph, first sentence.** Without "periodic" it is false (windmills). Replace "The floors without such squares are easy to describe." by "The periodic floors without such squares are easy to describe." In the front matter, `distinct_from`, replace "this finds the frozen floors of the plane" by "this finds the periodic frozen floors of the plane".
3. **Claim, "In plain words", last sentence.** "changes exactly one line" is false: the free square can come in along a way and leave on the same way, and then nothing has changed. Replace by "There even a free square that comes from infinity without a first step changes at most one line."
4. **Claim, "Definitions", first paragraph.** "Periodic" makes no sense for a general graph. Replace "They make sense for every connected graph `G`" by "Except for *periodic*, they make sense for every connected graph `G`".
5. **Picture `frozen.svg`, caption.** The last line is wider than the picture and is cut off after "or back". Break it into two lines: "The black line is the way of the free square, from infinity at the lower right to infinity at the upper left." at `y="370"` and "It can only go on, or back on its own way." at `y="387"`, and make the picture 18 units higher (`viewBox`, `height` and the white background from 382 to 400).

## Optional remarks

None is open. The final version also has the small changes that I proposed: "at most one line" in the title, the reason for "and no others" in Theorem 2, "Conversely" in (2) ⇒ (3), the equality in (b), "periodic or not" in Theorem 1, and the explicit floor in open question 1.

## Sources and earlier work

- F. Impellizieri, *Domino Tilings of the Torus*, arXiv:1601.06354, read in the arXiv version: Theorem 2 (three cases for every tiling of the plane: it has a flip, or it consists of parallel doubly infinite domino staircases, or it is a windmill tiling), Corollary 6.2.1 (periodic case), Proposition 6.2.2 (no flip exactly when the flux lies on the boundary). This is the closest earlier work. It contains no moving hole and no journeys.
- H. Cohn, R. Kenyon, J. Propp, J. Amer. Math. Soc. 14 (2001) 297–346: data right. The set of slopes is `|s| + |t| ≤ 2`, and the entropy is 0 on its boundary; this agrees with the sentence on the page.
- R. Kenyon, A. Okounkov, S. Sheffield, Ann. of Math. 163 (2006) 1019–1056: data right; frozen phases belong to the boundary of the polygon of slopes.
- W. P. Thurston, Amer. Math. Monthly 97 (1990) 757–773: data right; quoted in the literature for the connection by flips in simply connected regions. I did not have the text of the paper itself.
- D. Poilblanc and others, *Doping quantum dimer models on the square lattice*, Phys. Rev. B 74 (2006) 014437, arXiv:cond-mat/0602256 (only search excerpts seen): in the staggered state two holes can go apart along a diagonal and leave a line of turned dimers. This is the nearest thing in physics to Theorem 2; it has no statement about what can be reached.
- O. Bodini, T. Fernique, E. Rémila, *Characterizations of flip-accessibility for domino tilings of the whole plane*, FPSAC 2007: infinite sequences of flips in the plane, no hole.

We found no earlier statement of Theorems 2 and 3. MathSciNet was not checked.

Queries: "Impellizieri Domino Tilings of the Torus height functions flux flip connectedness domino staircases"; "Cohn Kenyon Propp A variational principle for domino tilings …" ; "Kenyon Okounkov Sheffield Dimers and amoebae … frozen phase Newton polygon"; "quantum dimer model square lattice staggered states no flippable plaquettes monomer motion vacancy hopping string"; "infinite graph perfect matchings symmetric difference double ray vacancy sliding matching reconfiguration infinite trees ends"; "Thurston Conway's tiling groups … domino tilings flips simply connected region"; "Poilblanc Doping quantum dimer models on the square lattice staggered phase holes deconfined diagonal"; "domino tilings of the plane without flips windmill tilings frozen tilings classification height function local extremum".
