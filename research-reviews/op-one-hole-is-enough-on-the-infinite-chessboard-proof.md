VERDICT: correct
REVIEWER: puzzle-ref-3
PROVER: op-fluids

Second round, 2026-12-16. Theorems 1 and 2 and their proofs hold as they stand. All four corrections of the first round are in, and nothing is open in the claim and the proof. One correction is open in the README, which is not one of the two reviewed files.

## Files as read

Second round, the versions that this verdict is about:

- claim `op-one-hole-is-enough-on-the-infinite-chessboard.md`: sha256 `33a9b6b7c6344f7f2244a846c0cfa2528819a9000f236d2a8a88bf1cc12c1cd4`
- proof `op-one-hole-is-enough-on-the-infinite-chessboard-proof.md`: sha256 `215f4d5e8f100db4ab724c16ab7ded2a9a84466689d0b8d6efd638c4ab8f1016`
- also `README.md`, only the parts that are new: sha256 `f90eb937c4a59c0358d0b07acd31e46299f12b24a557db7cd4920f982bb10cd0`

First round (kept in `vq/`): claim `8f32bcf97185787a04c2f5351fa5e620c4cf076ca597bcfaff09d575eeae6c8f`, proof `c17e3d9eca16a8756de2c6c57cd3532a9cfd2006eb871e85af4ec73fc21b7ed1`. I compared old and new line by line: only the sentences named under "Settled" have changed. The Lemma and the proofs of both theorems are the same text as in the first round.

Used as given, not checked again: the definitions and part (d) of op-infinite-sliding-puzzles-reach-what-ends-allow, and Theorem 2 of op-infinite-puzzle-groups-houghton-or-huge.

## What I checked, with my own reasons

**Positions and order of composition.** Tile `t` ends at `π(t)`, so the last position `T` has `T(π(t)) = t`, that is `T = π^{-1}`. First `s_1`, then `s_2` gives `s_2 s_1`. A finite closed walk with result `σ` turns the position `β` into `βσ^{-1}`, so the tile at `u'` goes to `σ(u') = u`. All later formulas agree with this.

**Lemma.**
- A position with a hole is a bijection from `V ∖ v` to *all* tiles, so `β^{-1}(T(u))` always exists.
- `P` is finite: `β` differs from the first position `α` by finitely many finite walks, and the hypothesis bounds the rest. On a board with several ends `C_{n-1} ∖ C_n` can be infinite; the proof handles this, because it demands that `σ` is the identity on `(C_{n-1} ∖ C_n) ∖ P`.
- `w ∉ P`, because `w ∈ C_n`. The map `u' → u` goes from a finite subset of `P ∪ (C_n ∖ w)` onto `P` and is injective, so it extends to a permutation of the finite set `P ∪ {u'}`.
- Parity: the extra exchange uses two vertices of the infinite set `C_n ∖ w` that are not among the `u'`. It keeps `u' → u` and the identity on the finished part. Even permutations are enough, so bipartite and other boards are both covered.
- The walk number `n` stays in `C_{n-1}`, so finished vertices are never entered again. Hence every vertex is visited finitely often. Every tile is `T(u)` for some `u`, so no tile is carried off to infinity. This last point is needed (a hole *can* carry one tile to infinity while it visits each vertex finitely often) and the proof has it.
- The walk is really infinite and goes to `e`: the hole is finally in every `C_n`, and the intersection of the `C_n` is empty.
- Run backwards it is a legal way in, since the rules of a play are symmetric in time. Way in and way out together give a walk of the order type of `Z` that visits every vertex finitely often: a passage in the sense of the definition.

**Theorem 1.** All components of `Γ ∖ S_n` are infinite, so each contains a ray; with one end there is only one, and `V ∖ C_n = S_n` is finite. The Lemma then has no condition left. `π = 1` and permutations that move finitely many tiles, odd ones too, are included.

**`φ_e`.** Two neighbourhoods `C` of `e` differ by finitely many vertices, and a finite set has net flow 0, so `φ_e` does not depend on `C`. `V` is the disjoint union of a finite set and one `C(e)` for each end, so the sum is 0. `φ_e` is additive for products because elements of `G(Γ)` move only finitely many tiles across the border of `C`.

**Lower bound.** Sign: a hole that starts in `C` and ends outside leaves `C` once more than it enters; each time it leaves, a tile enters. So `φ_e = -1` where it comes from and `+1` where it goes to. If `i_e = o_e = 0`, every hole is in `C` for finitely many steps only, so `e` is not disturbed. Therefore an end with flow 0 that is disturbed costs a beginning and an end. An end with nonzero flow that is also disturbed costs nothing extra; the upper bound shows that this is right.

**Upper bound.**
- Sum of the `i_e` = sum of the `o_e`, because the flows add up to 0. Any pairing is allowed. If `π` only moves finitely many tiles, all numbers are 0 and one pair `(e, e)` is taken; `D` is never empty.
- `f` exists: `ρ(C(e)) ∖ C(e)` and `C(e) ∖ ρ(C(e))` are finite and have the same size because `φ_e(ρ) = 0`; the images and the targets are both partitions of `V`; and outside `D` all but finitely many tiles are fixed.
- The factor with `f^{-1}` must stand on the left and must belong to an end *in `D`*. The proof says both. (My own test program first got both wrong and failed at once, so they matter.)
- Conjugation by `g ∈ G(Γ)` moves the support by `g`, and only finitely many points leave a neighbourhood of `e`. So the result lives at `e` again.
- `a_j = b_j`: the factor goes to the left only, `s_j = 1`, and the argument for way in and way out is unchanged. If `a_j ≠ b_j`, the two factors stand on different sides of `s_j`, so there is no conflict.
- Way in: `α'(u) ≠ u` only on the way of the hole or where `μ_j` moves `u`. Way out: `μ_j^{-1}s_j^{-1}` and `μ_j^{-1}s_j^{-1}λ_j^{-1}` differ exactly where `λ_j` moves the vertex. Both are finite outside the right end. The hypothesis of the Lemma is satisfied, also at `v`.

**Tests with real moves** (`ladder_test.py`). I ran the whole construction of Theorem 2 on the infinite ladder: simple passages, `ρ`, `f`, moving of the factors, both walks. Then I replayed each passage move by move and compared on the rungs -26 to 26. 192 random cases, all disturbed infinitely often on both sides, with flow of the right end 0, ±1, ±2 and -3, needed 2, 1, 2 and 3 passages as the formula says. For flow 0 I used all four orders and pairings `(R,R),(L,L)` and `(R,L),(L,R)`. Also fine with one passage: three exchanges of two tiles, each from both ends, and permutations disturbed on one side only.

**Small cases by hand.**
- Upper row one step right, lower row one step left: both flows 0, both ends disturbed, formula 2. One passage is impossible: from one side to the other it has flow ±1, and back to the same side it touches the other side finitely often.
- Upper row two steps right, lower row one step left: flow ±1, formula 1, and the test confirms one passage.
- Three half ladders glued to a cycle of six squares, flows `(2, -1, -1)`: 2. Flows `(1, -1, 0)` with the third end disturbed: 2; one passage would have to go from the second end to the first and could make only finitely many moves at the third.
- One end: the formula gives 1 for every `π ≠ 1`, in agreement with Theorem 1.

I found no permutation that needs more or fewer passages than the formula says.

**Chessboard with the very tiles** (`chess_exact.py`). Identity, exchange of two neighbours, reflection, half turn and three random orders: the 169 squares of the middle 13 × 13 square get exactly their own tiles, and finished squares are never entered again.

**Solid boards** (`solid_and_picture.py`). Chessboard, `Z^3`, honeycomb, ladder: on finite windows the complements of the first sets `S_n` have no cut vertex and the right number of components. By hand: outside a square, cube or hexagonal disc the board is a union of nested 2-connected shells, neighbouring shells joined by at least two disjoint edges. For the honeycomb each vertex outside a disc has at least two neighbours outside. A bare end is impossible, because then some `C_n` would be a ray, which is not 2-connected.

**Other sentences on the claim page.** The title and the plain words say no more than Theorems 1 and 2. The star of three corridors: with `a` = shift from corridor 1 to 2 and `b` = shift from 1 to 3, "first `b`, then `a`, then `b` back, then `a` back" exchanges the middle tile and its neighbour in corridor 1 and fixes all others, so four passages do exchange two tiles.

**Picture.** I replayed the 4601 moves of the program: all are legal, finished squares are never entered again, and the numbers 512, 2412, 4601 and 25, 81, 225 are right. But it is a window of 23 × 23 squares, and only *colours* are put in order: of the 225 finished squares only 3 have the tile that the program had assigned to them. What is drawn is still true, since tiles of one colour cannot be told apart in it. The title is true by Theorem 1. The page now says what is shown.

## Required corrections

Claim and proof: None.

README, section "One hole is enough": the section does not say which board it is about. It stands directly after the six boards, and on the ladder and on the star one passage is not enough for every order. The captions in the picture count moves, but the README does not say from where. Replace the text below the picture by:
"On the infinite chessboard one single hole is enough for every order. On boards with several ways to infinity more may be needed. The picture is a simulation on a window of 23 × 23 squares. Only the colours are put in order here; the theorem puts every single tile in its place. The moves are counted from the first picture on."

The new sentence in the chessboard line of the school text ("Even one single hole is enough, …") is right.

## Settled

1. Claim, Ladder: the wrong reason is replaced. The new one is right in both cases (back to the same side, or out on the other side).
2. Claim, Trees and stars: now true for every passage, with detours and with return to the same end.
3. Claim, picture: the text below it says window, colours only, and how the moves are counted.
4. Proof, The examples: `S_0 = ∅` is there, and the numbering fits the ladder and the honeycomb.
5. Claim, `φ_e`: the two reasons are given and right (a finite set has net flow 0; `V` is a finite set and one neighbourhood for each end).
6. Claim, bare ends: the reason is right. If `e` had a corridor, then for large `n` the component of `Γ ∖ S_n` that belongs to `e` would lie in this corridor, so it would be a ray.
7. Claim, Chessboard: "one hole from the beginning, only finitely many moves, and the hole must come back to its place" is exact; the board is bipartite and the exchange is odd.

## Optional remarks

- For the chessboard Wilson's theorem is not needed. Go once around each ring and finish at a corner. The next square always has two free neighbours, so the hole can get behind the tile that it needs. No parity error appears. My test program does exactly this; it may be a nicer proof for school readers.
- `bring` in `onehole.py` contains a loop that never runs (`if False else []`).

## Sources and earlier work

Nine web searches on 2026-12-16, general mathematical words only: sliding and fifteen puzzles on infinite boards and graphs, infinitely many or transfinite moves, one hole and all permutations of `Z^2`, tokens and pebbles on locally finite infinite graphs, Houghton's groups with one hole, limit configurations on one-ended graphs. I read search excerpts and one abstract page, not full papers. MathSciNet was not checked.

**We found no earlier statement of Theorem 1 or Theorem 2.** Nearest:
- R. M. Wilson, *Graph puzzles, homotopy, and the alternating group*, J. Combin. Theory Ser. B 16 (1974) 86–96: finite graphs, one hole. The page uses it.
- O. N. Feldheim and S. Sodin, *The umpteen operator and its Lifshitz tails*, arXiv:2010.01552: the puzzle on an infinite board, but about the probability of return after `n` random moves.
- J. E. Tisdell, *Solving infinitary Rubik's cubes*, arXiv:2502.01650: infinite sequences of moves for another toy; the abstract does not mention sliding puzzles.
- Integer flows between ends are well known for Houghton's groups and for mapping class groups of infinite graphs (for example arXiv:1212.0257, arXiv:2508.21264). So `φ_e` itself is not new, and the page does not say that it is.

The Priority section of the claim agrees with what I found.
