# Plan

## Route
Paper: `research/cold-ising-mixes-fast-in-every-dimension-proof.md` (main branch). Its section 1
reduces the theorem to (a) Lemma 1, resets, and (b) Proposition 2, a weak Poincaré inequality for
the equilibrium of every stage.

## Reused
Copied from the package `cold-ising-plus-start` (namespaces unchanged): finite Markov chains, weak
Poincaré inequalities, monotone coupling, stages with frozen spins (`Ising/Stages.lean`), contour
gas (`Ising/Bubbles.lean`), the start from all plus (`Ising/PlusStartPower.lean`).

## Lemma tree
1. All plus start: done (copied).
2. Worst start from all plus and a process below all minus: done, `Mixing/WorstStart.lean`.
3. Chain with warm and reset steps: done, `Mixing/Chain.lean`.
4. Constants: done, `Mixing/Reduction.lean`.
5. `HasChain d`: 5a to 5c done (`Mixing/Paper.lean`, `Mixing/Densities.lean`); 5d to 5g open,
   except the non-wrapped resets (`Mixing/Barrier.lean`, `Rigidity.lean`, `Resets.lean`).
   5a. Define `W`, ground states `γ_p`, boundary conditions `(p,i)`, the list of stages (section 1).
   5b. Densities between consecutive stages (`Stages.warm_insert` and a one-boundary-spin variant).
   5c. Stages 1 and 3 have no interface: `PlusStart.relaxes_frozen` (stage 1 after a spin flip).
   5d. Levels, walls, groups, energy (3) (section 2). Start from `GroupApproximation/Ising/Walls`
       and `Ising/Groups*.lean` in the main library, which treat `d = 3`, one level.
   5e. Cluster expansion for the interface laws and Lemma 1 (section 3). Start from
       `ClusterExpansion/Gas.lean`.
   5f. Group removal by single flips, comparison of conditional means (sections 4, 5).
   5g. The random word, lowest level (section 6, and section 5 of the dimension 3 page, and the
       SOS proof page).

## Proposition 2 in dimension three (`DescentRelaxes 1`)
Sections refer to `research/cold-ising-plus-boundary-mixes-fast-in-dimension-3-proof.md`.
`[S]` is the proof for SOS surfaces that it uses. P1 and `descentRelaxes_of_step` are in
`Mixing/FlatStages.lean`. P3 to P8 together are the Lean statement `StairRelaxes` (`Stepped/Stage.lean`).

| name | content | state |
|---|---|---|
| P1 flat stages | stages `(p, 4L)`: flat boundary condition | **proved** |
| P2 symmetry | `i > 2L` from `i <= 2L`: rotate, reflect the height, exchange spins | **proved** (`Mixing/Step.lean`) |
| P3 contours | relaxation of the contours given a stepped interface (section 2) | **proved** (`Stepped/Contours.lean`) |
| P4 walls | walls and groups with one infinite wall (sections 4, 5) | **proved**: walls (`Stepped/Walls.lean`), groups (`Stepped/Groups.lean`) |
| P5 law | law of a stepped interface by cluster expansion (sections 4, 5) | **proved** (`Stepped/{Energy,Clusters,Removal,Law}.lean`) |
| P6 removal | remove a finite group by single flips, given the step (section 4) | open |
| P7 word | the step group as a random word (section 5 and [S], sections 4 to 6) | open |
| P8 moves | move the step, compare conditional means (section 6) | open |

Reuse for P3 to P6: the flat versions are `Ising/ConditionalMeans.lean`, `Walls/`,
`Ising/Groups*.lean`, `Ising/Removal.lean`, `Rearrange*.lean`, `Sweep*.lean`. They use the flat
ground state `Frame.ground` throughout; they have to be restated for a boundary condition with a
step, where one wall is infinite. No Lean text of [S] was found in this repository, so P7 has to be
written from the start.

### Sub-statements of P7 (the step as a random word)
From Lemma 5 and section 6 of the paper on surfaces
(`research/sos-surfaces-without-a-floor-mix-in-polynomial-time-proof.md`). Letters: a finite
alphabet (all letters of size at most `l = C log L`), each with duration `t_a`, displacement `s_a`,
size `|a|` with `|(t_a +- s_a)/2| <= |a|`; two letters `+`, `-` of weight `p = 1/2 - eps` and
defects with `sum p_a e^(c |a|) <= eps`. A word has a given total duration `T` and displacement,
weight the product of the letters' `p`. The argument is one-dimensional, so it suffices in `d = 3`;
`d >= 4` needs a rigid step surface.

| name | content | state |
|---|---|---|
| W1 arrangements | `Var <= 4 n^4 sum` of the changes under adjacent exchanges, all permutations | \
**proved** (`Words/Shuffle.lean`) |
| W2 quiet ends | the same for arrangements whose first and last `l_1` letters are signs | **proved** (`Words/Ends.lean`, `Words/Arrangements.lean`) |
| W3 defect numbers | the birth and death chain on the numbers of defects has gap `>= 1/2` | **proved** (`Words/Defects.lean`, numbers cut at `N` for each kind) |
| W4 words | combine W2 and W3 (Lemma 5 (b), (c)) | **proved** (`Words/Lemma.lean`) |
| W5 true weight | factor `rho(S)` of the square, typical words, quiet ends for free (section 6) | **proved** given `hup`, `hlow` on `rho` (`Words/TrueStep.lean`); those need P7's map |

P5 and P6 produce the letters and `rho`; they are needed before W1 to W5 say anything about the
Ising model.

## Missing from Mathlib
Cluster expansions, Dobrushin walls, weak Poincaré inequalities. The first and third exist here.

## The special group as a word (design, 31 Dec)
**Encoding.**  The special group together with its decorations (the sets `R` with `q_R`) is a list
`x : List (Bool ⊕ τ)` indexed by the strips `t = x - y ∈ [0, T)`.  `inl b` is one unit square
(right or down); `inr d` is any other strip: its pieces of the special walls (positions and heights
relative to the entry), and its share of the decorations.  Renewals, blocks, unique parsing and
concatenation are then purely combinatorial: `Words/Renewal.lean`.  Letters, weights,
normalization, `Kinds.Good` (tail bound by Kraft), `Kinds.Symm` and "words = strip sequences":
`Words/Letters.lean` (`Strips`).

**`|s_a| <= t_a` is false for the geometry; `Words/` has to change.**  `Kinds.Good.s_le` asks
`|s_a| <= t_a`, and `Kinds.repl` (`Words/Moves.lean`) replaces a defect by `(t+s)/2` plus and
`(t-s)/2` minus signs.  The paper only has `|(t_a +- s_a)/2| <= |a|`: one of the two numbers can
be negative.  A thin diagonal band of the step group (a finite wall, or a detour of the infinite
wall) moves the step by `n` in `s` while occupying boundedly many strips in `t`.  The earlier fix
(mark the strips within distance `N(v)` of a large cell) does not work: along a band of width one
every `N(v)` is bounded by a constant, below `N_0`, so marking adds boundedly many strips, not `n`.
Such defects of bounded size have positive density, so they cannot be discarded as atypical.
(Paper argument, not checked in Lean.)

**Counterexample (checked against the encoding, 31 Dec).**  A wall of the step group going
`E N E N ... E N` (`n` pairs): `t = x - y` takes only two values, so it lies in two strips, while
`s` advances by `2 n` and the excess length (the size) is of order `n`.  As a `Strips` block
`[d, d']` with `S.bdisp = 2 n`, `length = 2`, `bsize ~ n`: `|s| <= t` reads `2 n <= 2`, false for
`n >= 2`, while `|(t ± s)/2| = n ∓ 1 <= w` holds.  In general `Strips.Good.d_le : |d| <= sz` per
strip gives `|bdisp| <= bsize`, hence `|bdisp| + length <= 2 bsize`.

**Done (`Words/`).**  `Kinds.Good.s_le : |s a| + t a <= 2 w a`.  The move `Kinds.repl` acts on a
defect of size `w` followed by the `2 w` signs `+ - + - ...` and writes `2 w + t` signs with the
same displacement; it is injective for each place, and the pattern has probability at least
`200 ^ (-w)` (`Kinds.card_open_ge`, by inserting the pattern).  The constant of
`variance_words_le` is now `2000 T^8 200^l`.  The signs replacing the two ends of a word need the
ends to be slow (`abs_le_of_slow`).

**Still to do (geometry).**
* `τ`, finite, and `enc : (class, decorations) -> List (Bool ⊕ τ)`, injective, with inverse on
  sequences whose blocks are signs or defects and that fit in the square (hlow needs every regular
  word to be realized).
* `exp (-β m + ∑ Θ_R)` = constant * sum over decorations of `∏ q` of the strips * `rho`
  (`Stepped.exp_sum_eq_decorations`), `rho` = ratio of the box weight to the plane weight.  `Θ`
  in the plane (limit of boxes) and its translation invariance are not in Lean.
* per-strip weight `<= exp (-β sz)` and `∑_d exp (-c sz d) + 2 exp (-c) <= 1`.
