---
rg: 2
id: gem-one-group-defeats-three-imitations
kind: claim
title: One countable group is not sofic, not hyperlinear and not MF
distinct_from:
  hotel-with-eleven-moves-has-no-matrix-imitation: "That claim is about one explicit group. Here any group will do; the page collects the ways to prove the statement and looks for the shortest one."
  gem-one-group-defeats-all-imitation: "That claim also covers every finite group with every bi-invariant metric, and is open."
---
**Statement.** There is a countable group that is not sofic, not hyperlinear and not MF.

**Status.** Known: it follows from `hotel-with-eleven-moves-has-no-matrix-imitation`, see the route `gem-three-imitations-by-the-hotel`. Groups with these properties were found in 2026 by several authors; the short paper in `notes/short-proof/` names them.

**Why this page exists.** It is the place where shorter proofs are wired in. A new road is a route with this page as its target. The aim is a complete proof on at most three or four pages that a reader of thirteen can retell.

## The map

Each page says itself whether somebody other than its author has read the proof. "Open" means that nobody has a proof.

**Complete proofs known before this search.** The hotel with eleven moves (`gem-three-imitations-by-the-hotel`), its older form with thirteen moves (`gem-three-imitations-by-lamp-rooms`), a hotel with six moves (`gem-three-imitations-by-three-programs`), a left-orderable group (`gem-three-imitations-by-an-ordered-group`). More groups fail to be hyperlinear: the units of properly infinite rings (`properly-infinite-rings-have-nonhyperlinear-units`), an amalgam over the cube (`wreath-amalgam-over-the-cube-is-not-hyperlinear`).

**Shorter proofs of the hotel theorem.**

- `gem-cheap-copies-and-a-hidden-switch`: **the theorem without the hotel**: three properties of a group that finite matrices cannot have together, namely rooms, cheap copies in all rooms, and a switch that is hidden from all rooms but one.
- `gem-each-matrix-family-has-a-later-quieter-child`: every family of matrices has a child that is quieter and later. With Brouwer's theorem this is a complete argument, by the route `gem-list-that-is-its-own-child`.
- `gem-hotel-has-no-model-by-contractions`: the proof with matrices that are only contractions. Nothing has to be made unitary again.
- `gem-hotel-proof-where-a-child-beats-its-parents`: a second half of the proof without the minimax theorem and without Brouwer: some family is not clearly beaten, and then its child beats it. **Proved and read by a second agent**, route `gem-three-imitations-by-a-child-and-a-fair-draw`.
- `gem-hotel-proof-with-a-fixed-point`: the older proof with Brouwer in place of the minimax theorem.
- `gem-hotel-proof-that-cites-no-theorem`: the whole proof as a dialogue. It cites no theorem.
- `gem-one-switch-heights-read-off-afterwards`: the same argument with one switch and one check, and with no generations given beforehand.
- `gem-nearly-unbeaten-hand-without-minimax`: the game of the older proof without the minimax theorem.
- `gem-all-rotation-invariant-norms-fail-at-once`: all rotation-invariant norms on matrices follow from the average one.
- `gem-fair-bundles-double-in-the-hotel`: for MF alone, with one switch: a quiet bundle can be doubled.
- `gem-hotel-is-not-mf-by-counting-sleepers`: for MF alone: count the matrices that sleep. A page with a picture.
- `gem-rank-one-minus-ab-proof-of-non-soficity`: for shuffles alone: `1 - AB` and `1 - BA` have the same rank.
- `gem-relator-made-of-relators-has-an-orbit-gap`: for shuffles alone: a criterion through commutators of the mistakes.

**More rulers for the same price.**

- `gem-any-dust-gives-an-average-model`: whatever counts as negligible for matrices, an imitation that sees a central sign gives one with small average errors.
- `gem-one-group-defeats-rank-over-each-field-too`: one group that is also not linear sofic over any field. A product of groups, one for each reason, and it rests on preprints.

**Parts.**

- `gem-copies-are-free`: the disturbances in different rooms are perpendicular.
- `gem-last-of-three-is-rarely-the-highest`: in a fair row of three the last one is highest with probability at most 5/12, and this is best possible.
- `gem-end-of-a-row-of-three-is-rarely-the-highest`: the same bound, with the use of three switches.
- `gem-election-with-many-players`: only one player can beat all the others together. So a size that does not see which piece it measures is the same for all pieces.
- `gem-three-rooms-draw-lots`: three rooms cannot all lose against the entire hotel on more than 5/6 of the cards.
- `gem-rooms-of-matrices-draw-lots`: the same for matrices: in the hotel the sizes of the rooms commute, so they can be compared at one place.
- `gem-three-pieces-cannot-all-have-sizes`: three interchangeable pieces cannot have sizes that respect glueing.
- `gem-no-staircase-for-matrices`: finitely many unitary matrices that mix well cannot all double one positive matrix, even off a small corner.
- `gem-two-rival-majorities`: a vector that finitely many row operations and translations hardly move is hardly moved by any translation. No proof uses it so far.
- `gem-bounded-climb-averages-to-zero`: in a finite world a commutator cannot climb on average.

**What a proof must use.**

- `gem-two-sofic-groups-with-most-of-the-hotel`: **two test groups**: they are sofic and have most of the hotel. A new argument must fail on both.
- `gem-hotel-with-endless-staff-has-exact-finite-models`: without "finitely many programs" there are exact finite models.
- `gem-six-programs-run-the-hotel`: six programs are enough, because a mirror can be a check at the same time.
- `gem-endless-deck-is-invisible`: **a group that everybody knows**: if some countable group cannot be imitated in some kind of finite world, then nothing at all of the group of all permutations of an endless deck is seen there.
- `gem-hotel-programs-must-be-non-amenable`: the programs and switches cannot generate an amenable group.
- `gem-one-parent-or-no-labels-is-not-enough`: generations, two parents and four patterns are each needed in the fair comparison.
- `gem-no-ranking-of-lists-can-replace-the-game`: lists can climb step by step and be back at the start. So no single number can replace the game.
- `gem-recipes-with-few-numbers-always-settle`: a proof by Brouwer needs a recipe that can drive two lists apart. A recipe that reads off only finitely many numbers has almost unchanged lists in every infinite world.
- `gem-hotel-with-checks-only-can-be-imitated`: open: with checks only, is there an imitation by matrices?
- `gem-two-rooms-and-a-switch-are-still-sofic`: two rooms with a switch can be sofic, although no finite quotient sees them.

Pages about finite groups with arbitrary distances are listed on `gem-one-group-defeats-all-imitation`.

## Attempts

Each road has its own page, with an id that starts with `gem-`.

### Which properties of the hotel does the proof use, and which of them does a sofic group have?
**Why the question.** `G_0 = < u, x, g | g u^2 g^(-1) = u, [x, u^2] = 1 >` contains the three-line seed (`V = <u^2>` lies in `U = <u>`, `g` carries `V` onto `U`, and `x`
commutes with `V` but not with `u`), and it is sofic (`gem-centralizer-seed-forces-metric-growth`). So a proof must use more than the seed. We read
`notes/short-proof/short.tex` line by line. `A` is the group of programs, `A_k` its copy in room `k`, carried there by `p_k sigma`.
Groups 1 and 2 are the sofic groups of `gem-two-sofic-groups-with-most-of-the-hotel`. A program `t`
*runs* `s` in room `k` if `t` is `s_k` times something that commutes with `A_k`.

| property of the hotel | where the proof uses it | `G_0` | group 1 | group 2 |
|---|---|---|---|---|
| (a) each room is a copy of `A` inside `A`, and the copies commute | "Copies are free"; carrying what room `i` sees into room `*` | yes | yes | yes |
| (b) a switch ignores the other rooms | "The average view is quiet" | yes | yes | yes |
| (c) `sigma` and the `p_k` have order 2 | the game is fair; `V^+` beats `X` | no | yes | yes |
| (d) switch and check disagree by a central sign, with 16 patterns | the start (`c` becomes `-1`); "The checks make the labels honest" | no | yes | yes |
| (e) **the mover `p_j` ignores every other room** | twice: the checks hardly move `p_j X`; a program in room `i` does not feel `p_j X` | no | **no** | yes |
| (f) **finitely many programs generate `A`, and one of them with a bounded number of letters runs a program in all rooms** | "Eight programs are enough"; the numbers `K`, `n`, `C`, `lambda`; "Copies are free" | yes, for a trivial reason: `A` is cyclic | yes, for the same reason: `A` is commutative | **no** |
| (g) the programs in `S` have order 2 | projections in "Copies are free" | no | no | yes |

**Never used after the first lemma:** that `sigma A sigma` commutes with `A`, and that `p_j` commutes with the switches in other rooms.
**Never used at all:** that `A` is not amenable, not commutative, or infinite.

**Answer.**
- *(c) and (d) do not separate.* Group 1 has them and is sofic. It is a better test than `G_0`, since it also catches arguments with signs and mirrors.
- *What separates is (e) together with (f).* Each alone is harmless. Group 2 has everything except (f). Group 1 has (f) but neither (e) nor (g). A sofic group with
  (f), a mirror and letters of finite order, but without (e), was known here: `cheap-copying-one-way-in-a-sofic-group`. We did not check (b) and (d) for it. That
  rooms and cheap copies are both needed is also the last section of `one-mirrored-cheap-copy-excludes-matrix-models`.
- *"`U` is not amenable" is a consequence, not the separating hypothesis.* If `A` is not commutative, (a), (f) and (g) force it, for enough rooms and
  if running a program everywhere is a homomorphism, as in the hotel (`proper-actions-make-every-copying-expensive`). If `A` is commutative, (e) and (f) cannot both hold with switches (last section of the page on the two groups).
- *And it is not enough.* In the sofic group of `cheap-copying-one-way-in-a-sofic-group` the group `A` is not amenable and copies itself cheaply. Thompson's
  group V, sofic by a preprint, has rooms and a mirror and is not amenable, but pays about `N` letters for `N` copies (`exact-copying-prices-of-v-and-2v`).

**What this says about shorter proofs.** A proof that uses only (a), (b), (c), (d), (f) is wrong, by group 1. A proof that uses only (a), (b), (c), (d), (e), (g) is
wrong, by group 2. For other groups something weaker may take the place of (f), see `calming-average-excludes-matrix-models`. The part of the present proof that belongs to (f) is "Copies are free", and
(e) is one line in the last section.

**Not settled.** (g) looks like a convenience, but we have not rewritten the lemma without it. Not reviewed: the reading of the paper, and the two groups.
