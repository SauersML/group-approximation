---
rg: 2
id: op-one-free-square-makes-every-domino-floor
kind: claim
title: One free square that passes through once can turn every domino floor into every other, in the plane and in all higher dimensions
root: true
---

**In plain words.** The infinite chessboard is covered with dominoes, without gaps. One free square comes in from infinity. A domino next to it may slide or turn into it, so that another square becomes free, and so on. The free square wanders about, disappears to infinity again, and leaves a floor without gaps. Which floors can come out?

All of them. Whatever the floor was before and whatever it shall be afterwards, one free square is enough, and it has to pass only once. No square of the board is disturbed more than finitely many times. The same is true for bricks of size 2×1×1 in space, and in every higher dimension.

![Long before, in the middle, and long after](../notes/domino/journey.svg)

The trick is a kind of Hilbert's hotel. The journey has no first step: before any given moment the free square has already done infinitely many moves, all but finitely many of them far away. If we insist on a first step, the answer changes. Then it depends on the first floor, and there are *liquid* floors, from which everything can be reached, and others that keep infinite walls for ever.

## Definitions

The cells of the board are the points of `Z^d`, `d ≥ 2`, coloured like a chessboard: white if the sum of the coordinates is even, black if it is odd. A *domino* is a pair of neighbours. A *floor* `M` is a set of dominoes that covers every cell exactly once; `M(x)` is the partner of `x`. A *floor with a hole* covers every cell except one. A *move*: if the hole is at `s`, `t` is a neighbour of `s` and `{t, s'}` is the domino at `t`, then this domino is replaced by `{s, t}`, and the hole is at `s'`. The move touches the cells `s`, `t` and `s'`. The hole keeps its colour; let it be white.

A *journey* is a sequence of floors with a hole, each made from the one before by a move, such that every cell is touched only finitely often. If the sequence goes on for ever, the hole goes to infinity, and the floors with a hole converge to a floor: at every cell nothing changes any more after some time. In the same way a sequence without beginning comes from a floor. A *passage* from `M` to `M'` is a journey `(N_i)`, `i ∈ Z`, that comes from `M` and goes to `M'`.

An *arrow* `s → s'` in a floor `M` joins two different white cells if `M(s')` is a neighbour of `s`. So a hole at `s` could move to `s'`. A floor is *liquid* if one can get from every white cell to every other along arrows. It is *periodic* if it does not change under the translations by the vectors in `(KZ)^d` for some `K ≥ 1`.

For a journey with a first step let the hole come in along a ray: `w_0, w_1, w_2, …` are different white cells with arrows `… → w_2 → w_1 → w_0` in `M`, and all dominoes `{w_i, M(w_i)}` are replaced by `{w_{i+1}, M(w_i)}`. Now the hole is at `w_0`. We call this floor with a hole a *start* from `M`. In every floor there are such rays to every white cell.

## Statement

**Theorem 1.** Let `d ≥ 2`. For any two floors `M` and `M'` of `Z^d` there is a passage from `M` to `M'`.

**Theorem 2 (journeys with a first step).** Let `M` be a periodic floor of `Z^d`, `d ≥ 2`.

1. If `M` is liquid, then from every start from `M` there are journeys to all floors.
2. If `M` is not liquid (here `M` need not be periodic), then from no start from `M` there are journeys to all floors. There is an infinite set of pairs of neighbours, a *wall*, that contains no domino of `M` and at most one domino of each floor that can be reached.

The floor in which all dominoes are parallel and lie in straight columns is liquid. In the plane one can see at once whether a periodic floor is liquid: this is the case if and only if somewhere two dominoes lie side by side and form a square. See op-frozen-domino-floors-keep-all-but-one-line, also for boards that look like trees, where one passage changes at most one line.

**The direction of time.** Every move can be undone. So a passage can be run backwards. But for journeys with a first step the direction matters. Let `L` be a periodic liquid floor and `M` a periodic floor that is not liquid. From every start from `L` there is a journey to `M`, but from no start from `M` is there a journey to `L`.

## What is new and what is known

*Known.*

- *Flips.* In a simply connected finite region of the plane any two domino coverings are joined by flips of two parallel dominoes (W. P. Thurston, *Conway's tiling groups*, Amer. Math. Monthly 97 (1990) 757–773). In dimension 3 this is false; see C. Klivans and N. Saldanha, *Domino tilings beyond 2D*, arXiv:2507.22625.
- *Infinitely many flips.* O. Bodini, T. Fernique and É. Rémila, *Characterizations of flip-accessibility for domino tilings of the whole plane* (FPSAC 2007), study infinite sequences of flips with a first step that converge to a covering of the plane. They find an alternative like the one in Theorem 2: from some coverings every other one can be reached, others keep a part of their shape at infinity for ever, and the relation is not symmetric. The columns belong to the first kind. So, by running one sequence backwards as in our proof of Theorem 1, infinitely many flips without a first step join any two coverings of the plane. In our theorems there are no flips at freely chosen places, but one hole that has to travel, and the dimension is arbitrary.
- *A hole in the middle.* J. Bouttier, M. Bowick, E. Guitter and M. Jeng, *Vacancy localization in the square dimer model*, Phys. Rev. E 76 (2007) 041140, arXiv:0706.1016, take one free square inside a random covering and ask how far it can go. There a domino only slides along its own direction and never turns. Then the hole stays in a finite region, whose mean size is infinite. With turns, as here, a hole can reach infinitely many squares in every covering, by 1.1 of the proof.
- *Gluing.* N. Chandgotia, S. Sheffield and C. Wolfram (*Large deviations for the 3D dimer model*, arXiv:2304.08468v3, Theorem 5.3.5) glue two coverings of `Z³` along a thin ring between two cubes, if both have nearly the same constant mean slope in the interior of the set of slopes. They also use Hall's theorem. In dimension 2 this was known before (H. Cohn, R. Kenyon and J. Propp, *A variational principle for domino tilings*, J. Amer. Math. Soc. 14 (2001) 297–346). We need something else: the ring may be thick, but the inner covering is arbitrary. We give a short proof.
- *Tiles with numbers.* For the infinite sliding puzzle see op-one-hole-is-enough-on-the-infinite-chessboard.

*New, as far as we know:* the question for a hole that comes from infinity and goes to infinity, and Theorems 1 and 2.

## Who can use it

- *Statistical physics.* A single vacancy that comes from infinity removes every trace of the slope and of the frozen parts of a dimer covering, in every dimension `d ≥ 2`. In the plane infinitely many flips can do this too, if they also have no first step (see *Infinitely many flips* above). For flips in dimension 3 we do not know it.
- *Reconfiguration problems.* In finite graphs one asks whether one matching can be changed into another by small steps; for matchings that leave out one vertex, with exactly our move, see O. Aichholzer and others, *Flipping odd matchings in geometric and combinatorial settings*, arXiv:2508.18457. The theorem shows that on infinite boards the way in which time begins can decide the answer.

## Open questions

1. *How often?* In a passage every cell is touched finitely often. Between which floors is there a passage in which every cell is touched at most `n` times, for some `n`? *Answered:* between all of them, in the plane already with `n = 32`, in `Z^d` with `n = 16d`; see op-one-hole-need-disturb-no-cell-often. What is the smallest `n` that is enough for all floors of the plane?
2. *Boards with several ways to infinity.* For strips of finite width op-domino-floors-of-a-strip-carry-one-number gives the exact number of passages that are necessary, and a lower bound for all boards with finitely many ways to infinity. For which boards is this bound the exact number?
3. *Other bricks.* What can one hole do in floors of other tiles, for example of 3×1 bricks with one free cell?

## Priority

Searched on 2026-12-16 on the web and arXiv: a vacancy in the dimer model, domino coverings with one monomer and local moves, gluing of dimer coverings, infinite sequences of flips for tilings of the whole plane, reconfiguration of matchings in finite and infinite graphs. We found no earlier statement of Theorems 1 and 2. MathSciNet was not checked.
