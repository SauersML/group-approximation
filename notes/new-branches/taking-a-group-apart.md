# Taking a group apart

*Written 2026-12-16. Names in code style are pages under `research/`. All groups in this note are finitely generated.*

![A group with three generators is taken apart in four moves; on the right the number of generators goes down](taking-a-group-apart.svg)

## Two ways to cut

There are two simple ways to put groups together. In the direct product `A x B` the two parts do not notice each other: everything in `A` commutes with everything in `B`. In the free product `A * B` they are as independent as possible: no rule at all connects them.

So there are two ways to take a group apart.

- **Direct cut.** A group with trivial centre is made of *primes*: nontrivial groups with trivial centre that are not a direct product of two smaller groups (`spectrum-of-a-group`). There can be infinitely many. Then they sit at the points of a compact space.
- **Free cut.** Every group is a free product of finitely many groups that cannot be split in this way (Grushko 1940).

After a direct cut one can try a free cut on every piece, then again a direct cut, and so on. A piece to which none of the two cuts applies is an *atom*. Does this end?

## It ends, and early

**A group with `d` generators comes apart in at most `2d - 2` moves in a row, counted from the group down to a last piece, and for every `d` from 2 on this number is reached** (`every-group-comes-apart-in-at-most-2d-2-moves`).

This is true even if a direct cut gives infinitely many pieces: the tree can be infinitely wide, but it is not deep. There are two reasons.

- *A free cut costs generators.* By Grushko's theorem the numbers of generators of the free factors add up to that of the group. So every piece has at least one generator less.
- *The moves alternate.* A direct cut costs no generators. But its pieces are primes, so there are never two direct cuts in a row.

There is never a choice. A free product of two nontrivial groups is never a direct product, so to every group at most one of the two cuts applies. The tree belongs to the group, like the prime factors to a number.

## Arithmetic with two multiplications

If all direct cuts are finite, one can write the group as a formula. The group in the picture is

    (((Z/2 * Z/3) x Alt(5)) * Z) x Alt(7).

This formula is unique, up to the order of the factors. So there is no hidden law that connects the two products. For numbers, `2 x 3 + 2 x 5 = 2 x 8`. For groups nothing like this happens.

With infinitely many primes this arithmetic breaks down. There is a finitely presented group `G` that is isomorphic to `G x S` with a prime `S` (`fp-groups-with-infinitely-many-primes`). So `G x S` and `G x (S x S)` are isomorphic, but `S` and `S x S` are not: `G` cannot be cancelled.

## What it is good for

Many questions about imitation by finite objects can be asked at the atoms only. A group is sofic (imitated by permutations of finite sets) if and only if all its atoms are sofic. The same is true for hyperlinear (imitated by unitary matrices, with errors measured on average), MF (the same, but the error is measured in the worst direction and not on average), LEF (finite pieces of the multiplication table are found in finite groups), torsion-free and left-orderable. So whoever looks for a new group without finite models can look among the atoms, and does not need more generators for this.

The known examples can be tested in this way. The hyperbolic group of Sandhu and Thom that is not sofic is not an atom: it is a free product of a free group and a smaller group that is not sofic (`sandhu-thom-groups-contain-kazhdan-free-factors`; the argument is due to S. Douglas and N. Mghirbi, who found it for an earlier group).

## Open questions

1. There is a third classical cut, over finite subgroups (Stallings). For some groups it can go on for ever (Dunwoody). For finitely presented groups it ends, but their primes need not be finitely presented. Do the three cuts together end for every finitely presented group, in whatever order one cuts?
2. Atoms with a nontrivial centre are left as they are. What is a good way to cut them?

## What is known, and what is not

The two cuts are classical, and so is the fact that a free product is not a direct product. If all direct cuts are finite, the results here are short consequences of known theorems. A part of the uniqueness of the formula follows from earlier work of A. Escalier and C. Horbez (arXiv:2607.22303). Its authors do not consent to processing by AI models, so we do not describe it. For the number `2d - 2`, and for infinitely many primes, we found no earlier source in a short search. The proofs were read by an AI referee, and by no human expert.
