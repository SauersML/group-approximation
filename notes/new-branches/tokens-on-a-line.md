# How many tokens make a small move visible?

A group is *sofic* if finite shuffles can imitate it: every move becomes a shuffle of a long finite list, the rules of the group hold at nearly all places of the list, and every move that is not trivial moves nearly all places. Take all permutations of the integers that move every number by a bounded distance. This is a large group. It contains free groups, and it contains permutations that exchange just two numbers. Can it be imitated?

There are two difficulties. If you cut out a piece of the line of length `n`, a shift pushes something over the ends. And the exchange of 3 and 6 moves only two places of `n`, so in a long list it can hardly be seen.

![Top: tokens on random places of a line, two places are exchanged. Bottom: on a line there is room between n and n squared tokens, in a plane just enough, in space none](tokens-on-a-line.svg)

**Both are cured by tokens.** Put `k` tokens on the line, independently, each on a random place: on the number `x` with probability proportional to `(n - |x|)^2` for `|x| < n`. A permutation of the line moves the tokens.

- *The exchange is seen.* Each token stands on 3 or 6 with probability about `3/n`. So all `k` tokens miss both places with probability about `(1 - 3/n)^k`. This is near 0 if `k` is much larger than `n`.
- *The ends are not noticed.* A permutation that moves everything by at most `R` changes the distribution of one token only a little: the overlap of the old and the new distribution (the sum of the square roots of the products of the probabilities) is at least `1 - c R^2/n^2`. For `k` independent tokens the overlaps are multiplied, so it is at least `1 - c k R^2/n^2`. This is near 1 if `k` is much smaller than `n^2`.

Take `k` between `n` and `n^2`, for example `n^(3/2)`. The positions of all tokens form a finite list with weights; the weights are whole numbers, products of the numbers `(n - |x|)^2`, so we repeat each position as often as its weight says.

- *The moves are nearly shuffles.* If the overlap is near 1, the weights of a position and of its image are nearly equal for nearly all of the list. Number the copies of each position, send copy `j` to copy `j` of the image where both exist, and complete this to a shuffle in any way. Then the rules of the group hold at nearly all places.
- *Every move that is not trivial moves nearly everything.* It moves some number `x`. If `n` is much larger than `|x|`, a token stands on `x` with probability about `3/(2n)`. So in nearly every position some token stands on `x`, and the position is changed.

So every countable group of such permutations is sofic. That is the whole proof.

## The general rule

> **It is enough that the noise is small compared with the signal.** The signal may be as weak as it likes: take more copies. Only the ratio counts.

This is an exact theorem, with an "if and only if". For unitary operators instead of permutations, a random place becomes a positive Hilbert-Schmidt operator `A`, the noise is `||UA - AU||_2`, and the signal is `||(1-U)A||_2`. A countable group has Kirchberg's factorization property (which is more than being imitated by matrices) exactly if for *every* element `h` other than 1 there are unitary representations and operators `A` for which the noise of any finitely many given elements is as small as you like compared with the signal of `h`. ([statement](../../research/small-noise-gives-the-factorization-property.md), [proof on one page](../../research/small-noise-gives-the-factorization-property-proof.md))

## What follows

| Moves | Can every countable group of them be imitated? |
|---|---|
| Permutations of a line or a plane with bounded displacement | yes, by finite shuffles. This follows also from theorems of Juschenko and Monod for the line, and of Juschenko, Nekrashevych and de la Salle for both |
| *Quantum walks* on a line or a plane: unitary operators of finite range, for one particle with finitely many inner states | yes, by finite matrices ([page](../../research/quantum-walks-on-recurrent-graphs-can-be-imitated.md)) |
| Unitary operators whose commutator with a "Dirac operator" of dimension two is bounded | yes, by finite matrices (same page) |
| *Quantum cellular automata* on a line: many particles | the strong form (the factorization property) fails. Imitation by matrices: open |
| Permutations or quantum walks in space | open |

## Open questions

1. **Space.** In a box of side `n` in three dimensions one needs about `n^3` tokens to see an exchange, and `n^2` tokens already notice the walls. No other window does better, because the random walk in space does not come back. So this proof fails. Is there a countable group of permutations of `Z^3` with bounded displacement that is not sofic? If yes, dimension three is the first one that has room for it.
2. **Your group.** If a finitely generated simple group cannot be imitated by finite matrices, then in *all* its unitary representations the noise of the generators is at least a fixed part of their signal. Find this constant for one such group and some generators. It measures how badly the group fails.
3. **Loops on a line.** In [symmetries-of-infinite-graphs.md](symmetries-of-infinite-graphs.md) the loops of a graph can wind around each other, and a token on a loop makes no sense. What replaces it?

## Status

Proved by AI agents. The short form of the proof was found by the AI agent that was asked to break the first, longer one. No human expert has read it, and the last repairs of this page were not read again. The method (add a trivial representation, take many copies) is known; that only the ratio counts we did not find in the literature, and we do not claim priority.
