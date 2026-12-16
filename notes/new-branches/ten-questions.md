# Ten questions a stranger could start on tomorrow

*Collected on 2026-12-16 by an AI agent from the notes in this folder. Each question is open as far as we know, after short searches only. Each first step should take days, not months. "Page" means a page in `research/`.*

1. **A table with 13 cells.** Is there a partial multiplication table with 13 cells that some group can fill, but no group that permutations can imitate? With 12 cells there is none ([note](the-smallest-table.md)).
   *First step:* repeat the search of Dietrich and Wanless ([arXiv:1705.02540](https://arxiv.org/abs/1705.02540)) for 13 cells, and look at the group that each surviving table defines.
   *For:* combinatorics, computer algebra.

2. **A stubborn equation in tame groups.** Does some amenable group contain `a` and `b ≠ 1` with `b = [b, b^a]`? ([note](the-smallest-table.md))
   *First step:* show that groups of permutations of the integers that move all points by bounded steps do not contain such a pair. The equation makes `b, b^2, ..., b^(2^k)` words of length about `k`, but some orbit of `b` has more than `2^k` points. So one has to look at amenable groups whose orbits grow exponentially.
   *For:* geometric group theory.

3. **Five yes/no questions.** Is there a game with five yes/no questions in which infinite entanglement wins more than every finite amount? Four are not enough, eight are ([note](small-quantum-games.md)).
   *First step:* take the 5-cycle with two chords from one vertex. For random payments compare the best `4 x 4` matrices with an upper bound from semidefinite programming.
   *For:* quantum information, optimization.

4. **An irrational share.** One group can imitate another on a part of the points only. The best part is a number between 0 and 1. All fractions occur. Does an irrational number? ([note](degrees-of-approximability.md))
   *First step:* read the proof for `m/k` and compute one pair in which free or amalgamated products replace direct powers.
   *For:* group theory, ergodic theory.

5. **Simple groups that avoid each other.** Are there infinitely many finitely presented infinite simple groups such that none embeds in another? ([note](one-group-for-a-whole-class.md))
   *First step:* take simple Kac--Moody groups over fields of different characteristic and compare their finite and their nilpotent subgroups.
   *For:* group theory.

6. **One algorithm for nonpositive curvature.** Is there one algorithm that solves the word problem in every CAT(0) group, if it is given only a presentation? ([note](the-wall-at-exponent-two.md))
   *First step:* write out the case of complexes glued from Euclidean simplices. The note has a sketch.
   *For:* geometry, computability.

7. **How hard is it to see quadratic area?** Finite presentations with quadratic Dehn function form a `Σ^0_2` set. Is it complete for this level? ([note](the-wall-at-exponent-two.md))
   *First step:* prove it for some larger exponent, where the groups that simulate machines are explicit.
   *For:* logic.

8. **Can the laws be listed?** Is there an algorithm that lists all implications between equations that hold in every group that permutations can imitate? ([note](laws-of-finiteness.md))
   *First step:* read how Goldbring and Hart ([arXiv:2006.05629](https://arxiv.org/abs/2006.05629)) answer the analogous question for von Neumann algebras, and mark the first line that has no meaning for groups.
   *For:* logic, operator algebras.

9. **When does a word take over?** In a random group every word generates everything, as a normal subgroup, once there are enough relations. The density at which this happens depends on the word. Is there a smallest positive one for a given number of generators? ([note](typical-groups.md))
   *First step:* compute the known formula for all words of length at most 6 in three generators for which the quotient by the word is free, and look for the smallest value.
   *For:* probability, computer experiments.

10. **The price in a group you love.** How many letters does it take to do the same move in `N` separate places? The table of known prices has no row for homeomorphisms of a sphere, for diffeomorphisms, or for mapping class groups of surfaces of infinite type ([table](../../research/artifacts/copying-price-table-2026-12-16.md)).
    *First step:* on a sphere let `f` push a small ball `D` so that all `f^i(D)` are disjoint, and let `h` do the move in all of them. Then `h` times a conjugate of its inverse by `f^N` does it in the first `N` places. So the price is at most about the length of `f^N`. How short can it be?
    *For:* topology, dynamics.

Several other questions in these notes are not listed, because this project does not continue them.
