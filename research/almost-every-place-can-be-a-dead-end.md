---
rg: 2
id: almost-every-place-can-be-a-dead-end
kind: claim
title: "For every δ > 0 there is an infinite Cayley graph in which more than the share 1 - δ of all vertices are dead ends; the group can be Z^n with finitely many symmetries, and n must grow when δ goes to 0"
distinct_from:
  no-dead-ends-and-still-thick-spheres: "that has groups without any dead ends; here nearly all elements are dead ends"
  deep-dead-ends-for-every-generating-set: "that is about how deep single dead ends are; here the question is how many there are, and their depth is bounded"
artifacts:
  - research/artifacts/dead-ends/dead-ends.svg
---

**In plain words.** You live in an infinite city in which all places look alike, and you want to get as far from home as you can. A *dead end* is a place from which no single step leads farther from home. How common can dead ends be? In 2010 Miklós Abért printed the question whether they always have density 0. It was already known, or soon became known, that this is not so: in one city built from a tiling of the hyperbolic plane at least one place in 64 is a dead end. We show how far this goes. Dead ends can fill more than 99 percent of the city, and more than any given share below 1. They never fill all of it.

**The idea.** Think of a spaceship in a space with very many dimensions. It has one strong engine, and the engine is fixed to the ship. In one move it can jump along the engine, or make a small step and turn as it likes. In high dimension a random direction is nearly perpendicular to any given one. So from nearly every position the engine points sideways, and a jump does not lead farther from home. A turn costs a move and gains nearly nothing. So nearly every position is a dead end. Of course the ship can get away. It turns first, and then it flies.

![Left: a ship far from home whose engine points sideways, which is typical, and one whose engine points outward, which is rare. Right: the triangles of a plane tiling; those from which no step leads farther from the dark triangle are orange, about one third](artifacts/dead-ends/dead-ends.svg)

## Statement

Let `Γ` be an infinite connected graph with bounded degrees and a base vertex `o`. A vertex `x` is a *dead end* if no neighbour of `x` is farther from `o` than `x`. The *share* of the dead ends in the ball `B(r)` is their number divided by `|B(r)|`. In a Cayley graph the base vertex is 1.

1. **Nearly all.** For every `δ > 0` there are an `n` and a finite symmetric generating set of the group `G = Z^n ⋊ B_n`, where `B_n` is the group of all signed permutation matrices, such that the share of the dead ends in `B(r)` is greater than `1 - δ` for all large `r`.
2. **Never all.** If all degrees in `Γ` are at most `d`, where `d ≥ 2`, then the vertices that are not dead ends have at least the share `1/(d-1) - o(1)` in `B(r)`. So the share of the dead ends is at most `1 - 1/(d-1) + o(1)`.
3. **The dimension has to grow.** Let `G` have a normal subgroup `Z^n` of finite index, `n ≥ 1`, and let `m` be the order of the finite group of matrices by which `G` acts on it. Then for every finite symmetric generating set the elements that are not dead ends have at least the share `1/m - o(1)` in `B(r)`, and at least `2/m - o(1)` if `-1` is one of these matrices. For given `n` there are only finitely many possible values of `m`. So for given `n` there is a number less than 1 such that in the limit no share of dead ends is greater.

So 1 is the least upper bound for the share of dead ends in Cayley graphs, and it is not reached.

DERIVATION
almost-every-place-can-be-a-dead-end-proof

## The question

M. Abért, *Some questions*, 2 November 2010 (list on the author's web page), Question 29: "Let G be an infinite Cayley (vertex transitive) graph. Does the set of dead ends in G have density 0?"

**What was known.**

* D. Calegari and K. Fujiwara, *Counting subgraphs in hyperbolic graphs with symmetry*, arXiv:1311.4450, Example 6.2: in the triangle group (2,3,7) with two generators the dead ends have positive density, at least `1/64`. They say that such examples were well known, and refer to M. Pfeiffer for the details. So the answer to the printed question is no, and this part is not new here. They do not mention Abért's list.
* K. Saito uses density 0 as an assumption in his theory of limit elements (arXiv:1201.6500). As D. Warshall reports (arXiv:1006.3948), Saito also asked, about the same time as Abért, when the density is 0. Warshall shows that in groups that are not amenable very deep dead ends are very rare.
* L. Brieussel and A. Gournay (arXiv:1606.02506, section 7.B) note that elements that are not dead ends have a positive share, if the depth of the dead ends is bounded. Item 2 is the same simple count, for dead ends of any depth.
* An infinite abelian group has only finitely many dead ends (J. Lehnert, arXiv:math/0703636; for the integers see also Z. Šunić, arXiv:math/0612271). Item 3 with `m = 1` gives the weaker statement that their share goes to 0.

**What we did not find in print:** a share close to 1, a positive share in an amenable group, and item 3.

## An example that one can draw

Take the triangles of the tiling with the angles 90, 60, 30 degrees. In one step one may cross a side, or go to the opposite triangle at the corner with the right angle. This is a Cayley graph of the symmetry group of the tiling, with four generators. We counted by computer, in whole numbers:

| radius | triangles in the ball | dead ends | share |
|---|---|---|---|
| 12 | 322 | 93 | 0.289 |
| 30 | 2047 | 664 | 0.324 |
| 60 | 8098 | 2637 | 0.326 |

The numbers look as if the share goes to `1/3`. We did not prove this. By item 3 with `m = 12` it is at most `5/6` in the limit.

## Who can use it

* **Local search.** Each group here is as flat as `Z^n`, and one can always get away from a dead end in a bounded number of steps. (A. D. Warshall proved this for all groups with a subgroup `Z^n` of finite index, *Deep pockets in lattices and other groups*, Trans. Amer. Math. Soc. 362, 2010. For the typical dead ends here three steps are enough: turn, jump, turn.) Still a walker who looks only one step ahead and wants to go outward is stuck at nearly every place.
* **Saito's theory.** The assumption "density 0" fails also in amenable groups, even in groups with polynomial growth, and nearly as badly as possible.

**What it is not.** The share depends on the generating set. The same group `Z^n ⋊ B_n` has generating sets with only finitely many dead ends: take all `(b,q) ≠ (0,1)` with `|b|_1 ≤ 1`; then the length of `(v,p)` is `|v|_1` for `v ≠ 0`, and only the elements `(0,p)` with `p ≠ 1` are dead ends. The dead ends here are shallow, see above. The degrees and the dimension in item 1 are huge, and we did not try to make them small.

## Open problems

1. For given `n`, what is the least upper bound for the share of dead ends, in the limit, in groups with a subgroup `Z^n` of finite index? For `n = 1` it is 0. For `n = 2` item 3 gives at most `5/6` (a group of matrices without `-1` has order at most 6 there, and one with `-1` at most 12); the example above suggests that it is at least `1/3`.
2. Can the share be close to 1 in a hyperbolic group, or in any group that is not amenable? The reader of the proof remarks: if `ρ` is the norm of the simple random walk, then in each ball the elements that are not dead ends have at least the share `1 - ρ`. For at least `(1-ρ)|S||B(r)|` edges leave the ball, and each of them starts at such an element. So one would need generating sets with `ρ` close to 1.
3. Is there a group in which for *every* finite generating set the dead ends have a positive share?

## Attempts

What did not lead to a share close to 1, so that nobody has to try it again:

* *Groups with a subgroup `Z` of finite index.* There the share goes to 0, by item 3.
* *Only changes of sign as frames*, that is, the group `(Z ⋊ {±1})^n`, with many different jumps. We found no family of jumps that is large enough to reach everything and small enough that a random frame has no jump that leads outward.
* *Free products with amalgamation*, where one moves in a tree. In the examples we looked at by hand, a step to the next vertex of the tree leads farther from 1 from typical elements. So the idea of the engine does not work there.

**Status (2026-12-16).** Written proof by an AI agent, checked line by line by one AI reader, who found no error. No human expert and no proof assistant has checked it. The table was counted by two different programs. Searched on 16 December 2026: this repository, and nine web searches on the density, the proportion and the rarity of dead ends, on Abért's list and on Saito's assumption. We found no earlier answer to the question how large the share can be.
