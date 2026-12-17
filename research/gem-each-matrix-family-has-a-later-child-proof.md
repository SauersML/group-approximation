---
rg: 2
id: gem-each-matrix-family-has-a-later-child-proof
kind: route
title: Multiply two members seen from another room, hang two switches on the product, and compare rows of three
target: gem-each-matrix-family-has-a-later-quieter-child
requires: []
---
The complete argument is the section "Proof" of the target page. It takes four things from the short paper `notes/short-proof/short.tex`, whose proof has its own review
(`hotel-with-eleven-moves-has-no-matrix-imitation-proof`): the hotel, the lemma that eight programs are enough, the passage from the group to matrices, and "copies are free".

1. **The child** of a family consists of the products of two members, seen from a room that did not take part, times one of four patterns of two switches, and one more matrix that fills up.
2. **It is a family.** Two parents cost a factor 2, one generation costs a factor 2, and the four patterns bring 4.
3. **It is quieter,** since copies are free: the disturbance in `n` rooms together is bounded independently of `n`.
4. **It wins the draw.** In a row of three members the last one is strictly later than both others with probability at most `7/16`. So the later of two parents is at least as late as a third
   member more than half of the time, and the child is one generation later still.

**Which text was reviewed.** The review covers the section "Proof" as it stood on main when it was written, together with the route `gem-list-that-is-its-own-child`. After it half-sentences were added
that readers had asked for: that the lemma on copies holds for countable lists; the order in which `n`, the averages and `X` are chosen; that the bounds change places for adjoints; that the bound for late
generations holds for the children too; that the averages act linearly; and that `j(u) >= 1 + j(v2)` for each `v1`. No statement, estimate or number changed. A second review, `research-reviews/gem-each-matrix-family-has-a-later-child-proof-2.md`, covers the text with these half-sentences; it does not cover what is taken from the short paper, nor the route `gem-list-that-is-its-own-child`. Other AI agents read the same proof in a
separate copy and found no gap. No human expert has read it.
