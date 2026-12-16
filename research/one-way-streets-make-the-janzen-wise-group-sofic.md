---
rg: 2
id: one-way-streets-make-the-janzen-wise-group-sofic
kind: claim
title: "The Janzen-Wise group is sofic if four permutations and one sign function can satisfy seven rules up to an arbitrarily small share of mistakes; without mistakes it is impossible"
distinct_from:
  one-street-colouring-makes-tree-lattices-sofic: that is the general theorem with a colouring; this shows that for the smallest lattice the colouring comes for free, except for one sign.
  leighton-with-few-mistakes-for-square-complexes: that lists this lattice as test case T1; this turns the vertical half of T1 into a small finite problem.
---

**The group.** `Gamma = < a, b, x, y | axay, ax^-1by^-1, ay^-1b^-1x^-1, bxb^-1y^-1 >` is the lattice of Janzen and Wise. It acts simply transitively on the vertices of a product of two 4-regular trees, and it is not residually finite. It is the group of one of the two smallest twisted square complexes, with one vertex and 4 squares (test case T1 in
`leighton-with-few-mistakes-for-square-complexes`). We know of no proof that it is sofic.

**The seven rules.** Take a finite nonempty set `V`, four permutations `a, b, x, y` of `V`, written on the right, and a sign `s(v) = +1` or `-1` for each point `v`. The rules at a point `v` are:

- the four relators fix `v`, also if they are read from another starting letter;
- `s(vx) = s(v)`, `s(vya) = s(va)`, and `s(vb) = -s(va)`.

**Statement.**

1. If for every `eps > 0` there are such data for which all rules hold at all points except a share `eps`, then `Gamma` is sofic.
2. There are no data for which all rules hold at all points.

**What the sign means.** The vertical tree of `Gamma` is made of straight streets, the lines labelled `...xxx...` and `...yyy...`. Walking horizontally changes the names `x` and `y`, but it takes streets to streets. The sign says which way a street is one-way. The rules say that the direction is the same along the street and for all parallel streets.
Along `b^2` the name `x` comes back as `x^-1`: `s(vb^2) = -s(v)`. This is the only twist, and it is why one point, or any set on which `b^2` acts trivially, does not work.

**For a search.** For given permutations, to look for the signs that break the fewest rules is a problem of the type "maximum cut". If the smallest share of points with a broken rule goes to 0 along some sequence of finite sets, `Gamma` is sofic. By item 2 the share is never 0. The most natural finite sets do not work: the quotient of `Gamma` by `x^3, y^3` is an arithmetic
group (`janzen-wise-lattice-maps-onto-a-quaternion-lattice`), and on its congruence quotients of level prime to 6 the share of broken rules stays above a constant (`one-way-streets-fail-on-congruence-quotients`). So one should allow mistakes in the relators from the start.

**What it does not say.** If `Gamma` is sofic, we do not know whether such data exist. One set with a small share proves nothing.
