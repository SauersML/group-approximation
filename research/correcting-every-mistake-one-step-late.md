---
rg: 2
id: correcting-every-mistake-one-step-late
kind: claim
title: A walker who learns each mistake one step late can stay near home in Z and in some infinite simple groups, but not in the infinite dihedral group; for groups of integer matrices exactly if all eigenvalues on the abelian factors are real and positive
artifacts:
  - research/artifacts/op-knots/late_shelter.py
  - research/artifacts/op-knots/late_sets.py
  - research/artifacts/op-knots/late_grigorchuk.c
  - research/artifacts/op-knots/late_runs.log
---

**In short.** Somebody walks in an infinite group. In every step a mistake may happen: the position `g` becomes `g s`, with
`s` from a finite list `S`. The walker answers with any element `w`, but learns only afterwards which mistake it was. Can
they stay near home for ever? On the line of whole numbers, yes: take the mistake back one step later. In a corridor
where a mistake may also turn the walker round, no, although this group contains the whole numbers with index 2.

**Definition.** A *shelter* for a finite set `S` in a group `G` is a finite nonempty set `F` in `G` such that for every
`g` in `F` there is one `w` in `G` with `g s w` in `F` for all `s` in `S` and for `s = 1`. The group *gives shelter* if every
finite `S` has a shelter.

To learn the mistakes a fixed number of steps late is then no harder: answer once per block, with products of mistakes in
place of `S`. Quotients of groups that give shelter give shelter, because the image of a shelter is a shelter.

**The corridor.** The infinite dihedral group `D` does not give shelter. *Let `g` be the position in `F` with the largest place `x`
on the line. The answer moves the walker by `m` if they were not turned and by `-m` if they were. Neither result may exceed `x`, so
`m = 0`. But a push by 1 is also possible, and `x + 1` is larger than `x`.*

**Claim.**
1. **A simple group can give shelter, and its subgroups need not.** Let `T` be a minimal homeomorphism of the Cantor set,
   `[[T]]` its topological full group, and `G = [[T]]'` its commutator group. Then `G` gives shelter, and `G` contains `D`,
   which does not. If `T` is a subshift, `G` is a finitely generated infinite simple group.
2. **Groups of integer matrices.** A subgroup `G` of `GL_n(Z)` gives shelter if and only if it has a finite normal series
   with finite or free abelian factors in which every element of `G` acts on every free abelian factor with positive real
   eigenvalues only. The same holds for all virtually polycyclic groups `G`.
3. **No direction at infinity.** Let `G` act by isometries on a hyperbolic space such that some element moves along an axis
   and no point at infinity is fixed by all of `G`. Then `G` does not give shelter.
4. **Finite index.** If a finitely generated group gives shelter, then all its subgroups of finite index have the same first
   Betti number.
5. **A robot with a late compass.** In every step a robot in the plane is pushed by at most 1 and turned by at most `α`, and
   learns both only after its next command is given; so the command depends only on what is known before the step. It can
   stay in a bounded region if and only if `α < 90` degrees.

**Examples.**
- By item 2 all finitely generated nilpotent groups give shelter. Of the 17 wallpaper groups exactly one does, the group
  of translations.
- For `A` in `SL_2(Z)` the group `Z^2 x|_A Z` gives shelter exactly if the trace of `A` is at least 2. For suitable matrices of
  trace 3 and -3 the two groups have isomorphic subgroups of index 2.
- By item 3 free products of two nontrivial groups, the groups of closed surfaces of negative Euler characteristic, their mapping class
  groups, and `Out(F_n)` for `n >= 2` do not give shelter.
- If `N` is a locally finite normal subgroup of `G` and `G/N` gives shelter, then `G` does. So the lamplighter group `Z/2 wr Z` gives shelter.

**What it sees.** The property is not a coarse one: `Z` and `D` look the same from far away. It is not inherited by
subgroups. `D` can fail inside the group `G` of item 1 because in `G` the answers may lie outside `D`. Matrices cannot
explain item 1: a finitely generated infinite simple group has only the trivial homomorphism to a group of matrices.

**Limits.** We found nobody who asked for this property; it is a game of our own. For groups of matrices the answer is a condition on
eigenvalues of a known kind.

**What was known.** The groups in item 1 were studied by T. Giordano, I. Putnam and C. Skau (*Full groups of Cantor minimal systems*,
Israel J. Math. 111 (1999)), H. Matui ([math/0404117](https://arxiv.org/abs/math/0404117)), and R. Grigorchuk and K. Medynets
([1105.0719](https://arxiv.org/abs/1105.0719)); we use their results that these groups are simple, finitely generated for subshifts, and that the
stabilizer of a half-orbit is locally finite. Robots that all receive the same command were studied by A. Becker and T. Bretl. In eight
web searches (excerpts only) on games on groups with delay, control with late information on Lie groups, eigenvalues of
polycyclic groups, orderable groups and full groups we found no earlier answer.

## Attempts

- *Grigorchuk's group.* We predicted, before any calculation, that it has a shelter for `S = {a, b, c, d}` inside the ball of
  radius 10. That was wrong: there is none in the ball of radius 19, which has 22431 elements. Whether the group gives
  shelter is open. None of the obstructions on the proof page applies: the group is finitely generated and every element has
  finite order, so its images in groups of matrices and of affine maps are finite, no element moves along an axis, and all
  subgroups of finite index have first Betti number 0.
- *The method of item 1 for Grigorchuk's group.* The sorting step needs many finitary elements, that is, elements that only
  change the first few letters of a word. In this group they are only `1` and `a`. So the method does not carry over as it
  stands.

**Open.**
1. Is every group that gives shelter amenable?
2. Does Thompson's group `V` give shelter?
3. Does Grigorchuk's group?
