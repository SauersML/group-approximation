---
rg: 2
id: one-view-from-far-away-or-infinitely-many
kind: claim
title: A finitely generated infinite matrix group looks the same from far away for every choice of generators if it has two ends, and has infinitely many different views from far away otherwise; the same for hyperbolic and for solvable groups
distinct_from:
  lanes-of-a-two-ended-group-are-half-a-sphere: that finds the scale of the one view of a two-ended group; this says that no other group of these kinds has only one view.
---
**Setting.** `G` is an infinite group with a finite generating set. For a finite generating set `S` let `|g|_S` be the smallest number of elements of `S` and inverses of such elements with product `g`. Two finite generating sets `S`, `T` *give the same view from far away* if there is a number `c > 0` such that

`|g|_S / |g|_T -> c` as `g` leaves every finite subset of `G`.

This is an equivalence relation; its classes are the *views* of `G`. An element `w` is *undistorted* if `|w^n|_S >= a n` for some `a > 0` and all `n >= 1`; this does not depend on `S`. `G` has *two ends* if and only if it has an infinite cyclic subgroup of finite index.

**Statement.**

1. If `G` has two ends, it has exactly one view.
2. If `G` has exponential growth and an undistorted element, it has infinitely many views. More exactly: for every `S` and every undistorted `w`, each view contains only finitely many of the sets `S u {w^n}`, `n = 1, 2, ...`
3. If `G` has a nilpotent subgroup of finite index and does not have two ends, it has infinitely many views.
4. So for every infinite finitely generated group that is linear over a field, or hyperbolic, or solvable, the number of views is one if the group has two ends, and infinite otherwise.

**What it says.** Look at a group from very far away. You no longer see single elements, only distances, up to the choice of a unit. How much of what you see is the group, and how much is the ruler, that is, the choice of generators? For a road, a group with two ends, the ruler does not matter: every choice shows the same line. For every other matrix group the ruler can always be seen. The plane `Z^2` looks like a diamond, a square, a hexagon, or any other polygon with rational corners that is symmetric about its centre. A free group of rank at least 2 has infinitely many views too.

**The idea.** Add one long step `w^n` to the generators. In the direction of `w` distances become shorter by a factor of about `n`. If the view were still the same, all distances would be shorter by this factor. Then very many elements would have to be written with very few letters, and there are not enough words for that. In groups of polynomial growth there are enough words, and there the long step can be seen as a sharp corner of the unit ball.

**What it does not say.** We do not know an infinite finitely generated group without two ends that has only one view. (Two or any other finite number of views never occur: `every-group-has-one-view-or-infinitely-many`.) By part 2 such a group has no undistorted element, or it does not have exponential growth. Infinite torsion groups are not covered.

**Known before.** Checked 16 December 2026 (web searches; papers seen partly as excerpts). That all geometric metrics of a group with two ends agree up to scale and bounded error, which contains part 1, is noted by Le Donne, Pallier and Xie ([arXiv:2208.06510](https://arxiv.org/abs/2208.06510), Section 6); there one also finds two different views of the lamplighter groups. For non-elementary hyperbolic groups the space of metrics up to scale and bounded error is known to be very large (Oregon-Reyes, [arXiv:2204.12545](https://arxiv.org/abs/2204.12545)). When the ratio tends to 1, does the difference of the two lengths stay bounded? This question of Burago and Margulis has a positive answer for `Z^d` and for hyperbolic groups, and a negative one in general (Breuillard, [arXiv:0704.0095](https://arxiv.org/abs/0704.0095)). For groups of polynomial growth the views are described by Pansu and by Breuillard. We found no statement that counts the views for all groups of a kind.
