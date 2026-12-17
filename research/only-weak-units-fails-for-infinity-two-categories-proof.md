---
rg: 2
id: only-weak-units-fails-for-infinity-two-categories-proof
kind: route
title: "The hexagon of exchanges passes through a set in every strict model, but it has infinite order in a free (infinity,2)-category"
target: only-weak-units-fails-for-infinity-two-categories
requires: [ring-of-three-atoms-free-weak-not-strict]
---

`X`, `X*`, `W(X)`, `D`, `L` are as in `ring-of-three-atoms-free-weak-not-strict-proof`: `X` is a polygraph of dimension 4 without identities in its boundaries, `D` the free `(infinity,2)`-category on it, and `L` a loop of 4-arrows of infinite order in `D`. Its section 3 is used.

**What I am least sure of:** whether (U) is what everybody means by "only the units are weak", and the lemma on adding identities.

*Weak categories without units.* Let `Theta'` be the category whose objects are the pasting shapes of Theta and whose maps are the strict functors that send no non-identity arrow to an identity; these are the injective ones. Whiskering and interchange are in it, collapses are not. A non-unital weak category is a presheaf of spaces on
`Theta'` with the Segal condition. Two examples: a strict non-unital infinity-category `C`, with the *sets* of functors from shapes to `C`; and any weak category, restricted along `Theta' -> Theta`.

**(U)** *What we assume about a strict non-unital infinity-category `C` with weak units.* It has an underlying complete weak category `U(C)` and a map `i : C -> U(C)` of non-unital weak categories such that (1) every object of `U(C)` is equivalent to one from `C`, and (2) for every parallel pair `s, t` of arrows of `C`, every arrow
`i(s) -> i(t)` of `U(C)` is, with fixed ends, equivalent to `i(c)` for some `c : s -> t` in `C`. Here objects count as arrows of dimension 0, and any two objects are parallel. For n-categories the second condition is asked only for `s, t` of dimension below `n`.
In words: passing to `U(C)` recognizes the units and adds no new arrows.

**Theorem.** `D` is not equivalent to `U(C)` for any `C` that satisfies (U).

**Lemma.** Let `W'(X)` be the free non-unital weak category on `X`. Then `W(X)` is `W'(X)` with identities added freely: the 4-arrows of `W(X)` are the disjoint union of the k-arrows of `W'(X)`, `k <= 4`. In particular the 4-arrows `y -> y*` form the same space in both.
*Proof.* Let `j : Theta' -> Theta`. Every map of Theta is uniquely a collapse followed by a map of `Theta'`. So the left Kan extension of `Y` along `j` has as value on a shape `t` the disjoint union of `Y(t')` over the collapses `t -> t'`. It satisfies the Segal condition, because compatible collapses of the globes of `t` glue to exactly one
collapse of `t`. So it is left adjoint to restriction, takes free cells to free cells, and takes `W'(X)` to `W(X)`. (Making `W(X)` complete does not change spaces of arrows with fixed ends.)

*Proof of the theorem.* Let `X'` be the free strict non-unital category on `X`; its 4-arrows are the 4-arrows of `X*` that are not identities. There are maps `W'(X) -> X'` and `W'(X) -> W(X) -> D`. By the lemma `L` is a loop `L'` in `W'(X)`.
Let `F : D -> U(C)` be an equivalence. Go through the cells of `X` by dimension. The source and target of the next cell are parallel composites of cells already treated, so they come from a parallel pair of arrows of `C`, as `i` respects composition. By (U) the image of the cell can be moved, with fixed ends, to an arrow from `C`; this is used for arrows of dimension 1 to 4, so for `s, t` of dimension 0 to 3. These arrows define a strict functor
`X' -> C`. The maps `W'(X) -> D -> U(C)` and `W'(X) -> X' -> C -> U(C)` agree on cells, and the homotopy between them is built in the same induction, so they agree. Look at the 4-arrows with fixed ends `y, y*`. In `X'` they form a set, so along the second way `L'` becomes trivial. Along the first it becomes `F(L)`, which is not trivial by section 3,
since `F` is an equivalence on 4-arrows with fixed ends. Contradiction.

`D` is an `(infinity,2)`-category, so an `(infinity,n)`-category for each `n >= 2`. The loop lives in `pi_3` of a space of 2-arrows, so it survives when these spaces are cut off above degree 3. This gives a weak 5-category, hence the case of weak
n-categories for each `n >= 5`.

**For spaces nothing follows.** When the 2-cells are invertible too, `L` becomes trivial. A reader's computation, not repeated by us: `L` then lies in `pi_4` of a space that has, up to dimension 5, the cells of a product of three spaces, one for each bar; each projection forgets two of the three bars, and with one bar the family is contractible.
