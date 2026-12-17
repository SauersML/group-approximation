---
rg: 2
id: gem-private-conjugation-equations-say-only-width
kind: claim
title: Over any group, every element is a product of at most four conjugates of any given nontrivial element and its inverse, so a system of conjugation equations with private unknowns tests weak soficity only through its relators
distinct_from:
  gem-every-distance-inequality-is-bounded-width: "That shows that inequalities between lengths are the same as bounded width in finite groups. This looks at the other side, solvability over an arbitrary group, and shows that these equations can fail there only when all the elements on the right are 1."
  gem-free-group-length-beyond-finite-groups: "That gives infinitely many words that are cheap at one price in all finite groups. This shows that the equations which express this are solvable over every group, so they exclude no group."
  glebsky-weak-soficity-is-metric-free: "That records the equation form of weak soficity. This describes one class of systems for which the equation form gives nothing beyond the width certificate."
---

**Status.** Proved below, elementary (one free product, one HNN extension). Nobody but the author has read the proof yet. No search was made and no novelty is
claimed. This is a wall for one kind of approach. It does not say whether some group is not weakly sofic.

## Statement

Let `G` be a group.

1. If `a != 1` and `g` are elements of `G`, then in some group that contains `G` the element `g` is a product of at most four conjugates of `a` and `a^-1`.
2. Consider a system of equations, finite or infinite. The `j`-th equation says

       g_j = a product of at most N_j conjugates of elements of A_j and their inverses,

   where `g_j` is in `G`, `A_j` is a finite subset of `G`, `N_j >= 4`, and the conjugating elements are the unknowns. No unknown occurs in two equations. Such a system is solvable over
   `G` if and only if `g_j = 1` for every `j` for which all elements of `A_j` are 1.

"Solvable over `G`" means: solvable in some group that contains `G`.

## Proof

**1.** If `g = 1`, take the empty product. If `g = a^-1`, one conjugate is enough. So let `g != 1` and `ga != 1`.

Let `H = G * <t>` with `t` of infinite order, and `u = a t a^-1 t^-1`. The word `u` is cyclically reduced of length 4 in the free product, so `u` has infinite order. The element `ug` is
conjugate to `g u = (ga) t a^-1 t^-1`. This is again cyclically reduced of length 4, because `ga != 1`. So `ug` has infinite order too.

Hence the HNN extension `L = < H, s | s u s^-1 = u g >` exists and contains `H`. In `L`

    g = u^-1 (s u s^-1) = (t a t^-1) (a^-1) (s a s^-1) (st a^-1 (st)^-1).

**2.** If all elements of `A_j` are 1, the right side is 1 in every group, so `g_j = 1` is necessary. Conversely, for each other `j` choose an `a_j != 1` in `A_j` and apply 1. Do this for one
equation after another, each time over the group already reached, and take the union (at limit steps as well). Solutions found earlier stay solutions, since the groups only grow. As no unknown
occurs in two equations, nothing found later interferes. QED

## What it means for the search

By `glebsky-weak-soficity-is-metric-free` (Lemma 1.2 of Glebsky 2023), a group is not weakly sofic exactly if some system of equations is solvable in all finite groups and not over the group.

- *These systems see only relators.* A system as in 2 can fail over `G` only through an equation in which all elements of `A_j` are 1 and `g_j` is not. That is the width certificate of
  `gem-every-distance-inequality-is-bounded-width`: relators on the right, a nontrivial word on the left.
- *Theorems of the Nikolov-Segal kind.* They say that in finite groups many elements are products of a fixed number of conjugates of given ones. Used for constants that are not 1 in `G`, such
  a statement excludes no group, because it holds over every group.
- *Shared unknowns catch no further groups.* If a group is not weakly sofic, then already one width certificate fails for it (Glebsky and Rivera, Theorem 4.3, as recorded in `non-weakly-sofic-group-exists`), and that is a system as in 2. Systems with
  shared unknowns, or with unknowns that are not only conjugating elements, could at most be easier to handle in finite groups. This page says nothing about how to find one.

## Attempts

- **Shared unknowns.** Not worked out. The step that breaks is "nothing found later interferes": with shared unknowns the HNN letters of different equations have to satisfy relations with each other,
  and `G` need not embed any more.
