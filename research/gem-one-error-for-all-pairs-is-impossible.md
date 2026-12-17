---
rg: 2
id: gem-one-error-for-all-pairs-is-impossible
kind: claim
title: If every element of an infinite group is a product of at most N conjugates of any given nontrivial element and its inverse, then every map to a compact group with error at most e on all pairs stays within 8Ne of 1
distinct_from:
  gem-bounded-names-only-for-hyperbolic-groups: "That mentions the same pigeonhole as a plan and shows that counting relators cannot make the errors uniform. This is the pigeonhole itself, as a theorem with its constant and with an example."
  corona-defect-is-not-uniform: "That warns that approximations in the operator norm need not have one error for all pairs. This proves that for some groups they never do, for any compact group and any bi-invariant distance that gives its topology."
---
**Status.** Complete proof below, from nothing. Reviewed by a second AI agent of this project (`research-reviews/gem-one-error-for-all-pairs-is-impossible.md`), not by a human expert.
After the review only the condition on the topology of `K` was added, as the reviewer had asked. The argument is short and we claim no novelty.

## Statement

Let `G` be an infinite group and `N` a number such that for every `g != 1` in `G` every element of `G` is a product of at most `N` conjugates of `g` and `g^-1`. Let `K` be a
compact group with a bi-invariant distance `d` that gives its topology, for example a finite group with any bi-invariant distance, and let `f: G -> K` be any map with

    d( f(gh), f(g) f(h) ) <= e     for ALL g, h in G.

Then `d(f(a), 1) <= 8 N e` for all `a` in `G`.

*For one element.* The proof uses less. If one fixed `a` is a product of at most `N` conjugates of `g` and `g^-1` for every `g != 1`, then `d(f(a), 1) <= 8 N e` for this `a`.

**Examples.** If all nontrivial elements of an infinite group `G` are conjugate, then `N = 1`: every map with error `e` on all pairs stays within `8e` of 1. Some of these
groups are sofic (`gem-rigid-norms-do-not-stop-imitation`, part 3). Another example is `G = PSL_2(k)` with `k` algebraically closed, and `N = 4` (`gem-rigid-norms-do-not-stop-imitation`). So all maps with error `e` on all pairs stay
within `32 e` of 1. If `k` is the algebraic closure of a finite field, the same `G` is a union of finite groups, and so it can be imitated perfectly on every finite
set of pairs.

## Proof

Write `|x| = d(f(x), 1)`.

1. *Two guests with nearly the same key.* Let `t > 0`. As `K` is compact and `d` gives its topology, finitely many sets of diameter at most `t` cover `K`. As `G` is infinite, there are `g_1 != g_2` with `d(f(g_1), f(g_2)) <= t`. Put `g = g_1 g_2^-1`, so `g != 1`. As
   `f(g) f(g_2)` is within `e` of `f(g_1)`, we get `|g| = d(f(g) f(g_2), f(g_2)) <= e + t`.
2. *Everything is built from `g`.* The rule for pairs gives
   - `|xy| <= |x| + |y| + e`, and `|1| <= e`, since `f(1) f(1)` is within `e` of `f(1)`;
   - `f(u) f(u^-1)` is within `e` of `f(1)`, so `f(u^-1)` is within `2e` of `f(u)^-1`, and `|u^-1| <= |u| + 2e`;
   - `f(u x u^-1)` is within `2e` of `f(u) f(x) f(u^-1)` and so within `4e` of `f(u) f(x) f(u)^-1`; hence `|u x u^-1| <= |x| + 4e`.

   So a conjugate of `g` or `g^-1` has `|.| <= |g| + 6e`. A product of at most `N` of them has `|.| <= N(|g| + 6e) + (N-1)e`, and this is at most `N(8e + t)`; the
   empty product is covered by `|1| <= e`.
3. Every `a` in `G` is such a product, and `t` was arbitrary. QED

## What it gives

- *All rulers at once, with uniform errors.* The theorem covers permutations with the Hamming distance, unitary matrices with either norm, matrices over finite
  fields with the rank, and all finite groups. In this form the big question has a half-page answer.
- *Where the finite size enters.* Only in step 1. The group `G` itself, with the trivial distance, is not compact, and the identity map has error 0.
- *What is missing for the real question.* An imitation has a small error only on a finite list of pairs. So one needs a group in which a small error on a
  finite list can be improved to one error for all pairs, after a change of the map. The example shows that this is not automatic.

## Attempts

- **Uniform errors from counting relators.** Impossible for such groups: `gem-bounded-names-only-for-hyperbolic-groups`.
- **Uniform errors from width theorems for finite groups.** Finite groups do give one price for infinitely many words with unbounded areas; see
  `gem-free-group-length-beyond-finite-groups`. All words found there are relators already, so this has not led to a multiplication table.
