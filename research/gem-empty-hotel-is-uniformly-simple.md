---
rg: 2
id: gem-empty-hotel-is-uniformly-simple
kind: claim
title: In the empty hotel every element is a product of at most sixteen conjugates of any given element other than 1 and its inverse
distinct_from:
  gem-empty-hotel-is-simple: that shows that the group is simple, so some number of conjugates is enough for each pair of elements; this gives one number for all pairs.
  gem-empty-hotel-all-or-nothing: that says that in an imitation either everything dies or nothing does; this compares the sizes of any two moves.
---

**A written proof exists; nobody but its author has read it.** It is in `research/artifacts/drafts-1217/gem-empty-hotel-is-uniformly-simple-draft.md`, and it uses `gem-empty-hotel-is-simple`, which has been read and found correct.
The word identities in it were tested by a small program on random lamps, for one choice of `beta`. That is a test, not a proof.

## Statement

`Q` is the empty hotel, the group of the eight plain shuffles of `hotel-with-eleven-moves-has-no-matrix-imitation`.

1. For all `g, q in Q` with `q != 1`, `g` is a product of at most `16` conjugates of `q` and `q^(-1)`.
2. Let `B` be the group of all elements of `Q` that do nothing in room `*`. Then `B` is perfect. Every element of `Q` is a product of at most `4` commutators.

We did not try to make the numbers small.

## What it says about imitations

Let `|.|` be a function on `Q` with `|1| = 0`, `|gh| <= |g| + |h|`, `|g^(-1)| = |g|` and `|hgh^(-1)| = |g|`. Then `|g| <= 16 |q|` for all `g` and all `q != 1`. So:

- **All or nothing, with a number.** In the limit of a sequence of imitations of `Q` by finite groups with bi-invariant distances, either all moves have length `0`, or any two moves other than `1` have lengths that differ by a factor of at most `16`. For ranks: `rk(q - 1)` is at least `1/16` of the supremum of all `rk(g - 1)`.
- **In finite groups.** For each pair `g`, `q != 1` there are finitely many relations `r_1, ..., r_k` of `Q` and a number `m`, such that for all values of the eight letters in any group with a bi-invariant distance `|g| <= 16 |q| + m max |r_i|`. The number `16` does not depend on the pair, `m` and the list do.
- **For choosing models it is no extra condition.** In every weakly sofic group one can pick the distances such that any finite set of elements other than `1` has length exactly `1`: replace a length `L` by `min(1, L/a)`, where `a` is the least length on the set (`gem-uniform-simplicity-does-not-stop-imitation`). So the number `16` does not make models
  of `Q` harder to find. What it adds concerns *every* imitation, also one that was not chosen well: if a single move other than `1` is small in it, all moves are small.
- **It does not decide whether `Q` is weakly sofic.** It only says that a model cannot have a small move next to a large one. Thompson's group `V` is also uniformly simple (Gal and Gismatullin), and it is sofic by a preprint (`thompson-v-is-sofic`).

## Credit

The way from "perfect" to a bounded number of commutators is the displacement trick of Burago, Ivanov and Polterovich (Conjugation-invariant norms on groups of geometric origin). Uniform simplicity of groups that act in a similar way, `V` included, is due to Gal and Gismatullin (Uniform simplicity of groups with proximal action,
Trans. Amer. Math. Soc. Ser. B 4 (2017), arXiv:1602.08740). We have not checked whether one of their general theorems covers `Q` directly.

## Open

- *Is `Q` finitely presented?* Not decided, and not seriously tried. What has to be shown first: that "moves in room `0` commute with moves in room `k`", for all `k` at once, follows from finitely many relations. A shift and one swap of neighbours alone do not give such a thing (Houghton's second group is finitely generated and not finitely
  presented), so a proof must use that the rooms can be moved in more ways than by the shift `e`.

## Attempts

- *The short way.* If `g_+` ("run `g` in all rooms `k >= 0`") were in `Q` for every `g in B`, then `g_0 = [g_+, e]` would be one commutator, and `8` conjugates would be enough. We know `g_+ in Q` for programs only. For the swap of rooms `0` and `1` we do not know it. The proof goes around this by showing that `B` is perfect.
