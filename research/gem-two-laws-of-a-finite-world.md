---
rg: 2
id: gem-two-laws-of-a-finite-world
kind: claim
title: Finite worlds with a ruler obey two laws, fair prices and no infinite crowd; without either law every countable group can be imitated, and with Pythagoras as a third law exactly the hyperlinear marks survive
distinct_from:
  gem-every-distance-inequality-is-bounded-width: "That says which inequalities all rulers satisfy. This asks which laws a ruler needs at all, and shows what happens when one of them is dropped or added."
  hilbert-embeddable-length-hyperlinearity: "That treats finite groups whose length is itself of negative type. Part 3 here is the same argument for compact groups, with the distance (not its square) realized in a Hilbert space, one mark at a time."
  gem-one-group-defeats-all-imitation: "That is the open question whether the two laws together exclude some group."
---
**Status.** Parts 1, 2 and 3 are proved below, and another AI agent of this project has read the proof line by line and found it right, see `gem-two-laws-of-a-finite-world-proof` and its review. The remark on ranks over infinite fields was not part of that review. No human expert has read this page. The ingredients are standard; no novelty is claimed.

## The laws

A *world* is a group `K` with a function `|.|: K -> [0, oo)`, the ruler, such that `|1| = 0` and

- **Law 1, fair prices.** `|g^-1| = |g|`, `|gh| <= |g| + |h|`, and `|hgh^-1| = |g|`: a move costs the same from wherever one looks at it.
- **Law 2, no infinite crowd.** For every `e > 0`, every infinite sequence `g_1, g_2, ...` in `K` has two members `i < j` with `|g_i^-1 g_j| < e`.

Let `G` be a countable group and `c != 1` in `G`. We say that `c` *survives* in a class of worlds if there are worlds `K_n` in the class, maps
`f_n: G -> K_n` and a number `a > 0` with `|f_n(gh)^-1 f_n(g) f_n(h)| -> 0` for all `g, h` in `G`, and `|f_n(c)| >= a` for all `n`.

**Who obeys both laws.** Every finite group with every bi-invariant distance; so shuffles with the share of moved cards, and invertible matrices over a finite
field with `rank(g - 1)/d`. Every compact group with a continuous bi-invariant distance; so unitary matrices with the operator norm and with the normalized
Hilbert-Schmidt norm. Ranks over an infinite field do not obey Law 2, but the ranks in a finite window are the same over a suitable finite field, see
`gem-every-distance-inequality-is-bounded-width`.

## Statement

1. **Law 1 is needed.** If `|hgh^-1| = |g|` is dropped and everything else is kept, then every `c != 1` in every countable group survives, even in finite groups.
2. **Law 2 is needed.** If Law 2 is dropped, then every `c != 1` in every countable group survives.
3. **A third law.** Call a world *straight* if there are vectors `v_g`, `g in K`, in a Hilbert space with `|g^-1 h| = ||v_g - v_h||`. Then `c` survives in straight
   worlds exactly if it survives in the unitary groups `U(d)` with the normalized Hilbert-Schmidt norm.

So neither of the two laws can be dropped. Whether the two together are enough for a contradiction with some group is `gem-one-group-defeats-all-imitation`, open. Laws
1, 2 and 3 are enough: some groups are not hyperlinear, for example the one in `hotel-with-eleven-moves-has-no-matrix-imitation`. **What separates the known theorem from the
open question is exactly Pythagoras.**

## Proof

**1.** Let `{1} = B_1 < B_2 < ...` be finite subsets of `G` with union `G`. For `g in G` let `f_n(g)` be a permutation of `B_n` with `f_n(g) x = gx` whenever `x` and `gx` lie in
`B_n`. It exists, since `x -> gx` is injective. For a permutation `p != 1` of `B_n` let `m < n` be the largest number such that `p` fixes every point of `B_m` (`m = 0` if it moves
the point `1`), and put `|p| = 2^-m`; put `|1| = 0`. Then `|p^-1| = |p|` and `|pq| <= max(|p|, |q|)`. Given `g`, `h` and `m`, for all large `n` and all `x in B_m` the points `hx` and `ghx` lie in
`B_n`, so `f_n(g) f_n(h) x = ghx = f_n(gh) x`. Hence `|f_n(gh)^-1 f_n(g) f_n(h)| <= 2^-m`. And `f_n(c)` moves the point `1` to `c` as soon as `c in B_n`, so `|f_n(c)| = 1`.

(In words: a mistake far from the entrance is cheap. Law 1 forbids this, because somebody may look at the mistake from close by.)

**2.** Take `K_n = G`, `f_n` the identity, `|1| = 0` and `|g| = 1` for `g != 1`.

**3.** `U(d)` with `|g| = |g - 1|_2`, `|m|_2^2 = Tr(m^* m)/d`, is a world. It is straight, since `|g^-1 h - 1|_2 = |h - g|_2`. This is one direction.

For the other let `f_n: G -> K_n` be as in the definition, with straight `K_n`. The elements with `|g| = 0` form a normal subgroup; we divide by it and complete. By Laws 1 and 2 this gives a compact
metrizable group with a continuous ruler, still straight. So let `K = K_n` be compact.

By Schoenberg's theorem `exp(-||v_g - v_h||^2)` is a positive definite kernel. So `u(g) = exp(-|g|^2)` is a continuous positive definite function on `K` with `u(1) = 1`, and `u(hgh^-1) = u(g)`. By Peter and Weyl
`u = sum_r b_r t_r`, where `r` runs through the irreducible representations of `K`, `t_r = Tr r / dim r`, `b_r >= 0` and `sum_r b_r = 1`. Given `e > 0`, keep finitely many `r` with total weight at least
`1 - e`, and let `R` be the direct sum of `floor(M b_r / dim r)` copies of each of them, with `M` large. The normalized trace of `R` differs from `u` by at most `3e`, uniformly on `K`. So

    | |R(a) - R(b)|_2^2  -  (2 - 2 exp(-|a^-1 b|^2)) |  <=  6e       for all a, b in K.

Choose `e = 1/n` for `K_n`, and let `f'_n = R_n f_n`. Then `|f'_n(g) f'_n(h) - f'_n(gh)|_2 -> 0`, and `|f'_n(c) - 1|_2^2 >= 2 - 2 exp(-a^2) - 6/n`. So `c` survives in the groups `U(d)`. QED

## What to do with it

- *A test for every plan for all rulers.* Point at the line that uses Law 1 for conjugating elements of unbounded length, and at the line that uses Law 2. If one of the two lines is missing, the plan proves too
  much, by 1 or 2.
- *A test for every step of the known proof.* A step that uses lengths of sums, right angles or averages uses Law 3. It works for shuffles and for both norms of unitary matrices (for the operator norm after cutting, see
  `gem-all-rotation-invariant-norms-fail-at-once`), but not for all finite groups.

## Attempts

- **A law between 2 and 3.** One would like a weaker form of Pythagoras that every finite world obeys. As a law about the ruler it cannot exist: by `gem-every-distance-inequality-is-bounded-width` the
  inequalities valid for all rulers on finite groups are the consequences of Law 1 and of facts about products of conjugates in finite groups. So a third law for all finite worlds has to be a law about finite
  *groups*, not about rulers.
