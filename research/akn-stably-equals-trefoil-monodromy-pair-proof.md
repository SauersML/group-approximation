---
rg: 2
id: akn-stably-equals-trefoil-monodromy-pair-proof
kind: route
title: Add the two fibre generators, rewrite the braid relator as the monodromy, and eliminate both old generators
target: akn-stably-equals-trefoil-monodromy-pair
requires: []
---

`AK(n)` presents the trivial group. Let `D = xyx = yxy`. Then `D x D^-1 = y` and `D y D^-1 = x`, so
conjugating `x^n = y^(n+1)` by `D` gives `y^n = x^(n+1)`. Hence `x^n = y^n y = x^(n+1) y` and
`y = x^-1`. The braid relation gives `x = y`, so `x^2 = 1`, and the second relation gives
`x^(2n+1) = 1`. So `x = y = 1`. The moves below do not change the group, so every presentation below is
a balanced presentation of the trivial group. Write `u ~ v` for relators that
differ by a cyclic permutation or inversion; these are moves (AC2) and (AC3).

**Step 0: two composite moves.** Let `R_1, ..., R_k` be the relators.
- *Rewriting.* If `R_i = p u q` and `u v^-1` is a product of conjugates of relators `R_j^(+-1)` with
  `j != i`, then `R_i` can be replaced by `p v q`. Indeed `p v q = (p (u v^-1)^-1 p^-1) R_i`, and
  multiplying `R_i` by a conjugate of `R_j^(+-1)` is a composite of (AC1)-(AC3) that leaves the final
  `R_j` unchanged.
- *Adding a generator.* Let `v` be a word in the old generators. Add `z` with relator `z` by (AC4).
  The old relators present the trivial group, so `v` is a product of conjugates of them. By rewriting,
  the relator `z` can be replaced by `z^-1 v` (after an inversion).
- *Eliminating a generator.* Let one relator be `z^-1 v` with `v` free of `z`. Rewriting replaces `z` by
  `v` in all other relators. These now do not contain `z`, and they present the trivial group on the
  remaining generators, since eliminating `z` does not change the group. So `v` is a product of
  conjugates of them, the relator `z^-1 v` can be replaced by `z^-1`, and `z` is removed by (AC5).

**Step 1: new generators.** Start from `AK(n)` with relators `R_1 = x y x (y x y)^-1` and
`R_2 = x^n y^-(n+1)`. Add `a` with relator `a^-1 y x^-1`, and then `b` with relator
`R_4 = b^-1 x a x^-1`.

**Step 2: eliminate `y`.** The relator `a^-1 y x^-1` is, up to `~`, `y^-1 a x`. Eliminating `y = a x` gives
- `R_1 = x a x^2 (a x^2 a x)^-1 = x a x a^-1 x^-2 a^-1`;
- `R_2 = x^n (a x)^-(n+1)`;
- `R_4 = b^-1 x a x^-1`, unchanged.

**Step 3: the braid relator is the monodromy.** Modulo `R_4`, `x a` can be rewritten as `b x` and `x a^-1` as
`b^-1 x`. So

`R_1 = (x a) x a^-1 x^-2 a^-1  ->  b x (x a^-1) x^-2 a^-1  ->  b x b^-1 x x^-2 a^-1 = b x b^-1 x^-1 a^-1`.

The inverse of the last word is `a x b x^-1 b^-1`, and conjugating by `a` gives
`R_1' = x b x^-1 b^-1 a = (x b x^-1)(a^-1 b)^-1`. So `R_4` and `R_1'` say that `x a x^-1 = alpha(a)` and
`x b x^-1 = alpha(b)`.

**Step 4: the second relator.** By Step 3, `x w` can be rewritten as `alpha(w) x` for every word `w` in
`a, b`, using only `R_4` and `R_1'`. By induction `(a x)^k` can be rewritten as
`a alpha(a) ... alpha^(k-1)(a) x^k`. For `k = n + 1` this is `W_n x^(n+1)`. So `R_2` becomes
`x^n x^-(n+1) W_n^-1 = x^-1 W_n^-1`.

**Step 5: eliminate `x`.** The relator `x^-1 W_n^-1` has the form of Step 0 with `z = x` and
`v = W_n^-1`. The other relators become

`R_4 = b^-1 W_n^-1 a W_n` and `R_1' = W_n^-1 b W_n (a^-1 b)^-1`.

These are the relators of `Q(n)`. All moves are reversible, so the stable classes agree.

**The case n = 3.** `alpha^2(a) = a^-1 b` and `alpha^3(a) = b^-1 a^-1 b`. So
`W_3 = a . b . a^-1 b . b^-1 a^-1 b = a b a^-2 b`. The first relator is `~` to `a^-1 W_3 b W_3^-1`, which is
cyclically `b a^-2 b a^2 b^-1 a^-1`. The second is `~` to `b^-1 W_3 a^-1 b W_3^-1`, which reduces to
`b^-1 a b a^-2 b a b^-1 a^-1`.
