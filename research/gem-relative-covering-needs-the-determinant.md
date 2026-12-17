---
rg: 2
id: gem-relative-covering-needs-the-determinant
kind: claim
title: In PSL_n(q) the number of conjugates of h needed to build x is, up to a constant, the ratio of their ranks plus a determinant term, and without that term relative covering is false
distinct_from:
  liebeck-shalev-normal-subset-covering: "That is the absolute statement: how many conjugates of h cover the whole group. This is the relative one: how many are needed for one given x."
  gem-every-distance-inequality-is-bounded-width: "That turns inequalities between lengths into products of conjugates. This computes the number of conjugates in PSL_n(q) for two single elements. It gives no words."
---
**Status.** Proved, see the route `gem-relative-covering-needs-the-determinant-proof`. AI proof, read line by line by a second AI agent, who found it correct. No human expert has read it. It quotes two
lemmas of Schneider and Thom (Proc. AMS 149 (2021), 1929-1942, arXiv:1709.06286).

**Credit.** That the determinant destroys a naive relative covering is theirs: their Example 1 does it in `SL_q(q)`, which is `PSL_q(q)`. Relative covering for elements of `SL_n(q)` measured by
`rk(1 - h)` is their Lemma 7. The absolute covering theorem is due to Liebeck and Shalev (Annals 2001). What is added here is the family in item 1 and the two-sided formula in item 2.
No careful search has been made for the formula, so nothing is said about novelty.

## Statement

Let `h`, `x` be nontrivial elements of a simple group `PSL_n(q)`. Let `rho(h)` be the least rank of `H - lambda`, for a lift `H` of `h` and `lambda` in `F_q^*`. If `rho(h) < n/2`, then `h` has
exactly one lift `h~` to `GL_n(q)` with `rk(h~ - 1) < n/2`. Put `det(h) = det(h~)`. It is an `n`-th power in `F_q^*`, and it need not be `1`. Let `N(x;h)` be the least number of conjugates of `h`
and `h^(-1)` with product `x`.

1. **The naive lemma is false.** Let `n >= 3` and let `q - 1` not divide `n`. Choose `lambda` in `F_q^*` with `lambda^n != 1`. Let `t` be the image of a transvection and `x` the image of
   `lambda diag(lambda^(-n), 1, ..., 1)`. Then `rho(t) = rho(x) = 1`, and `log|class of x| <= 2 log|class of t|`, but `N(x;t) >= n - 1`.
2. **The true size.** There is an absolute constant `C` such that for all `n`, `q`, `h`, `x`:
   - if `rho(h)` and `rho(x)` are below `n/2`, then `N(x;h)` equals `1 + rho(x)/rho(h) + min(k, n/rho(h))` up to a factor `C`. Here `k` is the least `|j|` with
     `det(h)^j = det(x)`, and `k` is infinite if there is no such `j`;
   - otherwise `N(x;h)` equals `n/rho(h)` up to a factor `C`.
3. **Commutators have one scale.** There is an absolute constant `C` with `N([a,b];h) <= C (1 + min(rho(a), rho(b))/rho(h))` for all `a`, `b` and all `h != 1` in `PSL_n(q)` with `[a,b] != 1`.
   So every length `L` on `PSL_n(q)` satisfies `L([a,b]) <= C (1 + rho(a)/rho(h)) L(h)`.

## What it is for

- It answers the question left by the frame "the logarithm of the class size is the cheapest length": is `x` a product of about `p(x)/p(h)` conjugates of `h`, where
  `p(h) = log|class of h| / log|K|`? In `PSL_n(q)` the answer is no, for every `q >= 4` and infinitely many `n`. The length `L(y) = min(1, N(y;t)/(n-1))` has `L(t) <= 1/(n-1)` and `L(x) = 1`,
  while `p(t)` and `p(x)` differ by a factor of at most `2` and both tend to `0`.
- The determinant is the only obstruction. It vanishes on commutators, so for perfect groups item 3 gives back the statement that was wanted.

## What it does not give

It produces no group and no words. It says that in `PSL_n(q)` lengths of commutators are governed by ranks. Whether some words `r_1, ..., r_k, w`, with `w` not a consequence of the `r_i`, satisfy
`rho(w(g)) <= C max_i rho(r_i(g))` in all `PSL_n(q)` is untouched. That is the open question behind `non-weakly-sofic-group-exists`.

## Attempts

- **Relative covering by class sizes alone.** Broken by item 1: class sizes do not see the determinant.
- **Other classical groups.** Not done. Lemma 7 of Schneider and Thom covers symplectic, orthogonal and unitary groups; the part of the determinant is then played by the scalar and, for unitary groups,
  by a determinant of norm `1`.
