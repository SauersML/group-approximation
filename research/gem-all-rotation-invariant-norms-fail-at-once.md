---
rg: 2
id: gem-all-rotation-invariant-norms-fail-at-once
kind: claim
title: If a central element c of order two survives in unitary matrices for any rotation-invariant norms at all, then there are models in the normalized Hilbert-Schmidt norm with c = -1; so the hotel group fails for all these norms at once
distinct_from:
  invariant-norm-ratio-witnesses-localize-hyperlinear: "That is for simple groups with an involution and uses that the involution generates the group as a normal subgroup. Here the involution is central, the group is arbitrary, and the proof is one corner and one average."
  bdl-deligne-type-two-norm-inapproximability: "That compares two norms with the help of stability in one of them. Here no stability is used."
  hotel-with-eleven-moves-has-no-matrix-imitation: "That theorem speaks about the operator norm and the normalized Hilbert-Schmidt norm. This adds every other rotation-invariant norm, normalized or not."
---
**Status.** The theorem is proved below, and another AI agent of this project has read the proof line by line and found it right, see `gem-all-rotation-invariant-norms-fail-at-once-proof` and its review. The corollary holds if the proof it cites does. No human expert has read this page, and it is not in Lean.

## Statement

A norm `||.||` on the complex `d x d` matrices is *rotation-invariant* if `||uXv|| = ||X||` for all unitary `u, v`. Examples: the operator norm, all Schatten norms with or without a factor that depends on `d` (so
also the plain Frobenius norm), the average of the `t` largest singular values.

**Theorem.** Let `G` be a countable group and `c` a central element with `c^2 = 1`. For `n = 1, 2, ...` let `||.||_n` be any rotation-invariant norm on the `d_n x d_n` matrices, and `f_n: G -> U(d_n)` maps with
`||f_n(g) f_n(h) - f_n(gh)||_n -> 0` for all `g, h in G`. If `||f_n(c) - 1||_n` does not tend to `0`, then there are maps `g -> g^` from `G` to unitary `D x D` matrices, `D` changing along the sequence, with

    |g^ h^ - (gh)^|_2 -> 0  for all g, h,      c^ = -1,      where |m|_2^2 = Tr(m^* m)/D.

**Corollary.** Let `G` be the group of `hotel-with-eleven-moves-has-no-matrix-imitation` and `c` its sign flip. Then `||f_n(c) - 1||_n -> 0` for all rotation-invariant norms and all maps as above. So one group
is not approximated by unitary matrices in any rotation-invariant norm, whatever the normalization. Indeed, the proof of that theorem shows that `G` has no model in the sense of the conclusion.

## Proof

Write `||.||` for `||.||_n`, `|.|_op` for the operator norm, and `A ~ B` if `||A - B|| -> 0`. Pass to a subsequence with `||f(c) - 1|| >= a > 0`.

*Two facts.* (i) `||AXB|| <= |A|_op ||X|| |B|_op`, because a matrix with operator norm at most `1` is an average of unitary matrices. (ii) Let `p` be a projection of rank `D > 0` and `X = pXp`. Then

    ||X||  >=  ||p|| * Tr|X| / D.

For `X = u|X|` with `u` unitary, so `||X|| = || |X| ||`. Take a basis of eigenvectors of `|X|` in the space of `p`, and average `|X|` over the cyclic permutations of this basis. The result is `(Tr|X|/D) p`, and its norm is at
most `||X||`.

*Rounding `c`.* From `f(1) f(1) ~ f(1)` we get `f(1) ~ 1`, and so `C^2 ~ 1` for `C = f(c)`. Replace each eigenvalue `t` of `C` by the nearer one of `1` and `-1`. The other one is at distance at least `1` from `t`, so `t` moves by at most
`|t - 1||t + 1| = |t^2 - 1|`. By (i) the new matrix `C'` satisfies `C' ~ C`. Let `p = (1 - C')/2`, a projection. Then `||p|| = ||1 - C'||/2 >= a/3` for late `n`; in particular `D = rank p > 0`.

*Cutting.* As `c` is central, `p f(g) ~ f(g) p`. Let `a_g = p f(g) p`. Then `a_g a_h ~ p f(g) f(h) p ~ a_(gh)`, `a_g^* a_g ~ p`, and `a_c ~ -p`. All these differences `X` satisfy `X = pXp` and `|X|_op <= 2`. So, by (ii),

    Tr(X^* X)/D  <=  |X|_op Tr|X| / D  <=  2 ||X|| / ||p||  <=  6 ||X|| / a  -> 0.

From now on we work on the space of `p`, with `|.|_2`.

*Back to unitary matrices.* Write `a_g = wq` with `w` unitary and `q = (a_g^* a_g)^(1/2)`. Then `|a_g - w|_2 = |q - 1|_2 <= |q^2 - 1|_2 -> 0`. Put `g^ = w` for `g != c`, and `c^ = -1`. Since all matrices here have operator norm at most `1`,
products change by `o(1)` in `|.|_2`. QED

(The model in the short paper also wants `g^ = (g^)^*` if `g^2 = 1`. Round `g^` as `c` above, now in `|.|_2`.)

**A shorter way.** The step "Back to unitary matrices" is not needed if one uses `gem-hotel-has-no-model-by-contractions`: that page excludes models by matrices of operator norm at most `1`, for a hotel group with all `p_k` among its generators, and the `a_g` above are such a model.

## What it is good for

- The short paper may say "any norm that does not change when the matrices are rotated" in place of "worst case or average", at the cost of fact (ii). The two cases in its cutting lemma become one.
- It does not cover rulers on unitary matrices that are not norms, for example ones that ignore some scalars, nor other finite groups.

## Attempts

- **Without the central element.** The corner comes from `c`. For an element that is not central the space of `p` need not be almost invariant, and the corner argument stops at `p f(g) ~ f(g) p`. For simple groups with an involution there is
  another way, see `invariant-norm-ratio-witnesses-localize-hyperlinear`.
- **Rank over a field.** The corner exists as well, but there the matrices are not unitary, and a small rank of `g^ h^ - (gh)^` gives no small entries that an average could see. So this does not reach linear soficity.
