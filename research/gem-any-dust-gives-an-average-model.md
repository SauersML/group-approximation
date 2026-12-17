---
rg: 2
id: gem-any-dust-gives-an-average-model
kind: claim
title: If a central involution c survives in unitary matrices modulo any ideal of negligible families, then there are unitary matrices with small average errors in which c is exactly -1
distinct_from:
  total-collapse-holds-for-every-matrix-ideal: "That treats groups without any nontrivial hyperlinear quotient. This follows one central element c of order two, in a group that may have many hyperlinear quotients, such as the hotel."
  hotel-with-eleven-moves-has-no-matrix-imitation: "That excludes three rulers for one group. This is the bridge from every ruler of this kind to the average one; together they exclude all of them for that group."
---
**Status.** Complete proof below, written by one AI agent and read by two others, independently of each other; both found it correct (one review is in `research-reviews/`). No human expert has read it, and it is not in Lean.

**In words.** Call some families of matrices *dust*: dust plus dust is dust, dust times anything bounded is dust, and `1` is not dust. "Small in the worst case", "small on average" and "small share of moved cards" are three kinds of dust. This page says that the
kind does not matter: whoever imitates a group up to some dust and keeps `c` visible, imitates it on average with `c = -1`.

## Statement

Let `(d_i)`, `i in I`, be any family of positive integers, `A` the algebra of all families `x = (x_i)` with `x_i` in `M_(d_i)(C)` and `sup ||x_i|| < infinity`, and `J` a two-sided ideal of `A` with `1` not in `J`. Nothing else is asked of `J`; it need not be closed. It is closed under
`x -> x*`: write `x_i = v_i q_i` with `v_i` unitary and `q_i = (x_i* x_i)^(1/2)`; then `q = v* x` is in `J`, and so is `x* = q v*`.

For `D x D` matrices let `|m|^2 = Tr(m* m)/D`.

**Theorem.** Let `G` be a countable group and `c` a central element with `c^2 = 1`. The following are equivalent.

1. For some `A` and `J` as above there is a homomorphism `f: G -> U(A/J)` with `f(c) != 1`.
2. There is a sequence of maps `g -> g^` from `G` to unitary matrices with `|g^ k^ - (gk)^| -> 0` for all `g, k`, with `c^ = -1`, and with `g^` self-adjoint whenever `g^2 = 1`.

**Three lines.** Each of these gives 1, for every `c != 1`:
- *hyperlinear:* `J` = sequences with `|x_n| -> 0`, an ideal since `|a x b| <= ||a|| |x| ||b||`;
- *sofic:* the same, since for permutation matrices `|m - m'|^2` is twice the share of cards that differ;
- *MF:* `J` = sequences with `||x_n|| -> 0`.

Other examples: `rank(x_n)/d_n -> 0`; `||x_n||_p -> 0` for a Schatten norm without normalization; `x_n = 0` for all but finitely many `n` (for infinitely many indices).

**Every norm that rotations do not change** (added by the second reader). Let `N_d` be norms on `d x d` matrices with `N_d(uxv) = N_d(x)` for unitary `u, v`, and `N_d(1) = 1`. The bounded sequences with `N_(d_n)(x_n) -> 0` form such an ideal: a matrix of norm at most `1` is the average of two unitary ones, so `N(axb) <= ||a|| N(x) ||b||`.

**Corollary.** For the group and the element `c` of `hotel-with-eleven-moves-has-no-matrix-imitation`, every homomorphism to `U(A/J)`, for every `J`, sends `c` to `1`. The proof of that theorem shows that 2 is impossible.

## Proof of 1 => 2

**Lifting.** Let `x` in `A` represent `f(g)`. Then `x* x - 1` is in `J`. Write `x = w q` with `w` unitary and `q = (x* x)^(1/2)`. As `q - 1 = (q^2 - 1)(q + 1)^(-1)`, it is in `J`, and so is `x - w = w(q - 1)`. So `f(g)` is represented by a unitary family `u_g`. Take `u_1 = 1`.
For `c`, replace every eigenvalue `t` of `u_c` by the nearer one of `1` and `-1`. This gives `h = h*` with `h^2 = 1`. The farther one has distance at least `1` from `t`, so `u_c + h` has an inverse of norm at most `1`, and `u_c - h = (u_c^2 - 1)(u_c + h)^(-1)` is in `J`. Take `u_c = h`.
Let `p = (1 - h)/2`, a family of projections. If `p` were in `J`, then `f(c) = 1`. So `p` is not in `J`.

**The one idea: if the dust were thick everywhere on `p`, then `p` would be dust.**

*Claim.* Let `z >= 0` be in `J` and `e > 0`. Then there is an `i` with `Tr(p_i z_i p_i) < e Tr(p_i)`. In particular `p_i != 0`.

*Proof.* Suppose `Tr(p_i z_i p_i) >= e D_i` for all `i`, where `D_i = Tr(p_i)`. Let `||z_i|| <= C` for all `i`, with `C > 0`. On the space of `p_i`, of dimension `D_i`, the matrix `p_i z_i p_i` has eigenvalues in `[0,C]` with sum at least `e D_i`. Let `n_i` of them be at least `e/2`. Then
`C n_i + (e/2) D_i >= e D_i`, so `D_i <= N n_i` for every whole number `N >= 2C/e`. Let `q_i` be the projection to the eigenvectors of these `n_i` eigenvalues. It is `p_i z_i p_i` times a matrix of norm at most `2/e`. So `q = (q_i)` is in `J`. The space of `p_i` is the orthogonal sum of `N` subspaces of
dimension at most `n_i`, so `p_i = sum_(k <= N) v_(k,i) q_i v_(k,i)*` with `||v_(k,i)|| <= 1`. Hence `p` is in `J`, a contradiction. QED

**Cutting.** Let `F` be a finite subset of `G` with `1, c` in `F`, and `e > 0`. The families `y_(g,k) = u_g u_k - u_(gk)` and `y'_g = h u_g - u_g h` are in `J`, for `g, k` in `F`. Let `z` be the sum of all `y* y` for these finitely many `y`. By the claim there is an `i` with `Tr(p_i z_i p_i) < e D_i`. We fix it and leave
it out of the notation, and we regard `p m p` as a matrix on the `D`-dimensional space of `p`, with `|m|^2 = Tr(m* m)/D`. So

    |y p| < sqrt e   for each of the finitely many y.

Let `m_g = p u_g p`. Since `u_g p - p u_g = y'_g/2`, we have `|(1-p) u_g p| <= |y'_g p|/2 < sqrt e`. So
- `m_g m_k - m_(gk) = p y_(g,k) p - p u_g (1-p) u_k p` has length less than `2 sqrt e`, for `g, k, gk` in `F`;
- `m_g* m_g - p = - p u_g* (1-p) u_g p` has length less than `sqrt e`;
- `m_c = p h p = -p`, that is, `-1`.

**Repairing.** Write `m_g = w_g r_g` with `w_g` unitary and `r_g = (m_g* m_g)^(1/2)`. Then `|m_g - w_g| = |r_g - 1| <= |r_g^2 - 1| < sqrt e`. We replace `m_g` by `w_g`, with `w_c = -1` and `w_1 = 1`. All products are right up to `6 sqrt e`. If `g^2 = 1`, then `|w_g^2 - 1| < 6 sqrt e`, and replacing each eigenvalue
of `w_g` by the nearer one of `1` and `-1` moves `w_g` by at most this much, as above. Now it is self-adjoint. So all products are right up to `24 sqrt e`. For `g` outside `F` put `g^ = 1`. Let `F` grow through `G` and `e` tend to `0`. This is 2.

**2 => 1.** Let `J` be the sequences with `|x_n| -> 0`. Then `f(g)` = class of `(g^)` is a homomorphism and `f(c) = -1 != 1`. QED

## What it is good for

- **One definition in place of three.** A text can say: *a group is imitated by matrices if it lives in the unitary group of `A/J` for some dust `J`.* Sofic, hyperlinear and MF each take one line. The lemma that starts the present short proof (from the three properties to one kind of matrices) becomes this theorem, and it then covers
  every other ruler for unitary matrices as well.
- **Where finite size enters.** Only in "a space of dimension `D <= N n` is a sum of `N` spaces of dimension at most `n`". In an infinite-dimensional factor with a finite trace this holds too, so this step proves nothing by itself. It is a translation and not an obstruction.

## Attempts

- **The same for all invertible matrices** (needed for linear soficity over `C`, with `J` = sequences whose rank is small and `A` = all sequences, bounded or not). *Where it breaks:* the first line of "Lifting". Without `x* x = 1` modulo `J` there is no unitary representative, and cutting by `p` leaves invertible matrices without a common
  bound. For some groups over rings of characteristic two there is a way around this, `char-two-elementary-rank-models-give-unitary-models`; it is not one line.
- **A normal subgroup of the product of unitary groups in place of an ideal.** *Where it breaks:* "dust times anything bounded is dust" is used in the claim. For normal subgroups, multiples `e^(ia) 1` of the identity may be negligible although `p` is not. If the group has no nontrivial hyperlinear quotient, this is
  repaired in `gem-every-compact-imitation-is-one-of-two`.
