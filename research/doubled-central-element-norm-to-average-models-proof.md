---
rg: 2
id: doubled-central-element-norm-to-average-models-proof
kind: route
title: "Counting rows and columns of unitary matrices shows a good place to cut"
target: doubled-central-element-norm-to-average-models
requires: []
---

`||m||` is the operator norm of a `d x d` matrix `m`, `|m|_2^2 = trace(m* m)` the sum of the squares of its entries, and `|m| = |m|_2 / sqrt(d)` its average norm. The proof uses that a self-adjoint matrix has an orthonormal basis of eigenvectors, that the rows of `m` have length at most `||m||`, and that the rows and columns of a unitary matrix have length 1. Lemma 2 also uses the polar decomposition, `|ab| <= ||a|| |b|` and `|m| <= ||m||`.

## 1. Two lemmas

**Lemma 1 (counting).** Let `u` be unitary, `||E|| <= eps`, `w > 0`, `I` a set of rows and `K` a set of columns, with `|E_ab| >= w |u_ab|` for all `a in I`, `b not in K`. Then the squares `|u_ab|^2` with `a in I`, `b not in K` add up to at most `(eps/w)^2 #I`, and

    #I  <=  (eps/w)^2 #I + #K.

*Proof.* In each row, the squares of the entries of `E` add up to at most `eps^2`. This gives the first claim. All squares of entries of `u` in the rows `I` add up to `#I`, and those in the columns `K` to at most `#K`. QED

**Lemma 2 (the corner).** Let `F` be a finite set of elements of a group, `g^` unitary for `g in F`, with `||g^ h^ - (gh)^|| <= eps` if `g, h, gh in F`. Let `e` be a projection of rank `r >= 1` with `|e g^ (1-e)|_2^2 <= eta^2 r` for all `g in F`.
Then there are unitary `u_g` on the range of `e` with `|u_g - e g^ e| <= eta` and `|u_g u_h - u_gh| <= 4 eta + eps` in the average norm of `r x r` matrices.

*Proof.* As `g^` is unitary, `|e g^ (1-e)|_2^2 = r - |e g^ e|_2^2 = |(1-e) g^ e|_2^2`. Let `w_g = e g^ e`. Then `e - w_g* w_g = e g^* (1-e) g^ e` has trace at most `eta^2 r`. Write `w_g = u_g |w_g|` with `u_g` unitary. As `(1-s)^2 <= 1-s^2` for `0 <= s <= 1`, we get `|u_g - w_g| <= eta`.
And `w_g w_h - w_gh = -e g^ (1-e) h^ e + e (g^ h^ - (gh)^) e` has length at most `eta + eps`. Now `|u_g u_h - w_g w_h| <= 2 eta` and `|u_gh - w_gh| <= eta`. QED

## 2. Proof of the theorem

Fix a finite subset `F` of `G` with `c in F`. Let `eps -> 0` bound the errors of the finitely many products used below. Put `H = (c^ - 1)*(c^ - 1) = 2 - c^ - c^*` and `p(h) = h(4-h)`. For a complex number `v` of absolute value one, `|v^2-1|^2 = |v-1|^2 |v+1|^2 = p(|v-1|^2)`. So `p(H)` belongs to `(c^)^2` as `H` does to `c^`. The relation `t c = c^2 t`, and `g c = c g` for `g in F`, give

    || t^ H - p(H) t^ ||  <=  6 eps,        || H g^ - g^ H ||  <=  4 eps.

Write all matrices in an orthonormal basis of eigenvectors of `H`, with the eigenvalues `h_a in [0,4]`. Then these two matrices have the entries `(h_b - p(h_a)) t^_ab` and `(h_a - h_b) g^_ab`. Let `N(s)` be the number of all `a` with `h_a > s`.

*There is something to cut out.* Let `h = h_a` be the largest eigenvalue, and suppose `0 < h <= 1/4`. Then `p(h) - h_b >= p(h) - h = h(3-h) >= 2.5 h` for all `b`. By Lemma 1 for `t^`, with `I = {a}`, `K` empty and `w = 2.5 h`, we get `1 <= (6 eps / 2.5 h)^2`, that is, `h <= 2.4 eps`.
As `h = ||c^ - 1||^2` does not tend to 0, we have `h > 1/4` along a subsequence. We keep only these terms. So `N(1/4) >= 1`.

*The zone is not much larger than what lies beyond it.* Let `I` be the rows with `1/4 < h_a <= 3`, and `K` the columns with `h_b > 1/2`. For `a in I` we have `p(h_a) >= 15/16`, so `p(h_a) - h_b >= 7/16 > 2/5` for `b not in K`. By Lemma 1 for `t^`, once `6 eps <= 1/10`, `#I <= #I/16 + #K`, so `#I <= 2 #K`. The other rows with `h_a > 1/4` are in `K`. Hence

    N(1/4)  <=  3 N(1/2),        and so  N(1/2) >= 1.

*The place to cut.* Let `theta > 0`, and cut `[1/4,1/2]` into `m >= 2/theta` steps of the same length `w`. For one of these steps, `[alpha,beta]`, we have `N(alpha) <= (1+theta) N(beta)`. Otherwise `N(1/4) > (1+theta)^m N(1/2) >= (1 + m theta) N(1/2) >= 3 N(1/2)`.

*Little leaks out.* Let `S` be the set of all `a` with `h_a > beta`, and `K` the set with `h_a > alpha`. So `#S >= N(1/2) >= 1` and `#K - #S <= theta #S`. For `a in S` and `b not in K` we have `h_a - h_b >= w`. By Lemma 1 for `g^`, the squares of the entries of `g^` in the rows `S` and outside the columns `K` add up to at most `(4 eps/w)^2 #S`. Those in the columns `K` outside `S` add up to at most `#K - #S`. So the projection `e` onto the eigenvectors in `S` satisfies

    | e g^ (1-e) |_2^2  <=  ( (4 eps/w)^2 + theta ) rank(e).                                    (*)

*The end.* Let `eta > 0`. Take `theta = eta^2/2`. This fixes `m` and `w`, and at late terms `(4 eps/w)^2 <= eta^2/2`. Apply Lemma 2. The matrix `c^` commutes with `e`, so `u_c = c^ e`, and `|u_c - 1|^2` is the average of the `h_a` with `a in S`, so it is at least `1/4`. Let `F` grow and `eta` tend to 0 slowly along the sequence (and `u_g = 1` for `g` not in `F`). QED

**The corollary.** An MF group has a strict model in which `||g^ - 1||` does not tend to 0, for each `g != 1`. By the theorem `G'` has no such model for `g = c`.

**A finite part of the table is enough.** Suppose that `|c^ - 1| -> 0` in every average model of `G`. Then there are a finite subset `F_0` of `G` and `eta_0 > 0` such that unitary matrices with average errors at most `eta_0` on `F_0` have `|c^ - 1|^2 < 1/4`.
So the proof gives a finite subset `F_1` of `G'` and `eps_1 > 0` such that `||c^ - 1||^2 <= 2.4 eps` for all unitary matrices with operator-norm errors `eps <= eps_1` on `F_1`. One can take for `F_1` the set `F_0` with `c`, the products `c g` with `g in F_0`, and `t`, `c^2`, `t c`. So no group in which this finite part of the multiplication table occurs, with `c != 1`, is MF. For example, if `c != 1`, the subgroup of `G'` generated by `F_1` is not MF.

## 3. Without the letter t

There are a finite `F_0` containing `c`, and `eta` in `(0,1]`, such that unitary matrices with average errors at most `5 eta` on `F_0` have `|c^ - 1|^2 < delta^2/2`. Let `F` be the union of `F_0` and `c F_0`, and suppose that `||g^ h^ - (gh)^|| <= eps` whenever `g, h, gh in F`, and `||c^ - 1|| >= delta`. Let `H` and `N` be as before.
So `||H g^ - g^ H|| <= 4 eps` for `g in F_0`, and `N(3 delta^2/4) >= 1`. Let `theta = eta^2/2` and `w = 4 eps / sqrt(theta)`, and let `eps <= eps_0 = min(eta, delta^2 sqrt(theta)/16)`. So `w <= delta^2/4`, and we can cut `[delta^2/2, 3 delta^2/4]` into `m >= delta^2/(8w)` steps of the same length, at least `w`.

Suppose that `N(alpha) <= (1+theta) N(beta)` for one of these steps `[alpha,beta]`. As before, we get (*) for all `g in F_0`, and its right side is at most `2 theta rank(e) = eta^2 rank(e)`.
By Lemma 2 there are unitary matrices with average errors at most `4 eta + eps <= 5 eta` and `|u_c - 1|^2 >= beta > delta^2/2`, a contradiction. So `N` grows by a factor of more than `1 + theta >= 2^theta` in each of the `m` steps, and `d > 2^(theta m)`. Take `kappa = log(2) delta^2 theta^(3/2) / 32`. QED

*Credit.* The counting argument, in place of Weyl's inequality and an integral over the place to cut, is by the agent tt-smooth, who found it for the Lean proof.
