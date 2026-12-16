VERDICT: correct
REVIEWER: ga-cite-exist-ref-11
PROVER: ga-cite-exist

I tried to break the statement and the proof line by line, before I opened any source. I found no error in the argument and no gap. After a first round the author changed four places; I read the whole text again and this review is about the text as it is now. One word in Section 4 is still wrong for one family of groups. It does not affect (1) or anything after it; see the first note at the end.

## What I checked, section by section

**The lengths.** Lifts in `SL_N(K)` differ by scalars, so `min rk(g^ - lambda)` does not depend on the lift. `lambda = 0` gives rank `N`, which is never less than the other values, so this is the same as the definition of
Nikolov, Schneider and Thom (minimum of `rk(1 - g^)` over all lifts). Both functions are invariant length functions on a group with trivial centre: `(gh)^S` lies in `g^S h^S`, and
`gh - lambda mu = (g - lambda)h + lambda(h - mu)`. So null sequences form a normal subgroup.

**Section 1, embeddings.**
- `A_n` in `SL_n(F_2)`: the centre of `SL_n(F_2)` is trivial. Fine.
- Classical groups: `Sp`, `SU` and `Omega` have determinant 1. The natural module is absolutely irreducible in all cases where `X/Z(X)` is nonabelian simple, so by Schur `Z(X)` is exactly the set of scalars in `X`, and `X/Z(X)` embeds in
  `PSL_n(K)`. For `SU_n(q)` the field is `F_(q^2)`, as the text says.
- Orthogonal groups of odd dimension in characteristic two have a degenerate polar form. The proof avoids them through the isomorphism with `Sp_(n-1)(q)`. That is right and it is needed.
- Exceptional groups: the simple group acts nontrivially, so faithfully, on the adjoint module of the untwisted group over a finite extension field, of dimension at most 248. This also covers the twisted groups.
- The Tits group and the sporadic groups: the regular module over `F_2` is enough. There are finitely many, so the dimension is bounded.
- The text now says that the derived groups of `Sp_4(2)`, `G_2(2)` and `^2G_2(3)` are isomorphic to groups already listed. That is right: they are `A_6`, `PSU_3(3)` and `PSL_2(8)`. With the Tits group, which is listed, this is every case where the group of Lie type is not perfect but its derived group is nonabelian simple.
- A group with two descriptions (for example `PSL_2(7)` and `PSL_3(2)`) gets one chosen `theta_S`. All such coincidences have bounded dimension, except the odd orthogonal and symplectic one in characteristic two, which is settled by the convention.

**Section 2, bounded dimension.** I opened the TeX source of arXiv:1102.3037 and counted the numbering: Proposition 1.24 is "If `C` is a proper subgroup of `S` then `|S:C| >= |S|^(eps(r))` where `eps(r) > 0` depends only on `r = rank(S)`". There
`S` is nonabelian simple, the rank is the untwisted Lie rank, `n` for `Alt(n)` and `0` for sporadic groups. The version for "rank at most `r`" is the minimum over the finitely many ranks `0, ..., r`. Bounded dimension bounds this rank in every type.
The authors derive it from Babai, Cameron and Palfy. It also follows, up to finitely many groups for each rank, from the Landazuri--Seitz bound that they quote as Proposition 1.22: a proper subgroup of index `m` gives a nontrivial
representation of degree at most `m - 1`, so `m` is at least about `q^r / 2`, while `|S|` is at most a fixed power of `q` for fixed `r`. For the finitely many alternating and sporadic groups the text now says that some `e` works because a proper subgroup has index at least 2. This is right: take the minimum of `log 2/log|S|`. The centralizer of `g != 1` is proper because the centre is trivial. Fine.

**Section 3, alternating groups.** `rk(g - 1) = n - z` in every characteristic, because the fixed space of a permutation module has the number of orbits as its dimension. `t/2 <= n - z <= t`, `C(n,t) t! = n!/(n-t)! <= n^t`,
`prod a_m! <= z! <= n^z`, `z <= n - t/2` and `log n! >= n log n - n` all hold. The text now uses `log m <= m/2`, which is true for all `m >= 2` because `(log m)/m` is at most `0.37`. So `sum a_m log m <= t/2`, and the class in `S_n` has at least `exp(n log n - n - z log n - t/2)`, hence at least
`exp((t/2) log n - n - t/2)`, elements. The new exponent is right. It grows with `t` once `log n > 1`, so `t >= eps n` gives at least `(eps n/2)(log n - 1) - n - log 2` against `log|A_n| <= n log n`, with limit `eps/2`. The class in `A_n` is all or half of the class in `S_n`. The limits follow.

**Section 4, orders and small rank.** I recomputed all exponents in (1): `n^2 - 1` for `SL`; `(n^2 + n)/2` for `Sp`; `(n^2 - n)/2` for `Omega` in even and in odd dimension; `(n^2 - 1)/2` in base `Q = q^2` for `SU`. The error is bounded uniformly in `q`, also for
`q = 2` and `3`: a product of factors `1 +- q^(-i)`, `i >= 1`, in which no factor occurs more than twice, lies between the squares of `prod (1 - 2^(-i)) > 0.28` and `prod (1 + 2^(-i)) < 2.4`, and a factor at most 4 is `Q^(O(1))` as `Q >= 2`. `|Z(X)| <= Q` holds in each case (`q + 1 <= q^2` for `SU`; `2 <= q` for odd `q`).
The count `Q * Q^(2nr)` is right, different elements of a class have different lifts, and conjugation does not change `r`.

**Section 5, small class.**
- `k` is the maximum over `p` of the number of cyclic summands of the `p`-primary part, which is `dim ker p(h)/deg p`. So `k <= max(n - r, n/2) = n - s`. This is right when `s` is a half-integer.
- A minimal generating set is linearly independent over `K`. A map that commutes with `h` is fixed by its values on it. This gives `Q^(nk)` for `SL`.
- Isometries: the functionals `B(., w_i)`, `i <= j`, are independent because `B` is nondegenerate and the `w_i` are independent. For a sesquilinear form the coefficients are only twisted by the field automorphism, so independence is
  not affected, and each condition is `K`-linear in the chosen variable. The solution set is an affine space of dimension `n - j` over `K`, so `Q^(n-j)` choices with `Q = q^2` for `SU`. The equations `B(w, w)` are not used, which only loses.
- `f(k) = nk - k(k-1)/2` has derivative `n - k + 1/2`, so it increases on `[0, n + 1/2]`. `f(n - s) = (n - s)(n + s + 1)/2 = (n^2 + n - s^2 - s)/2` holds for real `s`.
- The smallest order among the three form types is that of `Omega`; the difference is `(s^2 + s)/2 - n - O(1)`. Right.
- Passing to `S`: two elements of the class of `h` with the same image differ by an element of `Z(X)`, so a factor of at most `Q`.
- Limits: `ns/n^2` gives `min(eps, 1/2)`, and `(s^2/2)/(n^2/2)` gives its square. Right.

**Ultrafilters.** For every ultrafilter, principal ones included, either some set `{i : N_i <= N}` is in `U` or `N_i -> infinity` along `U`. A principal ultrafilter always falls under Section 2, and there the statement is that `g_i = 1` at the one index.

**Item 2.** Null sequences go to null sequences, and only null sequences do. So the product map induces an injective homomorphism of the quotients. **Item 3.** For `S = PSL_n(q)` given as matrices the proof uses the type `SL` with the identity. Fine.

## Tests by computer

- *Orders.* For `n <= 60` and `q` in `{2, 3, 4, 5, 7, 8, 9, 16, 25}` the difference between `log_Q |X|` and the exponent in (1) stays between `-1.8` and `0.6` in all types.
- *Alternating groups.* All inequalities of Section 3 hold for all 14397 even cycle types with `5 <= n <= 30`. I ran this with the stronger bound `t/e` of the first version in place of `t/2`, so it covers the present text.
- *Classical groups, by brute force over all conjugacy classes.* `SL_2(q)` for `q = 2, 3, 4, 5, 9`; `SL_3(2)`, `SL_3(3)`, `SL_4(2)`; `Sp_4(2)`; `SU_3(2)`, `SU_3(3)`; `Omega_3(3)`, `Omega_3(5)`; `O_4^+(2)`, `O_4^-(2)` and their derived
  groups; the derived groups of the two groups `O_4(3)`. For every class I computed `r`, the least number `k` of generators (by enumerating spans, not by the formula), the order of the centralizer and the size of the class modulo the centre. The bounds `k <= n - s`, `Q^(nk)` and
  `Q^(f(k))` for the centralizer, `Q^(f(n - s))`, the fibre bound `|Z(X)|`, and `|g^S| <= Q^(2nr + 1)` held in every case, also for odd `n` with half-integer `s`.
- *The function `f`.* The formula for `f(n - s)` and the monotonicity hold for all `n < 40` and all half-integers `s`.

These groups are small, so the tests check the inequalities and not the limits.

## Notes on the present text

1. **Still open, wording only.** Section 4 says that the order formulas are a power of `q` times a product of *distinct* factors `1 +- q^(-i)`. This is false for `Omega_n^+(q)` when 4 divides `n`: there the factor `1 - q^(-n/2)` occurs twice. For example the order of the isometry group in dimension 8 has the factor
   `(q^4 - 1)^2`. The word came from the first version of this review, so the slip is mine. Replace "distinct factors `1 +- q^(-i)`" by "factors `1 +- q^(-i)`, each occurring at most twice". The products still lie between two positive absolute constants, so (1) is true as it stands. My numerical check of (1) used the
   exact orders, with the repeated factor.
2. Settled: the three derived groups are named in Section 1, and the letter `e` now has one meaning.
3. The claim says that Nikolov, Schneider and Thom assert Lipschitz equivalence and that this is not proved here. That is accurate: the lower bound for `Sp`, `SU`, `Omega` is quadratic in `r/n`.

## Sources opened

arXiv:1102.3037 (TeX source, Subsection "Facts about simple groups"); arXiv:1703.06092v2 (TeX source and PDF, Sections 2 and 4) for the definitions and for the sketch that this lemma replaces.

## Weakest point

Section 2. It is the only place that rests on a published theorem beyond the classification and the group orders, and the source states that theorem as "essentially a special case" of a theorem of Babai, Cameron and Palfy, which I did not open. The second derivation above makes me confident in it.
