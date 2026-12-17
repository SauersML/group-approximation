---
rg: 2
id: gem-one-definition-and-the-usual-five
kind: claim
title: For a countable group, "each element other than 1 is seen by some imitation" is the same as the usual definition of sofic, hyperlinear, MF, linear sofic and weakly sofic
distinct_from:
  gem-five-imitations-are-one-sentence: "That finds the weakest property behind all five, subgroups of quotients of products of compact groups. This keeps the five apart and shows that one short definition gives exactly the usual five."
---
**Status.** Complete proof below, not yet read by a second reader. The steps are standard; we claim no novelty. It is written down so that a text can use the short definition with a clear conscience.

## The one definition
A *length* on a group `K` is a function `L: K -> [0, infinity)` with `L(1) = 0`, `L(u^-1) = L(u) = L(v u v^-1)`, `L(uv) <= L(u) + L(v)`, and `L(u) > 0` for `u` not `1`. Then `L(u v^-1)` is a distance that multiplication does not change, and every such distance arises in this way.

A *kind* is a class of groups with lengths. An *imitation* of `G` of this kind is a sequence of maps `f_n: G -> K_n`, with `(K_n, L_n)` of this kind, such that `L_n(f_n(g) f_n(h) f_n(gh)^-1) -> 0` for all `g, h` in `G`. It *loses* `c` if `L_n(f_n(c)) -> 0`; otherwise it *sees* `c`.

**Definition.** `G` has the property that belongs to the kind if each `c` in `G` other than `1` is seen by some imitation of this kind.

| property | `K` | `L(u)` |
|---|---|---|
| sofic | permutations of `N` cards | share of the cards that `u` moves |
| hyperlinear | unitary `d x d` matrices | `\|u-1\|`, with `\|m\|^2 = Tr(m* m)/d` |
| MF | unitary `d x d` matrices | operator norm of `u-1` |
| linear sofic over a field `F` | invertible `d x d` matrices over `F` | `rank(u-1)/d` |
| weakly sofic | any finite group | any length |

## Statement
Let `G` be countable, and fix one of the five kinds. The following are equivalent.
1. Each `c` other than `1` is seen by some imitation of this kind.
2. There are one imitation of this kind and numbers `D(c) > 0` such that for each `c` other than `1` we have `L_n(f_n(c)) >= D(c)` for all large `n`.
3. `G` has the property in the usual sense:
   - *sofic, hyperlinear* (Pestov, Bull. Symbolic Logic 14 (2008), Definitions 3.1 and 3.2) and *linear sofic* (Arzhantseva and Paunescu, Trans. AMS 369 (2017), Definition 4.1, for the complex numbers): `G` is isomorphic to a subgroup of an ultraproduct
     of groups `K_i` of this kind, divided by the elements whose length tends to `0` along the ultrafilter;
   - *MF* (Carrion, Dadarlat and Eckhardt, J. Funct. Anal. 265 (2013), Definition 2.7): `G` embeds in the unitary group of `prod_k M_(d_k)(C) / sum_k M_(d_k)(C)` for some increasing sequence `d_k`, where the sum consists of the sequences whose operator norm tends to `0`;
   - *weakly sofic* (Glebsky and Rivera, J. Algebra 320 (2008)): there is `a > 0` such that for all finite `P` in `G` and all `e > 0` there are a finite group `H` with a length `L` and a map `f: P -> H` with `f(1) = 1`,
     `L(f(g) f(h) f(gh)^-1) < e` if `g, h, gh` are in `P`, and `L(f(g)) > a` for `g` in `P` other than `1`.

*For a proof that some group does NOT have a property only 3 => 1 is needed, and this is the easy direction.*

## Proof
**Side by side.** For `(K, L)` and `(K', L')` of one kind there are `(K'', L'')` of this kind and a homomorphism `K x K' -> K''`, `(u,u') -> u + u'`, with

    max(L(u), L'(u')) / 2  <=  L''(u + u')  <=  max(L(u), L'(u')).

- Permutations of `N` and of `N'` cards: `N'` copies of the first pack and `N` copies of the second. The share of moved cards is the mean of the two shares.
- Matrices of sizes `d` and `d'`: in the same way `d'` blocks `u` and `d` blocks `u'`. Then `L''^2` is the mean of the two squares (average), `L''` is the mean (rank), or `L''` is the larger one (operator norm; here one block of each is enough).
- Finite groups: `K x K'` with the larger of the two lengths.

**1 => 2.** Let `g_1 = 1, g_2, g_3, ...` be the elements of `G`. For `i >= 2` take an imitation that sees `g_i`, and keep only terms at which `g_i` has length at least some `D_i > 0`. For each `n` and each `i` with `2 <= i <= n` choose a term of the `i`-th imitation at which the products
of any two of `g_1, ..., g_n` are right up to `1/n`. Call the map of this term `h_i` and put `f_n = h_2 + (h_3 + (... + h_n))`. By the upper bound these products are right up to `1/n` for `f_n`. By the lower bound, used at most `i` times, `L_n(f_n(g_i)) >= 2^-i D_i`, a number that does not depend on `n`.

**2 => 3.** *Ultraproducts.* Take an ultrafilter on the natural numbers that contains no finite set. The map that sends `g` to the class of `(f_n(g))` is a homomorphism, and by 2 it sends no `c` other than `1` to `1`.
*MF.* Repeating blocks changes no operator norm, so we may assume that the sizes `d_n` increase. The class of `(f_n(g))` is unitary, `g -> class` is a homomorphism, and it is injective by 2.
*Weakly sofic.* Let `a = 1`, and let `P` and `e` be given; we may assume that `1` is in `P`. Let `D` be the smallest of the `D(c)`, `c` in `P` other than `1` (`D = 1` if there is none). Take a late term at which `L_n(f_n(c)) >= D` for these `c` and the products of elements of `P` are right up to `q < e D/4`. From `1 * 1 = 1` we get `L_n(f_n(1)) <= q`. Put
`f = f_n` except `f(1) = 1`. All products in `P` are right up to `2q`, and those with a factor `1` exactly. The length `(2/D) L_n` does it: errors at most `4q/D < e`, lengths at least `2 > a`. (Glebsky and Rivera do not ask for normalized distances.)

**3 => 1.** *Ultraproducts.* Let `f_i(g)` represent the image of `g`. Fix `c` other than `1`; then `L_i(f_i(c))` tends to some `D > 0` along the ultrafilter (`D` is finite, since the four lengths in question are at most `2`). For each `n` the set of all `i` at which the products of any two of `g_1, ..., g_n` are right up to `1/n`
and `L_i(f_i(c)) >= D/2` is in the ultrafilter, so it is not empty. Choose such an `i` for every `n`.
*MF.* Let `(a_k)` be a bounded sequence of matrices that represents the image of `g`. As the class is unitary, `a_k* a_k -> 1` in norm. So for late `k` the matrix `u_k = a_k (a_k* a_k)^(-1/2)` is unitary, and `u_k - a_k -> 0`. Put `f_k(g) = u_k`, and `1` for the early `k`. This is an imitation, and it sees each `c` other than `1`, as `f_k(c) - 1` does not tend to `0`.
*Weakly sofic.* Use `P = {g_1, ..., g_n}`, `e = 1/n`, and send all other elements to `1`. QED

## Fixed distances
Some texts ask for more: the distance from `1` should be at least a fixed number. This also follows from 2.
- *Sofic, distance at least `1 - e`.* Let `P` be finite and `D` the smallest `D(c)` for `c` in `P` other than `1`. Let a permutation `u` act on rows of `m` cards, one card after the other. It fixes the share `(1 - L(u))^m` of all rows. Take `m` with `(1-D)^m < e`, then a late term. Errors grow at most by the factor `m`.
- *Hyperlinear, distance at least `sqrt 2 - e`.* Write `tr = Tr/d`. If `|u-1| >= D`, then `Re tr(u) <= 1 - D^2/2`. So the matrix `v` with the blocks `u` and `1` has `|tr v|^2 = |1 + tr u|^2/4 <= 1 - D^2/4`. Its `m`-th tensor power `w` has `|tr w| <= (1 - D^2/4)^(m/2)`, and
  `|w-1|^2 = 2 - 2 Re tr(w)` is near `2` for large `m`. Errors grow at most by the factor `m`.
- *Linear sofic, distance at least `1/4 - e`*: Arzhantseva and Paunescu, Proposition 5.13. We only cite this.

For two different elements `g, h` the distance between `f_n(g)` and `f_n(h)` differs from `L_n(f_n(g h^-1))` by at most an error that tends to `0`, since `f_n(g h^-1) f_n(h)` is near `f_n(g)`. So "distance from `1`" and "distance from each other" say the same.

## Checked against the sources
The definitions of Pestov, of Carrion, Dadarlat and Eckhardt, of Arzhantseva and Paunescu, and of Glebsky and Rivera were compared on 17 December 2026 with the HTML versions of the arXiv texts, from short quotations and a summary. The numbers of definitions are those of the arXiv texts and may differ in print.
