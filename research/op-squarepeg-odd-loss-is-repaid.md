---
rg: 2
id: op-squarepeg-odd-loss-is-repaid
kind: claim
title: A curve of finite length that loses an odd number of squares in the limit keeps two, one of even multiplicity, or one with crossed corners
---
**Setting.** `J` is a Liouville regular Jordan curve (`op-squarepeg-liouville-regular`), for example one of finite length. An inscribed square is *cyclic* if its corners appear along `J` in their order round
the square, in either sense, and *crossed* otherwise. Suppose that for some `e0 > 0` there is no cyclic square of size `<= e0`, and that the index of the wild set `B` of `J` is `i_J(B) = 1`
(`op-squarepeg-local-index-of-wild-set`): every sequence of tame approximations loses an odd number of cyclic squares in the limit.

**Statement.** At least one of the following holds.
1. `J` has a crossed square.
2. `J` has at least two cyclic squares.
3. `J` has exactly one cyclic square, and it is not transverse: its local mod 2 multiplicity as a zero of the map `F_J` of `op-squarepeg-mod2-count-lemma` is `0`.

In particular this holds for every Jordan curve that consists of the spiral tip of `op-squarepeg-spiral-loses-odd-count` in `|z| <= 1` and a polygon in `|z| >= 1` that closes it.

**Meaning.** Parity alone would allow such a curve to have no cyclic square. The second invariant, the action, does not see the loss. For an inscribed square with corners `c_0, c_1, c_2, c_3` in order round the square the *action* is the
area swept along `J` from `c_0` to `c_1` and from `c_2` to `c_3`, taken modulo the area enclosed by the curve; it is defined up to sign. Squares that shrink to a point along approximations of bounded length have actions tending to `0`
(J. E. Greene, A. Lobb, arXiv:2404.05179, proof of Lemma 5.1), so an odd number of them can leave at the level `0`. The square of Asano and Ike belongs to a level strictly between `0` and the enclosed area (arXiv:2412.21057v5, Lemma 4.9), so it stays. Parity then says that
it is not alone, unless it is degenerate or crossed.
