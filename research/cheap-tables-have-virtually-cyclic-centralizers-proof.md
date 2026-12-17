---
rg: 2
id: cheap-tables-have-virtually-cyclic-centralizers-proof
kind: route
title: "Send a word to the chain it traces in the Cayley graph: commutators of relators vanish, and a path that is almost invariant under h stays close to the powers of h"
target: cheap-tables-have-virtually-cyclic-centralizers
requires: []
---

**The chain of a word.** The Cayley graph has the vertices `g` in `G` and an oriented edge `(g,s)` from `g` to `gs` for each `s` in `S`. `G` acts on it from the left, freely on vertices and on edges. For a word `u` let `c(u)` be the 1-chain with integer coefficients that the path of `u` from 1 traces. Then `c(uv) = c(u) + u c(v)`. So `c` is a homomorphism on `N`, and it is 0 on `[N,N]`. For a relator `r` and a word `g` we get `c(g r g^-1) = g c(r)`, with `l1`-norm at most `M`. Hence

    ||c(u)|| ≤ M a(u)      for u in N.                                   (1)

**Theorem 1.** Put `p = c(s_x)`, `k = c(s_h)` and `A = a([s_x, s_h])`. The path of `s_x s_h s_x^-1 s_h^-1` goes from 1 to `x`, from there to `xh = hx`, back to `h` along the translate of the first piece by `h`, and back to 1. So its chain is `p + xk - hp - k`, and by (1)

    ||(1-h)p|| ≤ AM + 2|s_h|.

Let `<h>` act on the edges. On an orbit where `p` is not `h`-invariant, the values of `(1-h)p` are integers with sum 0, not all 0, so their absolute values add up to at least 2. So there are at most `D = AM/2 + |s_h|` such orbits.

Now pass to the quotient graph by `<h>`. Let `q` be the order of `h`. The image of `p` has on each orbit the sum of the values of `p` on it. If `p` is `h`-invariant on the orbit, this sum is a multiple of `q` when `q` is finite, and 0 when `q` is infinite, since `p` is a finite chain. So the image of `p`, with coefficients modulo `q` (integers if `q` is infinite), is supported on at most `D` edges. As `h ≠ 1`, these coefficients are not the zero ring. The boundary of the image is `[x] - [1]`.

If `[x] = [1]`, then `x` is a power of `h`, and some `h^i x` is 1. If not, then on each connected component of the support the coefficients of the boundary add up to 0, so `[x]` and `[1]` lie in the same component. A path in it that joins them has at most `D` edges. It lifts to a path from 1 to some `h^i x`. QED

**Theorem 2.** Note that `a(uv) ≤ a(u) + a(v)`, `a(u^-1) = a(u)`, and `a(gug^-1) = a(u)` for every word `g`. Let `h ≠ 1` in `H`, and let `x` in `H` commute with `h`. The words `s(xh)` and `s(hx)` are the same. So

    s(x)s(h) (s(h)s(x))^-1 = [ s(x)s(h)s(xh)^-1 ] [ s(h)s(x)s(hx)^-1 ]^-1

has abelianized area at most `2C`. By Theorem 1 every such `x` lies in `<h>` times the ball of radius `CM + |s(h)|`. This ball is finite, and its radius does not depend on `x`. So `<h>` has finite index in the centralizer of `h` in `H`.

If `H` contained `Z × Z`, an element `h ≠ 1` of it would have a centralizer that contains `Z × Z`, in which `<h>` has infinite index. If `H` contained an infinite locally finite group, it would contain an infinite abelian group `B` in which all elements have finite order: every infinite locally finite group has an infinite abelian subgroup (P. Hall and C. R. Kulatilaka 1964; M. I. Kargapolov 1963). For `h ≠ 1` in `B` the group `<h>` is finite and the centralizer is infinite. QED

**Theorem 3.** Let `T(r)` be the probability that `a > r` for the law `m_1`.

*1. `T(r)` tends to 0.* Let `X, Y` be independent with law `m_1`. The events "`a(X) > 2r + C'` and `a(Y) ≤ C'`" and "`a(Y) > 2r + C'` and `a(X) ≤ C'`" are disjoint, and on both `a(XY) > 2r`. Couple with `Z` of law `m_1`. If `a(XY) > 2r`, then `a(Z) > r` or `a(XYZ^-1) > r`. So

    2p T(2r + C') ≤ T(r) + C/r.

`T` is monotone. Its limit `L` satisfies `2pL ≤ L`, and `2p > 1`. So `L = 0`.

*2. A typical word.* Let `h` be in `H`, and let `X, X'` with law `m_h` and `Y` with law `m_(h^-1)` be independent. By step 1 and the coupling with `m_1` there is a constant `C''`, the same for all `h`, such that `a(XY) ≤ C''` with probability at least 0.9. The same holds for `X'Y`. As `X X'^-1 = (XY)(X'Y)^-1`, we have `a(X X'^-1) ≤ 2C''` with probability at least 0.8. So there is a fixed word `w(h)` for `h` with `a(X w(h)^-1) ≤ 2C''` with probability at least 0.8.

*3. Fixed words.* Take `X, Y, Z` as in the assumption for `g, h`. With probability at least `1 - 3 · 0.2 - 0.1 > 0` all three are within `2C''` of `w(g), w(h), w(gh)` in this sense, and `a(XYZ^-1) ≤ 10C`. One such triple is enough: write `X = αw(g)`, `Y = βw(h)`, `Z = γw(gh)` with `α, β, γ` in `N`. Then `a(w(g)w(h)w(gh)^-1) ≤ 6C'' + 10C`. QED
