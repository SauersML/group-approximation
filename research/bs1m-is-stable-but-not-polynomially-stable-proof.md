---
rg: 2
id: bs1m-is-stable-but-not-polynomially-stable-proof
kind: route
title: The commutator of a and its conjugate by t^n has length 4n + 4 and surrounds about m^n cells
target: bs1m-is-stable-but-not-polynomially-stable
requires:
  - finite-models-see-area-in-amenable-groups
---

**Stability.** O. Becker, A. Lubotzky, A. Thom, *Stability and invariant random subgroups*, Duke Math. J. 168 (2019), arXiv:1801.08381, Theorem 1.2(ii): the groups `BS(1,n)`, `n in Z`, are stable in permutations. So `SR(d) -> 0`.

**The group.** `G = BS(1,m)` is solvable, hence amenable. Its presentation complex is aspherical: the relator is not a proper power (Lyndon); or directly, the universal cover is the product of a tree and a line. So `finite-models-see-area-in-amenable-groups` applies. In `G`, `t^l a t^-l = a^(m^l)` for `l >= 0`.

**The words.** Let `u_n = t^n a t^-n` and `w_n = u_n a u_n^-1 a^-1`. Then `w_n` has length `4n + 4`, and it is trivial in `G`, because `u_n = a^(m^n)` there.

**The filling chain.** Let `r = t a t^-1 a^-m`. In the free group, for `j >= 1`,

    t a^j t^-1 = (r a^m)^j = r . (a^m r a^-m) . (a^(2m) r a^(-2m)) ... (a^((j-1)m) r a^(-(j-1)m)) . a^(jm).

Apply this to `t^k a^j t^-k` for `k = n, n-1, ..., 1`, `j = m^(n-k)`, inside the conjugation by `t^(k-1)`. The result is `u_n = U a^(m^n)`, where `U` is a product of conjugates of `r`, one for each element of

    B = { t^l a^(mi) : 0 <= l <= n-1, 0 <= i < m^(n-1-l) } <= G.

The elements of `B` are different: `l` is the exponent sum of `t`, and `a` has infinite order. So `|B| = 1 + m + ... + m^(n-1) = (m^n - 1)/(m - 1)`. Now `w_n = U a^(m^n) a a^(-m^n) U^-1 a^-1 = U . (a U^-1 a^-1)`. So the filling chain of `w_n` is

    c = sum over b in B of (b,r)  -  sum over b in B of (ab,r).

**`B` and `aB` are disjoint.** Suppose `a t^l a^(mi) = t^k a^(mj)`. Then `k = l`, and `a = t^l a^(m(j-i)) t^-l = a^(m^(l+1) (j-i))`, so `m^(l+1)` divides `1`, a contradiction. So all coefficients of `c` are `1` or `-1`, and `|w_n|_p = 2 (m^n - 1)/(m - 1) =: A_n` for every prime `p`.

(So the area of `w_n` is exactly `A_n`: it is at most `A_n` by the product above, and at least `A_n` by consequence 1 of the theorem that we use.)

**The rate.** By consequence 2, for every `eta > 0` there are pairs of permutations for which `r` moves at most the fraction `1/A_n + eta`, and whose distance to all exact solutions is at least `0.3/(4n + 4)`. So `SR(2/A_n) >= 0.3/(4n+4)`. `SR` is monotone, and `A_n` grows like `m^n`. For `2/A_(n+1) <= d <= 2/A_n` we get `SR(d) >= SR(2/A_(n+1)) >= 0.3/(4n+8)`, and `n <= log(1/d)/log(m) + C`.
This proves the theorem. `1/log(1/d)` is larger than every power `C d^(1/D)` for small `d`, so `BS(1,m)` is not polynomially stable. In the language of testers: if the canonical tester for `r`, which picks `k` random points and checks the relation there, separates exact solutions from pairs at distance at least `eps`, then `k >= c' exp(c'/eps)`, because `r` holds at all but the fraction `2/A_n` of the points for some pairs at distance at least `0.3/(4n+4)`.

**With additional points.** Let `sigma` be such a pair on a set `V` of `n_0` points, `V <= V'`, and let `sigma'` be an exact solution on `V'`. Let `e n_0` be the number of pairs `(x,s)`, `x in V`, `s in {a,t}`, with `x.sigma(s) != x.sigma'(s)`. The path of `w_n` from `x in V` for `sigma` stays in `V`. If it uses only values at which the two agree, for inverse letters read backwards, it is the path for `sigma'` and closed. As
before, at most `(4n+4) e n_0` points have another path, so `e >= 0.3/(4n+4)`. The number of the added points does not matter.
