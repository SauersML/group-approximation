---
rg: 2
id: gem-finite-subgroup-tables-cost-log-relators
kind: claim
title: However its elements are written as words, the multiplication table of a finite subgroup F of a finitely presented group costs on average at least about log |F| relators per entry
distinct_from:
  fixed-mark-forbids-uniform-clifford-table-area: that is for extraspecial groups whose central element is one fixed word for all sizes, and says that the largest cost is not bounded; this has no marked element, is for every finite subgroup, already holds for the average cost, and gives an explicit lower bound.
  finite-mark-centralizer-commutator-area-is-proper: that bounds the cost of commuting with one fixed element of finite order; this bounds the cost of a whole multiplication table and fixes no element.
  gem-recurrence-certificates-cost-linear-area: that is about commuting with the copies of one word under the powers of a generator; this is about finite subgroups.
---

**Status.** Complete proof below. A second AI agent has read it line by line and found it correct (`research-reviews/`, same id). No human expert has read it, and it
is not in Lean. The review did not check the quotation of Gowers and Hatami in the next section, which the proof does not use.

## The idea it closes

Almost-homomorphisms on a finite group `F` with one small error for all pairs are near true ones, with a bound that does not depend on `F` (Gowers and
Hatami, for matrices with the average norm). So here is a tempting plan. Take a finitely presented group with larger and larger finite subgroups `F_k`.
Write the elements of `F_k` as words so cleverly that each entry `xy = z` of the multiplication table follows from a bounded number of relators. Then in
every finite imitation the errors on `F_k` are small for all `k` at once, although the words get longer and longer. For large `k` the group `F_k` does not
fit into the matrices, and the imitation breaks. The theorem says that no group has this property.

## Statement

Let `G = <X | R>` with `X` and `R` finite, let `M` be the largest length of a relator, and let `b(r)` be the number of elements of `G` at distance at most `r`
from `1` in the Cayley graph. Let `F` be a finite subgroup of `G`. For each `x in F` choose any word `s(x)` that represents it. Let `A` be the average, over all
pairs `x, y in F`, of the least number of conjugates of relators and their inverses whose product is `s(x) s(y) s(xy)^-1` in the free group. Put
`D = max(1, A M)`. Then

    |F| <= 16 D^2 b(2D).

As `b(r) <= (2|X|+1)^r`, this gives `log |F| <= 2D log(2|X|+1) + 2 log(4D)`. So `A` grows at least like `log |F|`, with a constant that depends only on `|X|` and `M`.

**Corollary.** If finite subgroups `F_k` of one finitely presented group have `|F_k| -> infinity`, then for every choice of words the average cost of an entry
of their tables tends to infinity.

## Proof

*Chains.* A 1-chain is a real function with finite support on the edges `g -> gx` (`g in G`, `x in X`) of the Cayley graph, a 0-chain is one on the vertices. `|.|`
is the sum of the absolute values. `d` is the boundary: the edge `g -> gx` goes to `gx - g`. So `|d c| <= 2|c|`, and the values of `d c` add up to `0`. `G` acts from the
left. For a word `u` let `[u]` be the chain of the path that starts at `1` and reads `u`; edges walked backwards count `-1`. It does not change if `u` is reduced, it has whole
values, `[uv] = [u] + u[v]`, and `d[u] = u - 1`. If `r = 1` in `G`, then `[g r^(+-1) g^-1] = +- g[r]`. So a product of `a` conjugates of relators and their
inverses has `|[u]| <= aM`.

**1. Average.** Let `c_x = [s(x)]` and `z = (1/|F|) sum_(y in F) c_y`. For `u = s(x)s(y)s(xy)^-1` we have `[u] = c_x + x c_y - c_(xy)`. The average over `y` is
`e_x := c_x + xz - z`. Hence the average of `|e_x|` over `x in F` is at most `AM <= D`. Moreover `d z = m - 1`, where `m` has the value `1/|F|` on `F` and `0` elsewhere.

**2. `z` is a whole chain plus an `F`-invariant chain plus an error of size at most `D`.** `F` acts freely on the edges. Take an orbit, an edge `e` in it, and
`f(h) = z(he)` for `h in F`. Since `c_x` has whole values, `z - xz = c_x - e_x` shows that the distance from `f(h) - f(x^-1 h)` to the nearest whole number is at most
`|e_x(he)|`. Add this up over `x`, `h` and all orbits: the sum of `dist(f(h) - f(h'), Z)` over all orbits and all pairs `h, h'` is at most `D|F|`. In each orbit choose
the `h'` for which the sum over `h` is smallest, and let `kappa` be the number `f(h')` (on orbits where `z` is `0` this is `0`). Then the sum of `dist(f(h) - kappa, Z)` over all
orbits and all `h` is at most `D`. So `z = a + k + n`, where `a` has whole values, `k` is constant on `F`-orbits, `|n| <= D`, and all three have finite support.

**3. Boundaries.** `d n = w - u` with `w = m - d k`, which is constant on `F`-orbits, and `u = 1 + d a`, which has whole values. The values of `w` add up to `1`, and those of
`u` too. Let `q(v)` be a whole number nearest to `w(v)`, chosen constant on `F`-orbits and `0` where `w` is `0`, and `t = w - q`. As `u` has whole values, `|t(v)| <= |w(v) - u(v)|` at every
vertex. So `|t| <= |d n| <= 2D`, and `u' := u - q` has `|u'| <= |u - w| + |t| <= 4D`. The values of `q` add up to a multiple `j|F|` of `|F|`, as `F` acts freely on the vertices. So those of
`t` add up to `1 - j|F|`, and `|1 - j|F|| <= 2D`. If `|F| <= 2D + 1`, the theorem holds, since `D >= 1`. Otherwise `j = 0`. So we have

    d n = t - u',   the values of t add up to 1, those of u' too,   |t(v)| <= 2D/|F| for every v,

the last because `t` is constant on orbits of `|F|` vertices and `|t| <= 2D`.

**4. A thin mist cannot come from few points at a small price.** Let `T` be the set where `u'` is not `0`. It is not empty, and since `u'` has whole values it has at most `4D` elements. Let
`p(v) = min(2D, distance from v to T)`. Along an edge `p` changes by at most `1`, so `sum_v p(v) (d n)(v) <= |n| <= D`. On the other hand `p = 0` on `T`, so this sum is

    sum_v p(v) t(v) = 2D - sum_v (2D - p(v)) t(v) >= 2D - 2D * 4D b(2D) * 2D/|F|,

because `2D - p` lies between `0` and `2D` and is `0` outside a set of at most `4D b(2D)` vertices. So `D <= 16 D^3 b(2D)/|F|`, which is the claim. QED

## Attempts

- **What is dead.** Uniform errors on larger and larger finite subgroups, obtained by counting relators and adding up lengths with the triangle inequality. This is
  independent of the group, of the words, and of the ruler. Averages over the table do not help. Self-similar groups do not help.
- **What is not touched.** Reasons for small errors that are not a count of relators: Pythagoras for many commuting copies (`gem-copies-are-free`), spectral gaps, bounded
  width in finite groups. Each of these uses a special ruler or that the imitation is finite.
- **Not decided here.** The same question for infinite subgroups. Free subgroups have tables of cost `0`, so some condition on the subgroup is needed.
