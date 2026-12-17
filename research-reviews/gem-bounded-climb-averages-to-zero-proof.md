VERDICT: correct
REVIEWER: gem-kite
PROVER: gem-moss

Reviewed: the statement, the proof and the section "Many groups carry such a height themselves" of `gem-bounded-climb-averages-to-zero`.

**The average is 0.** For fixed `j` the map `x -> x_(j-1)` is a bijection of `V`, so `c(u_j, x_(j-1))` has average `a(u_j)`. From
`c(s^-1, x) = -c(s, s^-1 x)` one gets `a(s^-1) = -a(s)`. As every `s` occurs as often as `s^-1`, the sum of the `a(u_j)` is 0. This is exact and
uses no bound on `h`.

**The bad share.** If `u_j = s`, step `j` is cut off only when `x_(j-1)` is one of the exceptional points of `s`. If `u_j = s^-1`, only when
`s^-1 x_(j-1)` is one. Both are a share at most `e` of the starting points `x`. With condition 2 this gives `(m + 1) e` in all. At the remaining points the
sum telescopes to `h(wx) - h(x) >= 1`. At the others it is at least `-mC`.

**The inequality.** With `B <= (m + 1) e` the true bad share, `0 >= (1 - B) - B mC`, so `B (1 + mC) >= 1`. This already gives the claim, and the
case distinction at the end of the proof is not needed. For the empty word (`m = 0`) condition 2 fails everywhere, so `e >= 1`, in agreement with the claim.

**The examples.** For `h(g) = g(0)` one has `h(sg) - h(g) = s(y) - y` with `y = g(0)`, which is bounded because `s` commutes with `x -> x + 1`.
The translation by `k` adds `k`. For a central extension by the integers of a surface group of genus at least 2, with Euler class not 0, a power of
the central generator is a product of commutators. That these extensions are residually finite is a known fact, which I did not prove again.

**Not covered.** The section "Attempts" is a discussion and not part of this verdict.
