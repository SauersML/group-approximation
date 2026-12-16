---
rg: 2
id: strict-binary-automata-with-large-memory-exist-proof
kind: route
title: Conjugate a one-sided inverse by a square-zero unit with large support in a free product with Z
target: strict-binary-automata-with-large-memory-exist
requires:
  - direct-finiteness-fails-in-every-positive-char
---
Take `p = 2`. The premise gives a finitely presented torsion-free hyperbolic `G` and `a, b` in `F_2[G]` with `ab = 1`, `ba != 1`.
Put `e = ba`. Then `e^2 = e`, `ae = a`, `eb = b`, `e != 0` and `1 - e != 0`.

**The group.** Let `Gamma = G * <t>` with `t` of infinite order. A free product of two finitely presented torsion-free
hyperbolic groups has the same three properties.

**The new pair.** Let `x = t + t^2 + ... + t^N` and `n = (1 - e) x e` in `F_2[Gamma]`. Then `n^2 = 0`, because `e(1 - e) = 0`.
So `1 + n` is a unit with `(1 + n)^2 = 1`. Put

    a' = (1 + n) a,    b' = b (1 + n).

Then `a' b' = (1 + n) ab (1 + n) = 1` and `b' a' = b (1 + n)^2 a = ba != 1`.

**The support of `b'`.** Put `c = b(1 - e)`. Then `ac = 1 - e != 0`, so `c != 0`. We have `b' = b + c x e`, with `b`, `c`, `e`
in `F_2[G]`. In the free product the elements `g t^i h` with `g, h` in `G` and `i != 0` are pairwise different for different
triples `(g, i, h)`, and none lies in `G`. So nothing cancels, and

    |supp b'| = |supp b| + N |supp c| |supp e| > N.

**The automaton.** For `d` in `F_2[Gamma]` put `(T_d y)(g) = sum_h d(h) y(gh)` on `{0,1}^Gamma`. Then `T_c T_d = T_(cd)`, and
`T_d` determines `d`. So `T_(a') T_(b') = 1`, and `T_(b')` is injective. If it were surjective, `T_(b') T_(a')` would be the
identity and `b' a' = 1`, which is false.

**Its memory.** Let `M` be a memory set of `T_(b')` and suppose that `s` in `supp b'` is not in `M`. Let `y` be the indicator
function of `s`. It agrees with `0` on `M`, but `(T_(b') y)(1) = b'(s) = 1` and `(T_(b') 0)(1) = 0`. This is a contradiction.
So `M` contains `supp b'` and has more than `N` elements.
