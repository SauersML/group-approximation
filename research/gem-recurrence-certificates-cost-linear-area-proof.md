---
rg: 2
id: gem-recurrence-certificates-cost-linear-area-proof
kind: route
title: Take the Fox derivative of the commutator for the letter t and count 4i terms that cannot cancel
target: gem-recurrence-certificates-cost-linear-area
requires: []
---
Notation as in the statement of `gem-recurrence-certificates-cost-linear-area`.

Let `D` be the Fox derivative with respect to the letter `t`, with values in `Z[G]`: `D(uv) = D(u) + u D(v)`, `D(t) = 1`, and `D` of every other
letter is `0`. Let `|.|_1` be the sum of the absolute values of the coefficients. Then `|D(u)|_1 <= |u|` for every word `u`.

1. *Upper bound.* If `r = 1` in `G`, then `D(g r^(+-1) g^-1) = +- g D(r)`. So `|D([e, t^i s t^-i])|_1 <= A M`.
2. *The same element computed directly.* Put `y = t^i s t^-i`. As `ey = ye` in `G`,

       D([e,y]) = (1-y) D(e) + (e-1) D(y),      D(y) = (1-y)(1 + t + ... + t^(i-1)) + t^i D(s).

   So `Q := (e-1)(1-y)(1 + t + ... + t^(i-1))` satisfies `|Q|_1 <= A M + 2|e| + 2|s|`.
3. *Nothing cancels in `Q`.* We have `(e-1)(1-y) = -1 + e + y - ey`. So `Q` is a sum of `4i` group elements with signs: `-t^p`, `+e t^p`, `+y t^p`,
   `-ey t^p` for `0 <= p < i`. If two of them with opposite signs are equal, then `e` is a power of `t` (first with second, or third with fourth,
   using `ey = ye`), or `y` is a power of `t` (first with third, or second with fourth), and then `s = t^-i y t^i` is one, too.
   - If `e` is a power of `t`, conjugate `[e,y] = 1` by `t^-i`: `[e,s] = 1`.
   - If `s` is a power of `t`, then `y = s`, and `[e,s] = 1`.
   Otherwise nothing cancels, and `|Q|_1 = 4i`. QED

(The powers `t^p` need not be different. If `t` has finite order, equal elements in `Q` still carry equal signs and add up.)
