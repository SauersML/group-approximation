---
rg: 2
id: a-stronger-ising-bond-can-lower-the-mixing-distance-proof
kind: route
title: "All 16 starting states of the four-vertex path are run in exact fractions and all 120 pairs are compared"
target: a-stronger-ising-bond-can-lower-the-mixing-distance
requires: []
---

With `x = e^{2J}` on each bond, a vertex becomes `+` with probability `r/(1+r)`, where `r` is the product of `x` over neighbours that are `+` and of `1/x` over neighbours that are `-`. For rational `x` all transition probabilities are rational, so `dbar(t)` is a rational number and two such numbers can be compared without rounding. The program below does this for all pairs of starting states. It needs about a second and prints `True` for each listed time.

```python
from fractions import Fraction as F

def dbar(x20, x01, x13, T):
    nb = {0: [(2, x20), (1, x01)], 1: [(0, x01), (3, x13)], 2: [(0, x20)], 3: [(1, x13)]}
    def plus(s, v):
        r = F(1)
        for w, x in nb[v]:
            r = r * x if s >> w & 1 else r / x
        return r / (1 + r)
    p = [[plus(s, v) for v in range(4)] for s in range(16)]
    def step(d):
        e = [F(0)] * 16
        for s in range(16):
            for v in range(4):
                e[s | 1 << v] += d[s] / 4 * p[s][v]
                e[s & ~(1 << v)] += d[s] / 4 * (1 - p[s][v])
        return e
    rows = [[F(int(i == s)) for i in range(16)] for s in range(16)]
    out = [F(1)]
    for t in range(T):
        rows = [step(r) for r in rows]
        out.append(max(sum(abs(a - b) for a, b in zip(rows[i], rows[j])) / 2
                       for i in range(16) for j in range(i)))
    return out

weak, strong = dbar(F(3000), F(10), F(150), 40), dbar(F(3000), F(200), F(150), 40)
for t in (6, 7, 8, 9, 10, 12, 15, 20, 30, 40):
    print(t, strong[t] < weak[t], float(weak[t]), float(strong[t]))
```

**One time with one pair.** For `t = 6` a single pair is enough. In units of `10^-6`, `1 - dbar` for the pair "all plus", "all minus" is 379.58 with the weak bond and 381.06 with the strong one. With the strong bond every start that is neither "all plus" nor "all minus" is at "all minus" at time 6 with probability at least 0.0037 (exact computation), and by symmetry also at "all plus". So the laws of every other pair overlap by more than 381.06 units, and `dbar(6)` is the distance of this one pair. With the weak bond `dbar(6)` is at least the distance of this pair, which is larger. (The second reader pointed this out.)

From `t = 2` on the largest distance is the one between the starts "all plus" and "all minus", for both strengths and at all times that we looked at. ∎
