---
rg: 2
id: halving-lines-are-fewer-by-a-power
kind: claim
title: "A set of n points in the plane, n even and no three on a line, has at most C n^(4/3 - c) halving lines, for fixed C and c > 0 (OpenAI)"
---
**ESTABLISHED (literature import)** by `halving-lines-are-fewer-by-a-power-via-openai`. The theorem is due to
OpenAI, [*A power saving for planar halving lines*](https://github.com/openai/math/tree/main/preprints/A-power-saving-for-planar-halving-lines-September-25-2026), 25 September 2026.

**In plain words.** Take finitely many points in the plane, no three of them on a line, and draw all lines through two of the points that have equally many of the other points on both sides. How many such lines can there be? For almost thirty years the best upper bound was, up to a constant factor, the power `4/3` of the number of points. Now a smaller power is known to be enough.

**Statement.** There are constants `c > 0` and `C` such that for all large even `n` and every set of `n` points in the plane without three points on a line, the number of pairs of points whose line has exactly `(n - 2)/2` other points on each side is at most `C n^(4/3 - c)`.

More generally there are such constants with: for `1 <= k <= n/2`, every set of `n >= 2` points without three on a line has at most `C n (k + 1)^(1/3 - c)` subsets of `k` points that can be cut off by a line.

**History, as told in the paper.** Lovasz, and Erdos, Lovasz, Simmons and Straus, had the exponent `3/2`; Pach, Steiger and Szemeredi improved this a little. The exponent `4/3` and the bound `n (k + 1)^(1/3)` are by Dey. The best lower bound is `n exp(a sqrt(log n))`, by Toth, with a better constant by Nivasch. Alonso, Lopez and Rodrigo improved a lower-order term of the upper bound.

**What it gives us.** No page here depends on it yet.

**Not said.** The proof gives no value for `c`. The paper claims no such saving for line segments or for pseudolines (curves that cross each other like lines). The lower bound is far below any power of `n` larger than one, so the true order is not known.
