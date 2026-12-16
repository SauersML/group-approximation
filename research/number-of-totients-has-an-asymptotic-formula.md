---
rg: 2
id: number-of-totients-has-an-asymptotic-formula
kind: claim
title: "The number V(x) of values of Euler's function up to x has an explicit asymptotic formula, and V(cx)/V(x) tends to c for every fixed c > 0 (OpenAI)"
---
**ESTABLISHED (literature import)** by `number-of-totients-asymptotic-formula-via-openai`. The theorem is due to
OpenAI, [*An asymptotic formula for the number of totients*](https://github.com/openai/math/tree/main/preprints/An-asymptotic-formula-for-the-number-of-totients-September-25-2026), 25 September 2026.

**In plain words.** Euler's function `phi(n)` counts the numbers up to `n` that have no common factor with `n`. Many numbers are never a value of `phi`. How many values are there up to `x`? The size was known up to a bounded factor. Now it is known exactly to leading order. In particular there are, in the limit, twice as many values up to `2x` as up to `x`, which Erdos and Hall had asked.

**Statement.** Let `V(x)` be the number of different values `phi(n)`, `n >= 1`, that are at most `x`. Then

1. `V(cx)/V(x) -> c` for `x` to infinity, for every fixed real `c > 0`;
2. `V(x)` is asymptotically equal to `(x/log x) G(x) A(t(x))`. Here `G(x)` is the explicit factor by which Ford had determined `V(x)` up to bounded factors, `t(x)` in `[0, 1)` is the fractional part of an explicit expression in iterated logarithms of `x`, and `A` is a function on `[0, 1)` between two positive constants, defined as a uniform limit of explicit expressions in finitely many primes and integers (and one convergent series) that do not use `V`.

For a value `v` let `l(v)` be the smallest `n` with `phi(n) = v`. For fixed `k >= 1` the number of values `v <= x` with `k x < l(v) <= (k + 1) x` is of the same order as `V(x)` if some value `d` has `l(d) > k d`, and it is zero for all `x` if there is no such `d`. For `k = 1` and `k = 2` there is one.

**History, as told in the paper.** Pillai showed that the values have density zero. Erdos, Erdos and Hall, Pomerance, and Maier and Pomerance found the size more and more exactly, and Ford in 1998 up to a bounded factor. Ford also proved that `V(cx) - V(x)` is of order `V(x)` for each fixed `c > 1`. The proof here starts from Ford's description of the typical `n` with a given value `phi(n)`, and it uses a way of comparing such `n` that was developed by Maier and Pomerance and by Ford. The question on the smallest `n` is by Erdos.

**What it gives us.** It stands next to `some-totient-values-have-nearly-n-preimages`, which is about how often one value is taken. No page here depends on it yet.

**Not said.** It is not decided for which `k > 2` such a `d` exists, nor whether `l(d)/d` is unbounded. Whether `A` is continuous is left open.
