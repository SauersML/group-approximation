---
rg: 2
id: large-volume-stability-on-k-trivial-threefolds
kind: claim
title: On every smooth projective complex threefold with trivial canonical bundle the ordinary and the Todd-corrected large volume central charges come from Bridgeland stability conditions at every sufficiently large volume (OpenAI)
distinct_from:
  every-smooth-quintic-has-a-gepner-stability: that is about one symmetric central charge on quintic threefolds; this is about the large volume charges on all threefolds with trivial canonical bundle.
---

**ESTABLISHED (literature import)** by `large-volume-stability-on-k-trivial-threefolds-citation`. The result is OpenAI's, not ours.

Let `X` be a smooth connected projective complex threefold. For real divisor classes `B` and `H` with `H` ample and for `t > 0` put, for an object `E` of the bounded derived category of coherent sheaves, `ch^B(E) = exp(-B) ch(E)` and

- `Z(E) = - int exp(-i t H) ch^B(E)`, the ordinary charge,
- `Z'(E) = - int exp(-i t H) ch^B(E) (1 + c_2(X)/24)`; if the canonical bundle of `X` is trivial, the last factor is the square root of the Todd class.

**Theorem 1.** Suppose that the canonical bundle of `X` is trivial. Every pair `(B_0, H_0)` with `H_0` ample has a neighbourhood and a number `T > 0` such that for all `(B, H)` in the neighbourhood and all `t >= T` there are numerical Bridgeland
stability conditions with charge `Z` and with charge `Z'`. They have the support property on the whole numerical Grothendieck group, and all skyscraper sheaves of points are stable of phase one. For `Z` the heart is the usual one from two tilts.

**Theorem 2.** Let `X` be any smooth connected projective complex threefold, `H` an ample integral divisor and `B_0` a rational class. There are a rational number `k >= 0` and a number `R > 0`, depending only on `(X, H, B_0)`, with the following property. Let `a > 0`,
let `b` be real and `B = B_0 + bH`. On the first tilt of the category of coherent sheaves for `(H, B)` use the slope `(H ch_2^B(E) - (a^2/2) H^3 ch_0(E)) / (H^2 ch_1^B(E))`; the volume `t` of Theorem 1 corresponds to `a = t/sqrt(3)`.
Let `E` be semistable for this slope, of slope zero. Then `ch_3^B(E) <= (a^2/6 + k) H^2 ch_1^B(E)`, and for `a > R` this holds with `k = 0`.

**What it does not say.** Theorem 1 gives no value for `T`. In Theorem 2 the inequality with `k = 0` is not true for all threefolds and all `a`: there are counterexamples by Schmidt (2017) and by Martinez and Schmidt (2019). That such threefolds have stability conditions at all was known
before; new are the two prescribed charges.

Source: OpenAI, *Prescribed large-volume charges on threefolds with trivial canonical bundle*, 24 September 2026, https://github.com/openai/math/tree/main/preprints/Prescribed-large-volume-charges-on-threefolds-with-trivial-canonical-bundle-September-24-2026
