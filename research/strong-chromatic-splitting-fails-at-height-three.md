---
rg: 2
id: strong-chromatic-splitting-fails-at-height-three
kind: claim
title: "At height three the chromatic splitting of the sphere fails in its strong form, but for large primes the predicted pieces are right (OpenAI)"
distinct_from:
  weak-chromatic-splitting-conjecture-is-false: "that is about a left inverse of the canonical map at heights p and p + 1; this is about the predicted sum and about finite constructions."
---
**ESTABLISHED (literature import)** by `strong-chromatic-splitting-fails-via-openai`. The theorem is due to
OpenAI, [*A rational obstruction to strong chromatic splitting at height three*](https://github.com/openai/math/tree/main/preprints/A-rational-obstruction-to-strong-chromatic-splitting-at-height-three-September-25-2026), 25 September 2026.

Parts 2 and 3 are in OpenAI, [*Failure of finite assembly for a chromatic overlap at the prime three*](https://github.com/openai/math/tree/main/preprints/Failure-of-finite-assembly-for-a-chromatic-overlap-at-the-prime-three-September-25-2026), 25 September 2026, and in
OpenAI, [*Filtered chromatic splitting at generic primes*](https://github.com/openai/math/tree/main/preprints/Filtered-chromatic-splitting-at-generic-primes-September-25-2026), 25 September 2026.

**In plain words.** Stable homotopy theory is sorted into levels, called heights. To glue one level to the lower ones, one has to know a certain overlap. Hopkins conjectured that it is a plain sum
of known pieces. At height three this is false for every odd prime. For primes from five on the pieces there are the predicted ones, but they are glued and not just put side by side.

**Statement.** Fix a prime `p`. Let `S` be the `p`-completed sphere spectrum, `L_i` the localization at the Johnson--Wilson theory `E(i)`, and `L_K(n)` the one at Morava K-theory. The overlap at height
`n` is `L_(n-1) L_K(n) S`.
1. For every prime `p >= 5` the overlap at height three is not equivalent to the sum that the strong form predicts, that is, to the sum of `L_2 S` in degrees `0, -1`,
   of `L_1 S` in degrees `-3, -4`, and of `L_0 S` in degrees `-5, -6, -8, -9`. No condition on the maps is needed.
2. For `p = 3` the overlap at height three cannot even be built, as a module over `S`, from `L_0 S`, `L_1 S` and `L_2 S` by finitely many sums, shifts, cofibres and retracts.
3. For every `n >= 1` and every prime `p > n + 1` the overlap at height `n` has a filtration with `2^n` steps whose layers are the predicted pieces, and the first layer comes in by the
   canonical map.

**History, as told in the papers.** The conjecture is due to Hopkins and was written down by Hovey. At height two it is true for `p >= 5`, by the calculations of Shimomura and Yabe, and for `p = 3` by
Goerss, Henn and Mahowald. For `p = 2` Beaudry disproved the original form, and Beaudry, Goerss and Henn proved a corrected one. The rational homotopy groups of the
pieces are right at every height (Barthel, Schlank, Stapleton and Weinstein), so they do not see the failure in part 1. The overlap localized at `K(n-1)` was studied by Torii and by
Barthel, Mann, Ray, Schlank, Senger, Weinstein and Zhou: for `n >= 2` the first two predicted pieces split off there if `p - 1` does not divide `n - 1`. The first two papers cited here
start from this work.

**What it gives us.** No page here depends on it yet. The weak form (the canonical map has a left inverse) fails at other heights and primes, see `weak-chromatic-splitting-conjecture-is-false`.

**Not said.** Parts 1 to 3 do not decide the weak form at height three. They say nothing about `p = 2` at height three, and they do not decide the strong form above height three: a
filtration may or may not split. Part 2 is about `p = 3` at height three only. It also refutes the strong form there, because the predicted sum would be such a finite construction.
