---
rg: 2
id: weak-chromatic-splitting-conjecture-is-false
kind: claim
title: The weak chromatic splitting conjecture fails for the completed sphere at height p for p >= 5 and at height p + 1 for p >= 7 (OpenAI)
---

**ESTABLISHED (literature import)** by `weak-chromatic-splitting-conjecture-is-false-citation`. The result is OpenAI's, not ours.

Fix a prime `p`. Let `X` be the derived `p`-completion of the sphere spectrum, `L_r` the localization at `K(0) v ... v K(r)`, where `K(i)` is Morava K-theory, and
`L_K(n)` the localization at `K(n)`. The weak chromatic splitting conjecture says that the canonical map

`L_(n-1) X -> L_(n-1) L_K(n) X`

has a left inverse up to homotopy, also with completions of other finite spectra in place of `X`.

1. **It is false for the sphere** at height `n = p` for every prime `p >= 5`, and at height `n = p + 1` for every prime `p >= 7`. An explicit class is
   lost: the power `beta_1^((p-1)^2)` of the first beta element has nonzero image on the left and zero image on the right.
2. **What holds at height three.** For every prime `p >= 5` the spectrum `L_2 L_K(3) X` has a filtration in eight steps with the layers that the splitting
   predicts: `L_2 X` in degrees 0 and -1, `L_1 X` in degrees -3 and -4, and the rational sphere `H Q_p` in degrees -5, -6, -8 and -9. The map from the first
   stage is the canonical map.

**What it gives us.**

- At height three, for `p >= 5`, the predicted layers are joined by a filtration, and by the second paper one of its attaching maps is not
  zero. By its abstract, another OpenAI paper, *Filtered chromatic splitting at generic primes* (25 September 2026), has such a filtration at
  every height `n` for `p > n + 1`. This does not reach the heights of part 1.
- *The strong form at height three.* For every prime `p >= 5` the overlap `L_2 L_K(3) X` is not equivalent to the sum of the layers in part 2, by a further paper of OpenAI; see `strong-chromatic-splitting-fails-at-height-three`.
- Whoever uses the splitting as a hypothesis at height `p` or `p + 1`, in the ranges of part 1, needs another argument.
- No page of ours uses it so far.

**What it does not say.** Part 1 says nothing for the primes 2 and 3 and nothing at other heights. In particular the case where `p` is large compared with the height
stays open for the weak form at heights three and more in these two papers.

Source: OpenAI, *Counterexamples to weak chromatic splitting: sphere kernels and descent exponents*, 27 September 2026, https://github.com/openai/math/tree/main/preprints/Counterexamples-to-weak-chromatic-splitting-sphere-kernels-and-descent-exponents-September-27-2026

Source: OpenAI, *The height-three chromatic overlap: an explicit filtration and its attachments*, 27 September 2026, https://github.com/openai/math/tree/main/preprints/The-height-three-chromatic-overlap-an-explicit-filtration-and-its-attachments-September-27-2026
