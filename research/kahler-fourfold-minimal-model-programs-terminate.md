---
rg: 2
id: kahler-fourfold-minimal-model-programs-terminate
kind: claim
title: On globally Weil Q-factorial compact Kaehler fourfolds every ordinary minimal model program of a klt pair with rational boundary ends, with a nef model or a Mori fibre space (OpenAI)
distinct_from:
  kahler-fourfold-flips-terminate: that page says that every given sequence of generalized log canonical flips is finite; this one is about programs, with the existence of the steps and the two endings
---

**ESTABLISHED (literature import)** by `kahler-fourfold-minimal-model-programs-terminate-citation`. The result is OpenAI's, not ours.

A normal compact complex space `X` is *globally Weil Q-factorial* if every prime Weil divisor on `X` is Q-Cartier and some positive reflexive power of the canonical sheaf is a line bundle. A class of type `(1,1)` is *nef* if it lies in the closure of the Kähler cone, and *pseudo-effective* if it contains a closed positive current.

**Theorem.** Let `X` be a normal globally Weil Q-factorial compact Kähler fourfold with a canonical divisor `K_X`, and let `B` be an effective rational divisor such that `(X, B)` is klt. Consider any program of steps that starts with `(X, B)`, where each step is a projective divisorial contraction, or the flip of a projective small contraction, of an extremal ray, negative for the adjoint divisor, of the closed cone of positive currents of bidimension (1,1). A maximal
program of this kind is finite. All its models `(X_i, B_i)` are normal globally Weil Q-factorial compact Kähler klt pairs, and for the last one, `(X_n, B_n)`:

- if `K_X + B` is pseudo-effective, then `K_(X_n) + B_n` is nef; no log discrepancy decreases, and those of the contracted divisors increase;
- if not, there is a projective morphism with connected fibres of `X_n` onto a normal compact Kähler space of smaller dimension, of relative Picard number 1, for which `-(K_(X_n) + B_n)` is relatively ample.

If `X` is globally strongly Q-factorial, that is, if every coherent reflexive sheaf of rank one on all of `X` has an invertible positive reflexive power, then so is every `X_i`. The same holds without a chosen canonical divisor, if `K_X` is read as the canonical sheaf, some positive reflexive power of which is a line bundle.

**What it does not say.** The theorem does not say that the nef model has sections: a further paper of the same repository, *Conditional good minimal models for compact Kähler fourfolds* (6 October 2026), gets good minimal models for globally strongly Q-factorial klt fourfolds with pseudo-effective adjoint. It states two further inputs as assumptions and refers for them to two papers of the same repository: orbifold Iitaka subadditivity (26 September 2026), and the theorem of `kahler-fourfold-abundance-after-nonvanishing`. The projective case for log canonical pairs is on `fourfold-minimal-model-programs-terminate`.

Source: OpenAI, *Finite ordinary minimal model programs on compact Kähler fourfolds*, 6 October 2026, https://github.com/openai/math/tree/main/preprints/Finite-ordinary-minimal-model-programs-on-compact-Kahler-fourfolds-October-6-2026
