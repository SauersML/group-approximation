---
rg: 2
id: kahler-fourfold-minimal-model-programs-terminate
kind: claim
title: On globally Weil Q-factorial compact Kaehler fourfolds every ordinary minimal model program of a klt pair with rational boundary ends, with a nef model or a Mori fibre space, and every sequence of projective generalized log canonical flips with rational boundary and fixed rational nef part is finite (OpenAI)
---

**ESTABLISHED (literature import)** by `kahler-fourfold-minimal-model-programs-terminate-citation`. The result is OpenAI's, not ours.

A normal compact complex space `X` is *globally Weil Q-factorial* if every prime Weil divisor on `X` is Q-Cartier and some positive reflexive power of the canonical sheaf is a line bundle. A class of type `(1,1)` is *nef* if it lies in the closure of the Kähler cone, and *pseudo-effective* if it contains a closed positive current.

**Theorem.** Let `X` be a normal globally Weil Q-factorial compact Kähler fourfold with a canonical divisor `K_X`, and let `B` be an effective rational divisor such that `(X, B)` is klt. Consider any program of steps that starts with `(X, B)`, where each step is a projective divisorial contraction, or the flip of a projective small contraction, of an extremal ray, negative for the adjoint divisor, of the closed cone of positive currents of bidimension (1,1). A maximal
program of this kind is finite. All its models `(X_i, B_i)` are normal globally Weil Q-factorial compact Kähler klt pairs, and for the last one, `(X_n, B_n)`:

- if `K_X + B` is pseudo-effective, then `K_(X_n) + B_n` is nef; no log discrepancy decreases, and those of the contracted divisors increase;
- if not, there is a projective morphism with connected fibres of `X_n` onto a normal compact Kähler space of smaller dimension, of relative Picard number 1, for which `-(K_(X_n) + B_n)` is relatively ample.

**Theorem** (second paper). Let `X_0` be a normal irreducible globally Weil Q-factorial compact Kähler fourfold, `B_0` an effective rational divisor with coefficients at most 1, and `N` a Q-Cartier divisor with nef class on a normal compact Kähler space that is projective and bimeromorphic over `X_0`. Let `D_0 = K_(X_0) + B_0 + N_0`, with the trace `N_0` of `N`, be Q-Cartier and the pair generalized log canonical. Fix compatible canonical divisors on all models. For `X_i` let `B_i` be the strict transform of `B_0`, `N_i` the trace of `N`, and suppose that `D_i = K_(X_i) + B_i + N_i` is Q-Cartier. Then
every sequence of flips `X_0 --> X_1 --> ...` for the adjoint divisors `D_i` is finite, where all `X_i` are normal irreducible globally Weil Q-factorial compact Kähler fourfolds, `N` is kept fixed, and each flip consists of two projective small bimeromorphic morphisms with connected fibres `X_i -> Z_i <- X_(i+1)`, no isomorphisms, over a normal compact Kähler space `Z_i`, with `-D_i` ample over `Z_i` and `D_(i+1)` ample over `Z_i`.

**What it does not say.** The second theorem is about flips that are given; it does not say that they exist. No theorem here says that the nef model has sections: a further paper of the same repository, *Conditional good minimal models for compact Kähler fourfolds* (6 October 2026), gets good minimal models for globally strongly Q-factorial klt fourfolds with pseudo-effective adjoint. It states two further inputs as assumptions and refers for them to two papers of the same repository: orbifold Iitaka subadditivity (26 September 2026), and the theorem of `kahler-fourfold-abundance-after-nonvanishing`. The projective case for log canonical pairs is in another paper of the same repository, *Termination for projective log canonical fourfolds with rational boundary*
(24 September 2026).

Source: OpenAI, *Finite ordinary minimal model programs on compact Kähler fourfolds*, 6 October 2026, https://github.com/openai/math/tree/main/preprints/Finite-ordinary-minimal-model-programs-on-compact-Kahler-fourfolds-October-6-2026

Source: OpenAI, *Termination of generalized log canonical flips on compact Kähler fourfolds*, 7 October 2026, https://github.com/openai/math/tree/main/preprints/Termination-of-generalized-log-canonical-flips-on-compact-Kahler-fourfolds-October-7-2026

Source: OpenAI, *Termination of generalized-canonical flips on compact Kähler fourfolds*, 6 October 2026, https://github.com/openai/math/tree/main/preprints/Termination-of-generalized-canonical-flips-on-compact-Kahler-fourfolds-October-6-2026
