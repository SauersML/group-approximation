---
rg: 2
id: kahler-fourfold-flips-terminate
kind: claim
title: "Every sequence of flips of a generalized log canonical pair with rational data on compact Kähler fourfolds is finite, if the flips are projective and all spaces are globally Weil Q-factorial (OpenAI)"
distinct_from:
  kahler-fourfold-minimal-model-programs-terminate: "That page is about programs, with the existence of the steps and the two endings. This one says that every given sequence of flips is finite."
---

**ESTABLISHED (literature import)** by `kahler-fourfold-flips-terminate-citation`. The result is OpenAI's, not ours.

A normal compact complex space is called globally Weil `Q`-factorial here if every prime Weil divisor on the whole space has a Cartier multiple and some positive reflexive power of the canonical sheaf is a line bundle.

**Data.** Let `X_0` be a normal irreducible compact Kähler fourfold that is globally Weil `Q`-factorial. Let `B_0` be a rational Weil divisor with finitely many components and coefficients in `[0, 1]`. Let `M` be given by a `Q`-Cartier divisor on a normal compact Kähler space over `X_0`, projective and bimeromorphic, whose class lies in the closure of the Kähler cone; write `M_X` for its trace on a model `X`. Fix compatible canonical divisors `K` on all models. Suppose that `K + B_0 + M` on `X_0` is `Q`-Cartier and that the generalized pair is log canonical.

**Flips.** Consider bimeromorphic maps `X_0 - -> X_1 - -> X_2 - -> ...` between normal irreducible globally Weil `Q`-factorial compact Kähler fourfolds. Let `B_i` be the strict transform of `B_0`, and suppose that `D_i = K + B_i + M` on `X_i` is `Q`-Cartier. Every step is to be given by maps `X_i -> Z_i <- X_(i+1)` to a normal compact Kähler space that are projective, bimeromorphic with connected fibres, contract no divisor and are not isomorphisms, such that `-D_i` is ample over `Z_i` and `D_(i+1)` is ample over `Z_i`.

**Theorem.** Every such sequence is finite.

The case of coefficients less than 1, positive log discrepancies, and log discrepancies at least 1 for exceptional divisors is also in a paper of its own, the second source below.

**What it does not say.** The existence of flips is not claimed. The divisors are rational, and the spaces have dimension four.

Source: OpenAI, *Termination of generalized log canonical flips on compact Kähler fourfolds*, 7 October 2026, https://github.com/openai/math/tree/main/preprints/Termination-of-generalized-log-canonical-flips-on-compact-Kahler-fourfolds-October-7-2026

Source: OpenAI, *Termination of generalized-canonical flips on compact Kähler fourfolds*, 6 October 2026, https://github.com/openai/math/tree/main/preprints/Termination-of-generalized-canonical-flips-on-compact-Kahler-fourfolds-October-6-2026
