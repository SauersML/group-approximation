---
rg: 2
id: at-most-three-mutually-unbiased-bases-in-dim-six
kind: claim
title: "In dimension six there are at most three mutually unbiased bases (OpenAI, computer-assisted)"
---
**ESTABLISHED (literature import)** by `at-most-three-mubs-in-dimension-six-via-openai`. The theorem is due to
OpenAI, [*The maximum number of mutually unbiased bases in dimension six*](https://github.com/openai/math/tree/main/preprints/The-maximum-number-of-mutually-unbiased-bases-in-dimension-six-September-24-2026), 24 September 2026.

**In plain words.** Two ways of measuring a quantum system are unbiased if knowing the result of one says nothing about the
result of the other. In dimension two, three, four or five one can find one more such measurement than the dimension. In
dimension six there are only three.

**Statement (computer-assisted).** No four orthonormal bases of `C^6` are pairwise mutually unbiased, that is, satisfy
`|<x, y>|^2 = 1/6` for all `x`, `y` from different bases. Since three exist, the maximum is three. This is Zauner's conjecture for
dimension six. The upper bound rests on a large computation in floating-point arithmetic with certified error bounds; the paper
states the theorem under explicit conditions on the arithmetic and the compiler.

**What it gives us.** Two maximal abelian `*`-subalgebras of `M_6(C)` are orthogonal, in the sense of
`mub-sum-idempotents-have-uniform-cp-distance`, exactly if their bases are mutually unbiased. So `M_6(C)` has at most three
pairwise orthogonal maximal abelian `*`-subalgebras, while `M_n(C)` has `n + 1` of them whenever `n` is a prime power. Their
Corollary 1.3 says the same for Cartan subalgebras of `sl_6(C)` that are orthogonal for the Killing form and all closed under
the same adjoint.

**A weaker bound without these conditions (2026-12-16).** OpenAI, [*Exact Fourier certificates for complex Hadamard matrices of order six*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Exact-Fourier-certificates-for-complex-Hadamard-matrices-of-order-six-September-24-2026/Exact-Fourier-certificates-for-complex-Hadamard-matrices-of-order-six-September-24-2026.pdf),
24 September 2026, Theorem 1.2, excludes seven such bases by an exact certificate that a program checks, with integer and rational arithmetic only. By a theorem of Weiner that the paper cites, six would extend to seven, so there are at most five.

**Not said.** Nothing about other dimensions that are not prime powers.
