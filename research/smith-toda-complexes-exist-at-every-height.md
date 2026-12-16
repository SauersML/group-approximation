---
rg: 2
id: smith-toda-complexes-exist-at-every-height
kind: claim
title: For every n there are a prime p and a finite p-local spectrum with Brown-Peterson homology BP_*/(p, v_1, ..., v_n) (OpenAI)
---

**ESTABLISHED (literature import)** by `smith-toda-complexes-exist-at-every-height-citation`. The result is OpenAI's, not ours.

Let `p` be a prime and `BP_* = Z_(p)[v_1, v_2, ...]` the coefficient ring of Brown--Peterson homology, with Hazewinkel's generators `v_i` of degree `2(p^i - 1)`. A *Smith--Toda complex* `V(n)` is a finite `p`-local spectrum `X`
with `BP_*X = BP_*/(p, v_1, ..., v_n)` as graded comodules over `BP_*BP`, with the canonical coaction on the quotient and the generator in degree zero.

**Theorem.** For every `n >= 0` there is a prime `p` at which a Smith--Toda complex `V(n)` exists.

**Theorem** (second paper). At `p = 1009` there is a Smith--Toda complex `V(4)`.

**Later, by another author.** Vigleik Angeltveit, *The Smith-Toda complex V(4) exists for p >= 11*, arXiv:2610.23215, 16 October 2026 (preprint), proves that `V(4)` exists at every prime `p >= 11`. The proof follows the strategy of the second paper and simplifies it in a few places. The preprint says that ChatGPT was used extensively as a research assistant and that the author checked the arguments independently. At `p = 7` there is no `V(4)`, by the theorem of Nave below, since `(7+1)/2 = 4`.

**What it gives us.**

- All exponents are one. By Hopkins and Smith finite spectra that kill suitable higher powers of the generators exist at every height; there the exponents are chosen in the construction.
- *No single prime works for all heights.* `V(1)` does not exist at `p = 2` and `V(2)` not at `p = 3` (Toda), `V(3)` not at `p = 5` (Ravenel), and `V((p+1)/2)` not at any `p >= 7` (Nave, <https://doi.org/10.4007/annals.2010.171.491>, and
  for the small primes the introduction of an earlier preprint of Nave, <https://arxiv.org/abs/math/9810178>).
- No page of ours uses it so far.

**What it does not say.** The first paper gives no explicit bound for the prime and claims no multiplication on the spectrum. The second one needs no multiplication on `V(4)` either.

Source: OpenAI, *Finite Smith–Toda Complexes at Varying Primes*, 23 September 2026, https://github.com/openai/math/tree/main/preprints/Finite-Smith-Toda-Complexes-at-Varying-Primes-September-23-2026

Source: OpenAI, *A finite Smith–Toda complex V(4) at the prime 1009*, 23 September 2026, https://github.com/openai/math/tree/main/preprints/A-finite-Smith-Toda-complex-V4-at-the-prime-1009-September-23-2026
