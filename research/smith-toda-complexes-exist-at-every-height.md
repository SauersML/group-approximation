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

**What it gives us.**

- All exponents are one. By Hopkins and Smith finite spectra that kill suitable higher powers of the generators exist at every height; there the exponents are chosen in the construction.
- *No prime `p >= 7` works for all heights.* Nave proved that `V((p+1)/2)` does not exist for these `p`. So a single prime for all `n` could only be 2, 3 or 5; the introductions of the
  two papers do not discuss these primes.
- No page of ours uses it so far.

**What it does not say.** The first paper gives no explicit bound for the prime and claims no multiplication on the spectrum. The second one needs no multiplication on `V(4)` either.

Source: OpenAI, *Finite Smith–Toda Complexes at Varying Primes*, 23 September 2026, https://github.com/openai/math/tree/main/preprints/Finite-Smith-Toda-Complexes-at-Varying-Primes-September-23-2026

Source: OpenAI, *A finite Smith–Toda complex V(4) at the prime 1009*, 23 September 2026, https://github.com/openai/math/tree/main/preprints/A-finite-Smith-Toda-complex-V4-at-the-prime-1009-September-23-2026
