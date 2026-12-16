---
rg: 2
id: polynomials-over-prime-fields-factor-in-poly-time
kind: claim
title: Polynomials over the field with p elements can be factored by a deterministic algorithm in time polynomial in the degree and log p (OpenAI)
---

**ESTABLISHED (literature import)** by `polynomials-over-prime-fields-factor-in-poly-time-citation`. The result is OpenAI's, not ours.

There is one deterministic algorithm which, given a prime `p` in binary and a nonzero polynomial `f` of degree `n` over the field with `p` elements by its list of coefficients, finds the irreducible
factors and their multiplicities in a number of bit operations polynomial in `(n+1) log p`. It uses no random choices and no unproved hypothesis.

**What it gives us.**

- Square roots modulo `p`, a quadratic nonresidue, eigenvalues of a matrix over a finite field of `p` elements, and with them normal forms of matrices: all of this is now deterministic in polynomial time.
- So the usual first step in studying a finite quotient of a matrix group, decomposing the module, no longer needs random choices over prime fields: by Friedl and Ronyai (1985) and Ronyai (1990) it reduces to factoring polynomials.

**What it does not say.** The exponent in the proof is enormous (`10^12`), so it is a statement of principle. The fast random methods remain the ones to use.

Source: OpenAI, *Deterministic Polynomial Factorization over Prime Fields*, 4 October 2026, https://github.com/openai/math/tree/main/preprints/Deterministic-Polynomial-Factorization-over-Prime-Fields-October-4-2026
