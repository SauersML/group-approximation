---
rg: 2
id: near-inclusions-without-small-unitaries
kind: claim
title: A von Neumann algebra can be nearly contained in another one while every unitary that moves it inside stays away from 1 (OpenAI)
distinct_from:
  close-separable-cstar-algebras-not-conjugate: that is about two C*-algebras close to each other, with no conjugating unitary at all; this is one-sided, for von Neumann algebras, and unitaries exist but are never small.
---

**ESTABLISHED (literature import)** by `near-inclusions-without-small-unitaries-citation`. The result is OpenAI's, not ours.

For von Neumann algebras `M, N` on `H` with the same identity let `gamma(M,N)` be the supremum over the unit ball of `M` of the distance to `N`.
There are a number `eps_0 > 0`, separable Hilbert spaces `H_n` and von Neumann algebras `M_n, N_n` on `H_n` with common identity such that
`gamma(M_n, N_n) -> 0`, but for all large `n` every unitary `u` on `H_n` with `u M_n u*` contained in `N_n` has `||u - 1|| >= eps_0`.
Such unitaries exist.

**What it gives us.**

- The step "nearly contained, so contained after a small rotation" fails in general. It holds if the smaller algebra is amenable
  (Christensen, 1980), so finite-dimensional algebras and hyperfinite ones are safe, and we may go on using it there.
- The obstruction is an old friend of finite models: Voiculescu's clock and shift matrices, two `n x n` unitaries that almost commute in
  operator norm and are far from every commuting pair. The paper puts them, through the free group on countably many letters, into von
  Neumann algebras. A failure of stability in finite dimensions becomes a failure of rigidity in infinite ones.

**What it does not say.** It is not a counterexample to the two-sided Kadison--Kastler conjecture. No near inclusion of `N_n` in `M_n` is claimed.

Source: OpenAI, *Near Inclusions of von Neumann Algebras Without Small Spatial Embeddings*, 5 October 2026, https://github.com/openai/math/tree/main/preprints/Near-Inclusions-of-von-Neumann-Algebras-Without-Small-Spatial-Embeddings-October-5-2026
