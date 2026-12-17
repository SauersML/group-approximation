---
rg: 2
id: squaring-map-kills-marks-without-fd-representations
kind: claim
title: "If an endomorphism of the free group sends every relator to a product of commutators of relators, a mark that it keeps and that no finite-dimensional representation sees goes to 1 in every matrix model"
---

**Setting.** `F` is free on a finite set `S`, `R_0` is a finite subset of `F`, `R` its normal closure, `G = F/R`. A *squaring map* is an endomorphism `psi` of `F` with `psi(r)` in `[R,R]` for every `r` in `R_0`. For `U` in `U(n)^S` and a word `v` let `v(U)` be its value, and `d(U)` the maximum of `||r(U) - 1||` over `r` in `R_0`, in the operator norm.

**Theorem.** Let `psi` be a squaring map.
1. There is a constant `C`, depending only on `psi` and `R_0`, such that for all `n` and all `U` in `U(n)^S` the tuple `U' = (psi(s)(U))_s` satisfies `d(U') <= C d(U)^2`.
2. Let `w` in `F` not be 1 in `G`, with `psi(w)` in `f w f^-1 R` for some `f` in `F`. If every finite-dimensional unitary representation of `G` sends `w` to 1, then there is `C'` with `||w(U) - 1|| <= 2 C' d(U)` for all `n` and all `U` in `U(n)^S` with `d(U) <= 1/(2C)`. So `w` goes to 1 in every sequence of models, and `G` is not MF.

**The reason in words.** Commutators of matrices near 1 are much nearer to 1. So a rough model turns into a far better one of the same size, again and again, and in the limit into a true representation.

**Where finite size is used.** The size never changes and `U(n)` is compact, so there is a limit. The true representation at the end needn't be near the first model, so this isn't the argument "stable, but without representations".

**Average norm.** Part 1 fails there: a product of two matrices that are small on average can be as large as one of them.

**No group is known** that satisfies the hypotheses of part 2, see `some-squaring-map-keeps-an-fd-invisible-mark`.

**Status.** Proof in `squaring-map-kills-marks-without-fd-representations-proof`, by an AI agent; a second AI agent read it and found no error. No human expert has read it. We don't claim that the statement is new.
