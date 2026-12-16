---
rg: 2
id: central-quotients-preserve-hyperlinearity-citation
kind: route
title: Thom's lemma on twisted group von Neumann algebras over a central subgroup, applied to the trivial character
target: central-quotients-preserve-hyperlinearity
requires: []
---

**By citation.** Checked 2026-12-15. Andreas Thom, *Examples of hyperlinear groups without factorization property*, Groups
Geom. Dyn. 4 (2010), 195--208, https://ems.press/content/serial-article-files/29543. Numbers below are those of the
published version; in https://arxiv.org/abs/0810.2180 they are Lemma 3.3 and Remark 3.4.

> **Lemma 3.4.** Let `G` be a group and let `C` be a central subgroup. The group `G` is hyperlinear if and only if the
> twisted group von Neumann algebra `L_{beta o alpha}[G/C]` embeds into `R^omega` for every character `beta` of `C`.

Here `alpha` is the 2-cocycle on `G/C` with values in `C` that classifies the extension. For the trivial character `beta = 1`
the twisted algebra is `L(G/C)`, so if `G` is hyperlinear then `L(G/C)` embeds into `R^omega` and `G/C` is hyperlinear. The
paper says so directly:

> **Remark 3.5.** The proof yields that every quotient of a hyperlinear group by a central subgroup is again hyperlinear.

**The idea of the lemma.** `L(G)` is the direct integral of the algebras `L_{beta o alpha}[G/C]` over the compact dual group of
`C` with Haar measure. If `L(G)` embeds into `R^omega`, almost every fibre does, so a dense set of `beta` does. The set of such
`beta` is closed: if `beta_n -> beta` pointwise, the cocycles `beta_n o alpha` converge to `beta o alpha`, so `[g] -> ([g])_n` is a
trace-preserving embedding of `L_{beta o alpha}[G/C]` into the ultraproduct of the `L_{beta_n o alpha}[G/C]`. So it contains
`beta = 1`.
