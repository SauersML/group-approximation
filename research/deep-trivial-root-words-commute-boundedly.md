---
rg: 2
id: deep-trivial-root-words-commute-boundedly
kind: claim
title: Over Z/M, a bounded word in elementary matrices with entries deep in the ideal (q) and with value 1 commutes with root elements by a number of Steinberg relations over (q) that does not depend on M
distinct_from:
  thom-sl-and-sp-over-z-flexibly-p-stable: that is a stability theorem for SL(d,Z); this is an algebraic lemma about Steinberg relations, which serves finite-index subgroups in place of the bounded-area lemma (Lemma 4.1) of the same preprint.
artifacts:
  - research/artifacts/ga-open/deep-root-words-check.py
---

**Notation.** Let `d >= 4`, let `R` be a commutative ring and `I` an ideal of `R`. The *Steinberg relators over `I`* are the following words in the free group on symbols `X_ij(t)`, `1 <= i != j <= d`, `t in I`:

- `X_ij(s) X_ij(t) X_ij(s+t)^(-1)`;
- `[X_ij(s), X_kl(t)]` for `j != k`, `i != l`;
- `[X_ij(s), X_jl(t)] X_il(st)^(-1)` for `i, j, l` distinct.

Here `[a,b] = a b a^(-1) b^(-1)`. All parameters lie in `I`; no relation with a parameter outside `I` is allowed. The *matrix value* of a word is its image under `X_ij(t) -> x_ij(t) = 1 + t E_ij`.

**Statement.** For all `d >= 4` and `L >= 0` there is a constant `C(d,L)` with the following property. Let `q, M >= 1` and `R = Z/M`. Let `w` be a word of length at most `L` in letters `X_ij(t)^(+-1)` with `t in q^(2(d-1)) R`, and suppose that its matrix value in `SL_d(R)` is 1. Then for all `k != l` and all `t in q^2 R` the word `[w, X_kl(t)]` is, in the free group on the `X_ij(t)` with `t in qR`, a product of at most `C(d,L)` conjugates of Steinberg relators over `qR` and their inverses.

The proof gives no explicit value for `C(d,L)`, because one part of it uses an ultraproduct.

**Why the depth.** For `q = 1` this is the known centrality of the kernel of `St_d(Z/M) -> SL_d(Z/M)`, made uniform in `M`. For `q > 1` the ring without identity `qR` has its own Steinberg group, whose kernel need not be central. The statement is about words from the deeper level `q^(2(d-1))` and root elements from level `q^2`.
