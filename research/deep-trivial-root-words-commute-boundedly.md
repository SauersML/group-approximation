---
rg: 2
id: deep-trivial-root-words-commute-boundedly
kind: claim
title: Over Z/M, and over every commutative ring in which the ideals (q^m) become constant, a bounded word in elementary matrices with entries deep in (q) and with value 1 commutes with root elements by a number of Steinberg relations over (q) that does not depend on the ring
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

**Statement.** For all `d >= 4` and `L >= 0` there is a constant `C(d,L)` with the following property. Let `R` be a commutative ring with identity and `q` an element of `R` such that `q^m R = q^(m+1) R` for some `m >= 1`. Let `w` be a word of length at most `L` in letters `X_ij(t)^(+-1)` with `t in q^(2(d-1)) R`, and suppose that its matrix value in `SL_d(R)` is 1. Then for all `k != l` and all `t in q^2 R` the word `[w, X_kl(t)]` is, in the free group on the `X_ij(t)` with `t in qR`, a product of at most `C(d,L)` conjugates of Steinberg relators over `qR` and their inverses.

The proof gives no explicit value for `C(d,L)`, because one part of it uses an ultraproduct.

**Examples.** The condition holds for every element `q` of a finite commutative ring, so for `R = Z/M`, and for `R = O/MO`, with `M >= 1`, where `O` is the ring of integers of a number field. The constant depends on `d` and `L` only.

**Why the depth.** If `q` is a unit, this is the known centrality of the kernel of `St_d(R) -> SL_d(R)`, made uniform in `R`. If `q` is not a unit, the ring without identity `qR` has its own Steinberg group, whose kernel need not be central. The statement is about words from the deeper level `q^(2(d-1))` and root elements from level `q^2`.
