---
rg: 2
id: some-squaring-map-keeps-an-fd-invisible-mark
kind: claim
title: "Some finitely presented group rewrites its relators as commutators of relators and keeps an element that no finite-dimensional representation sees"
---

**Statement.** There are a free group `F` of finite rank, a finite subset `R_0` with normal closure `R`, an endomorphism `psi` of `F` with `psi(r)` in `[R,R]` for all `r` in `R_0`, and a word `w` outside `R` with `psi(w)` in `f w f^-1 R` for some `f`, such that every finite-dimensional unitary representation of `F/R` sends `w` to 1.

**Status.** Open, and probably false. By `squaring-map-forces-homological-dimension-one` an example would give a finitely generated group of homological dimension 1 that isn't free. That would answer an open question attributed to Bieri, and it would contradict `strong-atiyah-torsion-free` by a theorem of Kropholler, Linnell and Lück (arXiv:math/0401312, quoted from summaries). So a proof of that conjecture refutes this claim.

**Why it matters.** With an example, `squaring-map-kills-marks-without-fd-representations` gives a group that isn't MF, for a reason that uses no property (T), no compression and no copies.

## Attempts
- *A mark of finite order.* Impossible: `F/[R,R]` is torsion-free (`free-abelianized-cover-is-torsion-free`), and the induced endomorphism of `F/R` factors through it, so it kills every element of finite order.
- *Keep some relators exact, over a virtually free base, and lift the identity.* Impossible: `split-abelianized-kernel-gives-virtually-free`.
