---
rg: 2
id: squaring-map-forces-homological-dimension-one
kind: claim
title: "A group whose relators can be rewritten as commutators of relators has a finitely generated quotient of homological dimension at most one that keeps the mark"
---

**Setting.** As in `squaring-map-kills-marks-without-fd-representations`: `F` is free on a finite set, `R` is the normal closure of a finite set `R_0`, `G = F/R`, and `psi` is an endomorphism of `F` with `psi(r)` in `[R,R]` for every `r` in `R_0`. Then `psi(R)` lies in `[R,R]`, and `psi` induces an endomorphism `phi` of `G`. Let `w` in `F` not be 1 in `G`, with `psi(w)` in `f w f^-1 R` for some `f`.

**Theorem.** Let `H` be the quotient of `G` by the union of the kernels of `phi^k`, `k >= 1`.
1. `H` is finitely generated, `w` isn't 1 in `H`, and `H` has homological dimension at most 1.
2. If every finite-dimensional unitary representation of `G` sends `w` to 1, then `H` isn't free.

**What it means.** Whether a finitely generated group of homological dimension 1 must be free is an open question that is attributed to Bieri. Kropholler, Linnell and Lück ("Groups of small homological dimension and the Atiyah conjecture", arXiv:math/0401312) show that a group of homological dimension at most 1 that satisfies the Atiyah conjecture is locally free. (Quoted from summaries and excerpts of the paper; which coefficients the conjecture needs has not been checked.) So in case 2 the group `H`, which is torsion-free, would violate the Atiyah conjecture, see `strong-atiyah-torsion-free`.

**Example.** For `G = Z x Z` the map `phi` acts on `H_2(G) = Z` by its determinant, and step 1 of the proof shows that this is 0. So the image of `phi` is cyclic.

**Status.** Proof in `squaring-map-forces-homological-dimension-one-proof`, by an AI agent; a second AI agent read it and found no error. No human expert has read it. Nobody has searched the literature for the statement, and we don't claim that it is new.
