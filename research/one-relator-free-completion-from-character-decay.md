---
rg: 2
id: one-relator-free-completion-from-character-decay
kind: route
title: Count homomorphisms to S_N; the standard character contributes a positive term of order N^(2-π(w)), and by hypothesis the others do not cancel it
target: one-relator-free-completion-implies-free
requires:
  - nonstandard-word-character-sums-bounded-below
---

Let `F` be free of rank `m`, `G = F/<<w>>` residually finite, with the finite quotients of `F_n`. Suppose that `G` is not free. So `w != 1` and `w` is not primitive.

**1. The word.** `G` has abelianization `Z^n`, so `n = m` or `n = m - 1`. If `n = m`, then `F -> G` induces a surjection from the completion of `F` to a group isomorphic to it. Finitely generated profinite groups are Hopfian, so it is an isomorphism, and `F -> G` is injective, a contradiction to `w != 1`. So `n = m - 1`, and as the abelianization of `G` is torsion-free, the image of `w` in `Z^m` is part of a basis.

By Jaikin-Zapirain (*The finite and solvable genus of finitely generated free and surface groups*, Theorem 1.1) `G` is residually-`p` for all primes `p`. It has the pro-`p` completion of `F_n`. So by Morales (https://arxiv.org/abs/2211.12390, Theorem A) all two-generator subgroups of `G` are free. By Louder and Wilton (Theorem 2.5.16 in the survey https://arxiv.org/abs/2501.18306: `G` is `k`-free if and only if `k < π(w)`), `r = π(w) >= 3`. As `w` is not primitive in `F`, `r <= m` is finite.

**2. The count.** For a finite group `M`, the number of `σ` in `M^m` with `w(σ) = 1` is `|Hom(G,M)| = |M|^n = |M|^{m-1}`. On the other hand, by the orthogonality relations it is `|M|^{m-1} Σ_χ χ(1) E_w[χ]`, the sum over all irreducible characters of `M`. The trivial character contributes `1`. So for `M = S_N`

`Σ_{χ != 1} χ(1) E_w[χ] = 0` for all `N`. (*)

**3. The standard character.** Its value is the number of fixed points minus one. By Puder and Parzanchevski (*Measure preserving words are primitive*, https://arxiv.org/abs/1202.3269, Theorem 1.8) the expected number of fixed points of `w(σ)` is `1 + c N^{1-r} + O(N^{-r})`, where `c >= 1` is the finite number of critical subgroups of `w`. So the standard character contributes `(N-1)(c N^{1-r} + O(N^{-r})) = c N^{2-r} + O(N^{1-r})` to (*). By hypothesis, along a sequence of `N` the other characters contribute at least `-o(N^{2-r})`. So the left side of (*) is positive for large `N` in this sequence. This contradiction proves that `G` is free. QED

**Remark.** The same count shows why `r = 2` is different. Baumslag's group `<a,b | u^{-1} a u = a^2, u = b^{-1} a b>` is not residually finite and has the finite quotients of `Z`. For it (*) holds and `r = 2`. So the characters other than the trivial and the standard one contribute `-c + o(1)` together, and the bound from below fails.
