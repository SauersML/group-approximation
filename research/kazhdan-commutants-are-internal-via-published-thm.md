---
rg: 2
id: kazhdan-commutants-are-internal-via-published-thm
kind: route
title: Import Theorem B of Alekseev--Liu--Thom and use that property (T) gives the spectral gap
target: kazhdan-commutants-are-internal
requires: []
---

**By citation.** Checked 2026-12-15 in arXiv:2609.37761v2 (26 October 2026), https://arxiv.org/abs/2609.37761: Vadim Alekseev, Jihao Liu, Andreas Thom,
*Spectral gap, internality of relative commutants, and non-hyperlinear groups*. Preprint, not refereed.

Let `M = prod_omega (M_(d_n)(C), tr)`. A unitary tuple `(u_1..u_h)` in `M` has spectral gap `kappa in (0,1)` if

```text
(1/(4h)) sum_j |[u_j, x]|_2^2 >= kappa |x - E_C(x)|_2^2      for all x in M,                       (1.1)
```

where `C = {u_1..u_h}' cap M` and `E_C` is the trace-preserving conditional expectation onto `C`.

> **Theorem B.** Let `u_1, ..., u_h in U(M)` be a unitary tuple with spectral gap in the ultraproduct. Then the relative commutant
> `C = {u_1..u_h}' cap M` is internal: `C = [A_n]_omega` for some subalgebras `A_n` of `M_(d_n)`.

Here internal means: of the form `[A_n]_omega` for unital *-subalgebras `A_n` of `M_(d_n)(C)`, with the original dimensions `d_n` (page 2 there).

**Property (T) gives (1.1).** Let `H` be a Kazhdan group with finite generating set `g_1..g_h`, and `pi: H -> U(M)` a homomorphism. Let `H` act on the Hilbert space
`L^2(M)` by `x -> pi(g) x pi(g)*`. The invariant vectors form `L^2(C)`: an invariant vector `x` is affiliated with `M`, commutes with `pi(H)`, and so lies in `L^2` of
the commutant. By property (T) there is `c > 0` with `sum_j |pi(g_j) x pi(g_j)* - x|_2^2 >= c |x - P x|_2^2` for all `x in L^2(M)`, where `P` is the projection onto the
invariant vectors. On `M`, `P` is `E_C`, and `|pi(g_j) x pi(g_j)* - x|_2 = |[pi(g_j), x]|_2`. So (1.1) holds with `kappa = min(c/(4h), 1/2)`. The source says the same after
Theorem B, citing Bekka--de la Harpe--Valette.

So `pi(H)' cap M = [A_n]_omega`, which is the claim.

**How far I read.** The statements, the definitions, the introduction and Section 6. I did not check Sections 2 to 5, which prove Theorem B. Three fresh AI readers of the lane `ga-radical` read
them on the same day, one part each and taking the other parts as stated, and found no gap, only repairs of presentation (`research/artifacts/branching-pairs/theorem-b-reading-2026-12-15.md`).
Later the same day a fourth AI reader read Sections 2 to 6 as one proof and also found no gap
(`research/artifacts/internal-commutants-reading-2026-12-15.md`). Nothing is formalised. The first proof of
this claim is due to Jihao Liu (manuscript of 20 September 2026); the graph's own derivation from it is
`kazhdan-internality-from-blocks-and-exhaustion`. This route rests on the later paper with three authors, whose proof is based on that
manuscript, so the two are related and not fully independent. The paper says (page 3) that the proof in Liu's manuscript, on which it is based, was obtained with Danus, an automated mathematical
reasoning system, and that the automated reviews are not external human verification.
