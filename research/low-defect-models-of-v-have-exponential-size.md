---
rg: 2
id: low-defect-models-of-v-have-exponential-size
kind: claim
title: "A near-representation of Thompson's V by n x n matrices with relator defect D is nearly trivial unless n is at least 2^(c D^(-1/12) - 1)"
distinct_from:
  thompson-v-mf-models-overlap-disjoint-involutions: that says that 2^(k-1) divides the rank M_n for each fixed k once n is far enough along a sequence of models; this gives k as an explicit function of the defect of ONE model, and so a lower bound for its size.
  thompson-v-mf-iff-opnorm-s4-s3-defect-gap-vanishes: that shows delta_n > 0 for each n, without a rate; this gives the rate delta_n >= c (1 + log n)^(-12).
  thompson-v-gap-witnesses-need-unbounded-lie-closure: that bounds the defect below in terms of the Lie closure, by an unknown function; this is an explicit function of the size.
---

**Proved by hand by an AI agent. Three other AI agents have read the proof and found it correct, given the quoted theorems. No human expert has read it.** The wording was then corrected in two places, and a short proof took the place of one quotation; two of the three have read this version too. After that only the remark on `D = 0` and two half sentences in step 4 were added, and one letter was changed. Proof: `low-defect-models-of-v-have-exponential-size-proof`. It quotes two published theorems (Guba, Birget).

**Setting.** Fix a finite presentation `< X | R >` of Thompson's group `V`. For unitary `n x n` matrices `U = (U_x)` put `D(U) = max_R ||r(U) - 1||` (operator norm).

**Theorem.** For every `eta > 0` there is `c > 0`, depending only on `eta` and the presentation, such that for every `n` and every `U` with `max_X ||U_x - 1|| >= eta`

    n >= 2^(c D(U)^(-1/12) - 1).

For such `U` the defect `D(U)` is never 0 (step 5 of the proof).

So the smallest defect of a model of size `n` that moves some generator by at least `eta` is at least `c' (1 + log n)^(-12)`.

The number 12 is 1 + 11, where 11 is the exponent of Guba's polynomial bound for the Dehn function of `V`. A bound with exponent `p` gives `p + 1`. It is conjectured that the Dehn function is quadratic; that would give 3.

**One eta is enough.** By part 3 of `perfect-groups-cannot-be-deformed-from-trivial` there are `r, C > 0` such that each `U` with small defect `D` has `max_X ||U_x - 1|| <= C D` or `> r`. So `eta = r` covers all models of small defect that aren't nearly trivial.

**What it says about the question whether V is MF.** It doesn't decide it. If `V` is MF, there are models with `D -> 0` that move some generator by a fixed amount, and their size grows faster than every power of 1/D. The constant `c` isn't computed, and the bound grows slowly at first. So it doesn't exclude any size that a computer can reach.

**Errors on the whole group at once** are settled in print. Fournier-Facio and Rangarajan (*Ulam stability of lamplighters and Thompson groups*, arXiv:2301.03970v2, Corollaries 5.12 and 7.6; the proof for `V` is given there as a sketch) show: a map `phi : V -> U(n)` for which `||phi(gh) - phi(g) phi(h)||` is small for ALL `g, h` at once is close to a homomorphism, so to the trivial one, with bounds that don't depend on `n`. The theorem here is about errors that are small only on the finitely many relators, and that is what counts for MF. A tuple with small relator defect that isn't nearly trivial can't be extended to a map with small errors on the whole group, by their result. So their theorem doesn't give this one, and this one doesn't give theirs.

**Average norm.** The proof uses that two exact involutions at distance below 2 have equal ranks. This fails for the normalized Hilbert-Schmidt norm, where the theorem says nothing.
