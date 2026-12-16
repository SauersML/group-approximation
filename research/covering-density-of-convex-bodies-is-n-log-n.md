---
rg: 2
id: covering-density-of-convex-bodies-is-n-log-n
kind: claim
title: "The largest covering density of a convex body in dimension n, by translates and also by one lattice, is n log n up to constant factors (OpenAI)"
---

**ESTABLISHED by citation (2026-12-16).** This is a theorem of OpenAI and not a result of this repository:
OpenAI, [*Translative covering densities of order n log n*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Translative-covering-densities-of-order-n-log-n-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.1.

**Statement.** The covering density of a convex body `K` in `R^n` is the least density with which translates of `K` cover the space, overlaps counted. The lattice covering density is the same with the translates by one lattice only, so it is at least as large.

- *From below.* There are absolute constants `c > 0` and `n_0` such that for every `n >= n_0` some centrally symmetric convex body in `R^n` has covering density more than `c n log n`.
- *From above.* There is an absolute constant `C` such that for every `n >= 2` every convex body in `R^n` has lattice covering density at most `C n log n`. This is Theorem 1.1 of a second paper: OpenAI, [*A single-lattice covering bound of order n log n*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/A-single-lattice-covering-bound-of-order-n-log-n-September-23-2026/paper.pdf), 23 September 2026.

So for `n >= n_0` the largest covering density and the largest lattice covering density both lie between `c n log n` and `C n log n`.

**The question it answers.** Whether the covering density is at most a constant times `n` for all convex bodies, a question recorded by Naszódi. The answer is no. For translates the upper bound `n log n + n log log n + 5n` is due to Rogers. For lattices the bounds before were `O(n^2)` (Ordentlich, Regev and Weiss) and `C n log n (log log n)^{10/3 + o(1)}`, later with a smaller exponent (Li and Liu). Li and Liu also proved the lower bound `c n log n` for lattice coverings.

**What it gives us.** No page of ours uses the theorem yet.

**What it leaves open.** The ball: the paper says that for the Euclidean ball the gap between order `n` and `(1/2 + o(1)) n log n` remains.
