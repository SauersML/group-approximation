---
rg: 2
id: two-elementary-stein-complex-is-simply-connected
kind: claim
title: For every faithful action the 2-elementary Stein complex of the twisted Brin-Thompson group, truncated at rank 21, is simply connected
distinct_from:
  stein-complex-elementary-intervals-are-grid-spheres: that computes the homotopy type of single elementary intervals; this is simple connectivity of the whole truncated complex, with a truncation level that does not depend on the action.
  twisted-brin-thompson-finite-presentation-criterion: that is the finite presentation criterion deduced from this complex; this is the topological input, which holds with no hypothesis on orbits or stabilizers.
---

**Notation** (Belk--Zaremsky). `G` acts faithfully on a set `S`, `C` is the Cantor set `{0,1}^ω`, and `C^S(m)` is the
disjoint union of `m` copies of `C^S`.
- `τ_γ` (`γ ∈ G`) is the twist of `C^S` with `τ_γ(κ)(γs) = κ(s)`. `p_σ` permutes the copies.
- `x_s : C^S -> C^S(2)` is the simple split at the coordinate `s`.
- `G(m) ≅ G ≀ Σ_m` is the group of twisted permutations of `C^S(m)`.
- A multicolored forest is a composition of direct sums of simple splits, identities and permutations. Its spectrum is the
  set of the coordinates it splits. It is *elementary* if no coordinate is split twice on a path from a root to a leaf, and
  *2-elementary* if moreover the spectrum has at most 2 elements.
- Vertices of `P_1` are the classes `[h] = G(m)h` of elements `h : C^S -> C^S(m)` of the groupoid. The number `m` is the
  rank. `[h] <= [fh]` for multicolored forests `f`.
- `X_m(2)` is the complex of all chains `v_0 < … < v_k` with ranks at most `m` for which `v_0 = [h]` and `v_k = [fh]` for
  some `h` and some 2-elementary `f`.

**Statement.** For every group `G` acting faithfully on a nonempty set `S`, the complex `X_21(2)` is simply connected.

**Source.** M. C. B. Zaremsky, *Finite presentability of twisted Brin--Thompson groups*,
[arXiv:2405.18354v2](https://arxiv.org/abs/2405.18354v2), Proposition 4.4: "Let `k ≥ n`. The complex `X(k)` is
`(n − 1)`-connected, and moreover for any `m ∈ N`, if `m` is large enough that the truncation `X_m` is `(n − 1)`-connected
then `X_m(k)` is also `(n − 1)`-connected. For example, `X_21(2)` is simply connected." The simple connectivity of `X_m` for
`m >= 21` is deduced there from Belk--Zaremsky, *Twisted Brin--Thompson groups*,
[arXiv:2001.04579v2](https://arxiv.org/abs/2001.04579v2), Proposition 7.9. Read 2026-12-15.

**Only an absolute bound matters.** The users of this claim need one number `M` that serves all `(G, S)`. The connectivity
bound of Belk--Zaremsky is a function of `m` alone, so such an `M` exists. The value 21 is the source's.

**Known repair.** The published proof of Belk--Zaremsky's Lemma 7.2, on which their Proposition 7.9 rests, has two errors.
The lemma is true, with the same bound. A corrected argument is recorded in `twisted-bt-type-fn-interval-filtration-proof`,
Step 1. The proof of their Corollary 7.8 uses `ν(μ) >= 0`, which fails for `μ = 1`. The conclusion holds, because
connectivity is an integer and the number of split directions is at least `⌈log_2⌉` of the number of remaining leaves.
