---
rg: 2
id: non-large-characteristic-linear-sofic-group-exists
kind: claim
title: Some countable group has no rank-ultraproduct embedding over finite fields of characteristic tending to infinity
distinct_from:
  non-finite-field-linear-sofic-group-exists: that forbids rank models over all finite fields; this forbids them only in large characteristic, so a witness may still be F_p-linear sofic for finitely many p.
  non-linear-sofic-group: that is failure over one fixed field; this is failure over every sequence of finite fields whose characteristic tends to infinity, which implies failure over C and over Q.
  group-not-linear-sofic-in-any-positive-characteristic-exists: that is the fixed-characteristic component of the root; this is the large-characteristic component.
---

**OPEN.** Some countable `H` is not in `L_inf`. That is, `H` embeds in no rank ultraproduct
`prod_omega GL_(n_i)(F_(q_i)) / N_omega` with `char F_(q_i) -> infinity` along `omega`. Definitions are on
`root-splits-into-large-and-fixed-characteristic-witnesses`.

**Role.** This is component (a) of the characteristic split.
- The root holds iff this holds together with `group-not-linear-sofic-in-any-positive-characteristic-exists`.
- Given such an `H`, the root only needs non-`F_p`-linear-sofic groups for the finitely many primes `p` in `S(H)`.

**Equivalent model form.** For some finite `W <= H` and `eps > 0`, only finitely many characteristics carry a
`(W, eps)`-model with separation `1/4` (Lemma 3 of the split proof).

## Attempts

- **Class-killing constraints (2026-09-17, lane `sw-024`)**, from
  `c-linear-sofic-iff-bounded-dimension-large-characteristic`.
  - *No algebraic certificate.* Large-characteristic models give a Sylvester matrix rank function on `K[H]` with
    `K ≅ C` and `rk(g - 1) >= 1/4`. Every group algebra `C[H]` carries one with `rk(g - 1) >= 1/2`, the von Neumann
    rank. So stable-finiteness, zero-divisor or idempotent certificates cannot prove this claim for any `H`.
  - *Only unbounded wild models matter.* Suppose `H` is not complex-linear sofic. Then `H` witnesses this claim iff
    some window's minimal model dimension over `F_l` is not eventually finite as `l -> infinity`, and on that window
    every model is wild.
    - "Minimal model dimension" means the smallest dimension of a `(W, eps)`-model.
    - "Wild" means the characteristic divides the order of the generated finite group.
    - The dimension gate already makes this minimal dimension tend to infinity. What must be proved is that it
      becomes infinite.
  - *Consequence.* A proof must exploit a metric phenomenon of large-dimensional modular representations, as in the
    rank-stability and width routes. Formal algebra over `C[H]` cannot supply it.
- **Bridge question (spark, not pursued).** If `L_inf` equals complex-linear soficity, this claim is equivalent to the
  existence of a group that is not complex-linear sofic. By the dimension gate, that equality says that normalized
  rank data realizable in growing dimension over `F_l` for infinitely many `l` is approximately realizable over `C`.
  - This is a group-level analogue of whether the closed cones of normalized subspace-arrangement rank vectors in
    characteristic `l` converge to the characteristic-zero cone as `l -> infinity`.
- **Representation-theoretic transfer is dead (2026-09-17, lane `sw-069`)**, from
  `transvection-floor-kills-ambient-rank-transfers`. It bears on the bridge question in its equality direction.
  - *Statement.* For `n >= 3` and any representation of `SL_n(F_l)` over a field of characteristic `!= l`, a
    transvection moves at least `1/8` of what any element moves.
  - *Consequence.* No representation of the ambient `GL_n(F_l)` or `SL_n(F_l)` turns wild `F_l`-models into
    complex (or other-characteristic) models with defect `o(1)` and separation bounded below. The infinite cyclic
    group with window `{1, g, g^(-1)}` already fails.
  - *Exact failing step.* A defect element that is a transvection inside an `SL_3(F_l)` block, next to a separated
    element of that block. The torus spreads its isotypic mass over all nontrivial root characters, and the two
    opposite radicals tie that mass to the whole nontrivial part of the module.
  - *Consistent with tame lifting.* A generated group of order prime to `l` contains no transvection.
  - *Survives.*
    - Lifts that depend on the model and are not representations of any group containing such a block.
    - Rank-approximate representations. A rank-metric uniform stability theorem for `SL_n(F_q)` in characteristic
      zero would kill these too.
  - *Status of the decision.* Still open. There is now a class kill on each side: Sylvester certificates for "not in
    `L_inf`" (`sw-024`), functorial representation transfers for "`L_inf` = complex-linear sofic" (`sw-069`).
- **Healing in rank (2026-12-17, lane `full-rank`).** The road: find `H` such that a matrix that nearly commutes, in rank, with finitely many elements of `H` is near one that commutes with all of `H`; then count
  dimensions of commutants. No such `H` was found that helps here, and no group without rank models.
  - *Where it breaks in general.* `gem-rank-healing-needs-rigidity`: two finite groups of order 48 can generate a group without healing over every field of characteristic not 2, and in characteristic `p` a one-parameter
    family of representations with a trace that is not constant always destroys it. A proof of healing must use that `H` has no such family.
  - *What is left, and how hard it is.* Say that `H`, generated by a finite set `S`, has *linear healing for subspaces* over `F` if there is `C` such that each subspace `W` of a finite-dimensional `F[H]`-module `M` has an
    invariant subspace `U` with `dim U + dim W - 2 dim(U n W) <= C b(W)`, where `b(W) = sum over s in S of dim (W + sW)/W`. For simple `M` only `U = 0` and `U = M` are possible, so this says `b(W) >= min(dim W, dim M/W)/C`.
    That is property tau for `F[H]` in the sense of Lubotzky and Zelmanov, *Dimension expanders* (arXiv:0804.0481), Section 4. They write in 2008 that they do not know it for `H = SL_d(F_p[x])` over `F_l`, `l` a prime
    other than `p`. So linear healing for subspaces in that case would answer their question. Two web searches on 2026-12-17 found no answer; the papers that cite theirs were not gone through.
  - *A sufficient condition (short proof, not reviewed).* Let `L > 0`. Suppose that `b(X) > L min(dim X, dim M/X)` for all finite-dimensional modules `M` not 0 and all subspaces `X` that generate `M` and contain no submodule except 0.
    Then linear healing for subspaces holds with `C = 1/L`. *Proof.* Let `U` minimize `b(U) + L d(U, W)`, with `d(U, W)` the left side above. Let `P` be the largest submodule in `U` and `Q` the submodule generated by `U`.
    Comparing `U` with `P` and with `Q` gives `b(U) <= L dim U/P` and `b(U) <= L dim Q/U`. If `P` is not `Q`, then `X = U/P` in `Q/P` contradicts the assumption. So `U` is invariant, and `L d(U, W) <= b(W)`.
  - *What would revive it.* One finitely generated `H` with a self-embedding as in the count of commutants, without one-parameter families in large characteristic, for which this condition can be proved.
