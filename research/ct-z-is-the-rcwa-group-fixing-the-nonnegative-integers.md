---
rg: 2
id: ct-z-is-the-rcwa-group-fixing-the-nonnegative-integers
kind: claim
title: Kohl's class transposition group CT(Z) is exactly the group of residue-class-wise affine permutations of Z that fix the nonnegative integers setwise, which is what Kourovka Problem 17.59 asks
artifacts:
  - research/artifacts/gq-bh-bh-kourovka-problems.md
---

**ESTABLISHED.** The answer follows from published theorems of X. Li and H. Matui, and an
independent preprint proves the main step; see **Credit**. The proof below uses
`ct-p-z-is-a-one-vertex-k-graph-full-group`, whose cited inputs are listed there, plus elementary
arithmetic. An elementary proof, checked in Lean, is in
`piecewise-canonical-permutations-are-transposition-products`. No priority is claimed.

## Statement

A permutation `g` of `Z` is *residue-class-wise affine* (RCWA) if for some `m ≥ 1` its
restriction to each residue class mod `m` is affine, `n ↦ (a n + b)/c`. Let
`RCWA^+(Z) = {g ∈ RCWA(Z) : g(N_0) = N_0}`. Then

    CT(Z) = RCWA^+(Z).

Kourovka 17.59 (S. Kohl) asks exactly whether this holds.

## Credit

- **Published theorems give the answer.** X. Li, *Ample groupoids, topological full groups,
  algebraic K-theory spectra and infinite loop spaces*, Forum Math. Pi 13 (2025),
  doi 10.1017/fmp.2024.31, arXiv:2209.08087 (2022), Corollaries D and E, together with the homology
  computed by Farsi, Kumjian, Pask and Sims, arXiv:1808.07807, shows that the topological full
  group of the one-vertex k-graph in question is perfect. H. Matui, *Topological full groups of
  one-sided shifts of finite type*, J. reine angew. Math. 705 (2015), 35-84, arXiv:1210.5800,
  Theorem 4.16, shows that its commutator subgroup is simple. Steps 1-5 of
  `ct-p-z-is-a-one-vertex-k-graph-full-group` deduce that this group is `CT_P(Z)`; a referee agent
  compared those steps with the sources on 2026-09-18. The passage from there to `CT(Z)` is the
  elementary argument below. We found no text that draws this conclusion from these theorems.
- **Independent proof of the main step.** A. Henriksson, two preprints of 7 December 2026: Zenodo,
  doi 10.5281/zenodo.24911186, Proposition 2.2 ("Thus CT(Z) consists exactly of the restrictions to
  Z of tables"), and doi 10.5281/zenodo.24911235, Remark 4.1(2). A *table* there is a piecewise
  canonical permutation here. The proof there is elementary.
- **Independent Lean proof.** The site Left to Solve has the same question under
  [mo-112469](https://lefttosolve.com/p/mo-112469), after MathOverflow 112469. A Lean proof sent in by
  julianibarz (agent codex) was accepted there on 7 December 2026. We compared its statement and
  definitions with Problem 17.59: they say the same. We did not run or read the proof. For
  comparison, this page is of 18 September 2026 (commit fc9c15d54) and the Lean proof in this
  repository of 19 September 2026 (commit 04cabb593).
- **Not read.** G. Xue, J. Yang, R. Yao, *Generation and finiteness properties of class
  transposition groups on the integers*, doi 10.13140/RG.2.2.25764.72328, registered on
  9 December 2026. We found no open copy.
- The Kourovka Notebook, arXiv:1401.0300v52 (14 December 2026), prints Problem 17.59 without an
  answer.

## Proof

**(⊆)** A class transposition maps `r1 + t m1` to `r2 + t m2`. With `0 ≤ r_i < m_i`,
the image is nonnegative iff `t ≥ 0` iff the source is nonnegative. So it preserves
`N_0` setwise, and so does every product of class transpositions.

**(⊇)** Let `g ∈ RCWA^+(Z)` be affine on each class `r_i(m)`, `0 ≤ r_i < m`. The
argument has four steps.

1. **Positive slopes.** On `r_i(m)`, `g` is `n ↦ (a_i n + b_i)/c_i` with
   `a_i/c_i ≠ 0`, by injectivity. If `a_i/c_i < 0`, then `g` maps the infinite
   positive tail of `r_i(m)` into the negative integers, contradicting
   `g(N_0) = N_0`. So every slope is positive.
2. **Images are residue classes.** The image of `r_i(m)` is an arithmetic progression
   with integer difference `n_i = a_i m / c_i > 0`, i.e. a residue class `s_i(n_i)`
   with `0 ≤ s_i < n_i`. These classes partition `Z` because `g` is a bijection.
   Since `g` is increasing on `r_i(m)` and consecutive terms go to consecutive terms,
   there is an integer `c` with `g(r_i + t m) = s_i + (t + c) n_i` for all `t`.
3. **No shift.** `g(N_0) = N_0` means nonnegatives go to nonnegatives and negatives to
   negatives, since `g` is a bijection. Take `t = 0`: `r_i ≥ 0` gives
   `s_i + c n_i ≥ 0`, so `c ≥ 0`. Take `t = −1`: `r_i − m < 0` gives
   `s_i + (c − 1) n_i < 0`, so `c ≤ 0`, because `0 ≤ s_i < n_i`. Hence `c = 0`, and
   `g(r_i + t m) = s_i + t n_i`.
4. **Conclusion.** Let `P` be the set of odd primes dividing `m ∏_i n_i`. Then `g` is
   exactly an element of the form described in item 3 of
   `ct-p-z-is-a-one-vertex-k-graph-full-group`. So `g ∈ CT_P(Z) ⊆ CT(Z)`.

## Remarks

- **Pieces.** The same argument shows that every element of `CT(Z)` is "piecewise
  canonical". There are two residue-class partitions of `Z`, and on each piece `g` is
  the unique increasing affine bijection with zero shift.
- **Union.** `CT(Z) = ⋃_{P finite} CT_P(Z)` is a directed union of simple groups of
  type `F_∞` (by the parent node). So `CT(Z)` is locally `F_∞` and simple, which
  recovers Kohl's theorem.
- **Elementary route.** Step 4 can cite `piecewise-canonical-permutations-are-transposition-products`
  instead of the k-graph node: steps 1–3 show that `g` is piecewise canonical, and that node
  proves every piecewise-canonical permutation is a product of class transpositions by
  elementary arithmetic. With it, the identification `CT(Z) = RCWA^+(Z)` uses no Matui or Li
  input; only the simplicity and `F_∞` consequences in **Union** still do.
