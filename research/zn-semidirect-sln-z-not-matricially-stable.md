---
rg: 2
id: zn-semidirect-sln-z-not-matricially-stable
kind: claim
title: Z^n x| SL_n(Z) is not operator-norm stable for any n at least 2
distinct_from:
  sln-z-not-matricially-stable-for-n-at-least-4: that is SL_n(Z) itself for n at least 4, and n = 3 is open there; this is the affine group, and it includes n = 3.
  mdls-obstruction-is-affine-mechanism-plus-level-matching: that is about invariant vectors in exact finite-dimensional representations of the affine group; this says that almost representations of it need not be near exact ones.
---
Let `n ≥ 2` and `P = Z^n x| SL_n(Z)`, with the standard action. There are maps `φ_j : P -> U(k_j)` with
`‖φ_j(st) − φ_j(s)φ_j(t)‖ -> 0` for all `s, t`, in operator norm, for which there are no homomorphisms
`σ_j, π_j` of `P` into unitary groups with `‖φ_j(s) ⊕ σ_j(s) − π_j(s)‖ -> 0` for every `s`. In particular `P` is not
matricially stable. Convergence is for each pair `s, t`; no uniformity is claimed.

**Credit; nothing here is claimed as new.** All cases use Dadarlat, arXiv:2007.12655. The centralizer argument for `n = 3`
and the cited result for `n ≥ 4` also use Weinberger, Wu and Yu, arXiv:2610.17196, Theorem 5.2.
- **`n = 2`:** known. It is in the introduction there, after Theorem 1.5, as a case of Corollary 1.3. Dadarlat adds that
  a stronger failure follows from the arguments of Ioana, Spaas and Wiersma.
- **`n = 3`:** not found stated (web, Exa and the papers at hand, 2026-12-15), but it follows from two published theorems.
  One is his Corollary 1.3, that
  a countable linear group with `H^(2k)(G; Q) ≠ 0` for some `k ≥ 1` is not weakly matricially stable. The other
  gives `H^4(P; Q) = Q`: Bajpai, Harder, Horozov and Moya Giusti, arXiv:1812.03734v2, Theorem 16 (6), (7) and
  Corollary 18 (1). A small computation confirms that value. The proof also has an argument by hand, through the
  centralizer of an involution.
- **`n ≥ 4`:** immediate from `sln-z-not-matricially-stable-for-n-at-least-4`, since `SL_n(Z)` is a retract of `P`.

**Why it is recorded.** `Z^3 x| SL_3(Z)` sits in `SL_4(Z)` and carries Steps 2 and 3 of the Magee-de la Salle argument
(`mdls-obstruction-is-affine-mechanism-plus-level-matching`). One could hope to prove
`sl4z-corona-representations-have-block-sl2-norm-four` by correcting an almost representation of `SL_4(Z)` to an exact one
on this subgroup only, together with level matching, which the subgroup does not supply. Stability of the subgroup cannot
give that correction, as it fails.

**What it does not say.** The bad `φ_j` need not extend to almost representations of `SL_4(Z)`. So this does not exclude that
the restriction to `P` of every almost representation of `SL_4(Z)` can be corrected. It decides nothing about `SL_3(Z)`.
