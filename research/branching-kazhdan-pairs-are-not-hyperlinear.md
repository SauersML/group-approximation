---
rg: 2
id: branching-kazhdan-pairs-are-not-hyperlinear
kind: claim
title: "Two commuting Kazhdan subgroups that branch into each other become abelian in every tracial matrix model"
distinct_from:
  kazhdan-compression-pairs-normalize-all-tracial-models: "That needs the ambient group to be Kazhdan; this has no hypothesis on the ambient group, and uses two commuting subgroups instead."
  brin-2v-tracial-collapse: "That is a quantitative statement for the one group 2V; this is a qualitative criterion for a class of groups."
  a-t-menable-groups-have-no-rigid-compression-defect: "That is a limit of the compression method in Haagerup groups; this is a positive criterion."
artifacts:
  - GroupApproximation/TwoTapes/Branching/Criterion.lean
---

**What this rests on.** The route `branching-kazhdan-pairs-via-internal-commutants` uses one deep input, `kazhdan-commutants-are-internal`. It is due to Jihao Liu (*Nonhyperlinear groups exist*, manuscript of 20 September 2026, Theorem 1.2 / 6.7), and a derivation from that manuscript was accepted on main before this node was written (`kazhdan-internality-from-blocks-and-exhaustion`). It is also Theorem B of a preprint of autumn 2026 (arXiv:2609.37761v2), whose proofs are based on that manuscript, so the two are not independent. The proof of Theorem B was read in this lane on 2026-12-15 by three fresh AI referees, each on a different part (sections 2 and 3; section 4; section 5 and the deduction of Theorem B in section 6), and none found a gap. So each part was read once here. It is not machine-checked,
and it is a preprint that no journal has refereed as far as we know. Two other routes do not use this input. `branching-kazhdan-pairs-via-prediction` rests on `no-rooms-in-matrix-algebras`, which is proved in Lean. `branching-kazhdan-pairs-via-equal-commutants` deduces the statement from `branching-kazhdan-pairs-have-equal-commutants`, which also holds when `A` and `D` do not commute.

## Statement

Write `H^g = g H g^(-1)`. Let `G` be a group and let `A, D ≤ G` be subgroups that commute elementwise. Put

```text
X = { g in G : D^g ≤ A and D^(g^-1) ≤ A },      Y = { g in G : A^g ≤ D and A^(g^-1) ≤ D }.
```

Call `(A,D)` a **branching pair** if `Y` is nonempty and there are `x_1, x_2 in X` with `x_1^(-1) x_2 in X`.

**Theorem.** Let `(A,D)` be a branching pair in `G` with `A` and `D` Kazhdan (discrete groups with property (T)). Let
`M = prod_ω (M_(d_k), tr)` be a tracial ultraproduct of matrix algebras over a nonprincipal ultrafilter `ω` on the natural
numbers, with any dimensions `d_k ≥ 1`. Then for every homomorphism `π : G → U(M)` the groups `π(A)` and `π(D)` are abelian.

**Consequences.**
- If `A` is not abelian, then `G` is not hyperlinear, and so not sofic.
- If moreover `G` is the normal closure of `[A,A]` (for example if `G` is simple), every homomorphism `G → U(M)` is trivial.

`G` is arbitrary: it need not be finitely generated, and property (T) is not assumed for it. There are such pairs in groups
without property (T): see `wreath-amalgam-over-the-cube-is-not-hyperlinear`.

**In Lean.** `GroupApproximation/TwoTapes/Branching/Criterion.lean` proves this with nothing assumed beyond Lean's three standard axioms. The Lean theorem speaks of families of maps `φ_i : G → U(n_i)` that are asymptotically
multiplicative in the normalized Hilbert-Schmidt norm along an arbitrary filter. It says that the matrices of any two elements of `A` asymptotically commute, and so do those of any two elements of `D` (`IsBranchingPair.tendsto_comm`,
`tendsto_comm'`). For ultrafilters this is the theorem above, since unitaries of the ultraproduct lift to unitary matrices. Every element of the normal closure of `[A,A]` tends to 1 (`asympTrivial`), and if `A` is not abelian, `G` is neither
hyperlinear nor sofic (`not_isHyperlinear`, `not_isSofic`). The proof follows the route `branching-kazhdan-pairs-via-prediction`. An AI agent who did not write it compared the Lean statements with this page.

**A more general form, also in that file.** Say that `D` *branches into* `A` if for every `n` there are `r_1, …, r_n` in `G` such that `r_i^(-1) r_j` conjugates `D` into `A` for all `i ≠ j`. Let `A` and `D` be Kazhdan subgroups that commute
elementwise, each branching into the other, and let `φ_i` be as above. Take `a, a'` in `A` and `d, d'` in `D`. At each stage take the smaller one of `‖[φ_i(a), φ_i(a')]‖_2` and `‖[φ_i(d), φ_i(d')]‖_2`. It tends to 0 (`tendsto_min_comm`). So if
neither `A` nor `D` is abelian, `G` is not hyperlinear (`not_isHyperlinear_of_branches`). In a branching pair each of the two groups branches into the other: with `y` in `Y` take the words `(y x_2)^i y x_1` for `D` into `A`, and `(x_2 y)^i x_1 y`
for `A` into `D`.

## What each hypothesis does

- `Y ≠ ∅` and `X ≠ ∅` make each of `A`, `D` conjugate into the other in both directions.
- The triangle `1, x_1, x_2` puts two commuting conjugates of `D` inside `A`. The statement is false without it, false without
  `Y`, false if only `A^y ≤ D` is asked of `y`, and false without property (T) (`branching-pair-hypotheses-are-sharp`).
- Property (T) is used only through internality of the commutants of `π(A)` and `π(D)`.

## Relation to the argument for 2V

In 2V the pair is the group acting on one half of the square and the group acting on the other half. The direct argument for
2V (`brin-2v-tracial-collapse`) uses the same incidences and replaces internality by a prediction argument. The route
`branching-kazhdan-pairs-via-internal-commutants` does not depend on any claim about 2V.

## What is and is not in the papers of autumn 2026 (checked 2026-12-15)

- **The input.** Internal commutants: Liu's manuscript of 20 September 2026, Theorem 1.2 / 6.7, and Theorem B of Alekseev--Liu--Thom, arXiv:2609.37761v2.
- **Already there: the case of a Kazhdan ambient group.** Kun--Thom, arXiv:2608.06222, Theorem B (sofic case), and Alekseev--Liu--Thom, Corollary D (hyperlinear case): if `Γ` is Kazhdan,
  the elements `g` with `Γ^g ≤ Γ` generate `G`, and `G` is Kazhdan and hyperlinear, then the centralizer of `Γ` is normal in `G`. If the elements `g` with `D^g ≤ D` generate a Kazhdan group,
  which always contains `y x_1`, `y x_2`, this makes `D` abelian for a branching pair. So for branching pairs inside such a group the conclusion on hyperlinearity is not new.
- **Already there: `nV` for large `n`.** Sauer--Schesler with an appendix by Fournier-Facio, arXiv:2610.09524v2, Theorem 1.4 and the appendix, use Corollary D and property (T) of `nV`.
- **Already there: the comparison of block sizes under one inclusion**, Thom, arXiv:2609.27795, Theorem 4.2. His Remark 4.3 gives an internal algebra strictly contained in a unitary conjugate of itself. The triangle is what
  excludes this drift here.
- **Not found there:** a criterion for the tracial case that does not ask for a Kazhdan group containing the whole configuration, and the triangle and flip argument. The nonsofic hyperbolic group of Sandhu--Thom, arXiv:2610.24836, is
  obtained by a different, quantitative argument, and this criterion does not apply to it (`nonabelian-branching-pairs-are-far-from-linear`).

This comparison covers these papers and a short search, not the whole literature. No priority is claimed.
