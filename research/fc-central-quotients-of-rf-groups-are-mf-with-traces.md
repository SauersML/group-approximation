---
rg: 2
id: fc-central-quotients-of-rf-groups-are-mf-with-traces
kind: claim
title: Central quotients of residually finite groups are MF with traces, and so are quotients by normal subgroups of elements with finitely many conjugates
distinct_from:
  central-quotients-of-residually-finite-groups-are-mf: that gives operator-norm models that separate points; here one sequence of models also has normalized traces tending to zero off the identity, and the normal subgroup need not be central.
  central-quotients-of-rf-groups-are-weakly-sofic: that has the same hypothesis and gives finite groups with bi-invariant metrics; this gives unitary matrices in operator norm.
  central-quotients-preserve-hyperlinearity: that works in the normalized Hilbert--Schmidt norm; this keeps the operator norm.
---

**Definition.** A countable group `G` is *MF with traces* if for every finite `F` in `G` and every `eps > 0` there are `d >= 1` and a map
`u : G -> U(d)` with `u(1) = 1` and

- `||u(g)u(h) - u(gh)|| < eps` in operator norm for `g, h` in `F`,
- `|tr u(g)| < eps` for `g` in `F`, `g != 1`, where `tr` is the normalized trace.

Equivalently, the canonical trace of the full group C*-algebra `C*(G)` is an MF trace. An MF group with traces is hyperlinear, and it is MF in the
weak norm-corona sense. The converse of the second statement fails (`sofic-weak-mf-group-that-is-not-mf-with-traces`). The same groups are called *matricially regular* in `hnn-over-infinite-cyclic-subgroups-preserves-mf`.
Closure properties are in `mf-with-traces-closed-under-cyclic-hnn-and-free-products`.

**Theorem.** Let `E` be a countable group in which every finitely generated subgroup is residually finite. Let `N` be a normal subgroup of `E` such
that every element of `N` has only finitely many conjugates in `E`. Then `E/N` is MF with traces.

In particular `E/N` is MF with traces for every central subgroup `N` of a countable residually finite group `E`.

**Examples.**

- `K_0(Z[1/l])/z(Z)` for every prime `l`, the de Cornulier--Thom groups. For `l = 2` see `finitely-presented-kazhdan-mf-with-traces-nonsofic-group`.
- The finitely presented non-Hopfian Kazhdan groups of de Cornulier, arXiv:math/0502140v4, Definition 2.4.
- The quotients of the rational Jacobi groups `Sp_2n(Q) x| H(Q^2n)` by the integers in the center. These groups are linear over `Q`, so their finitely generated subgroups are residually
  finite by Malcev's theorem.

**What is not claimed.** Nothing is said about the norms of the reduced C*-algebra. Whether `C*_r(K_0(Z[1/l])/z(Z))` is MF is the same question as
for `SL_3(Z[1/l])`, by `de-cornulier-thom-reduced-mf-iff-sl3-reduced-mf`.

**Credit.** Carrión, Dadarlat and Eckhardt, arXiv:1210.4050, Theorem 2.17, proved that central quotients of countable residually finite groups are
MF in the weak sense. Their models already give the traces in the central case, if one chooses the sequence of characters in their proof to be
equidistributed instead of only dense; this is written out in the route. For the de Cornulier--Thom groups such models are also built inside the
proof of `de-cornulier-thom-reduced-mf-iff-sl3-reduced-mf`. The hyperlinear case is Thom, arXiv:0810.2180, Section 3.2. Searches on 2026-12-15 found no source that states the
version with traces, or the version for elements with finitely many conjugates.

DERIVATION
fc-central-quotients-mf-with-traces-proof
