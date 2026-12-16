---
rg: 2
id: kadison-kaplansky-counterexample-exists
kind: claim
title: Some torsion-free group has a nontrivial projection in its reduced group C*-algebra
distinct_from:
  algebraic-strong-atiyah-counterexample-exists: that seeks a non-integral von Neumann kernel dimension for a matrix over K[G]; this seeks a projection other than 0 and 1 in C*_r(G), equivalently a self-adjoint element of Z[i][G] whose spectral measure has a gap.
  kadison-kaplansky-torsion-free: that is the universal conjecture; this is its negation, the target a counterexample construction must establish.
---

**ESTABLISHED (2026-12-16)** by `kadison-kaplansky-counterexample-via-openai`. The example is due to OpenAI, [*A torsion-free counterexample to the Kadison–Kaplansky projection conjecture*](https://github.com/openai/math/tree/main/preprints/A-Torsion-Free-Counterexample-to-the-Kadison-Kaplansky-Projection-Conjecture-September-23-2026), 23 September 2026. **What this changes for us:** the conjecture of Kadison and Kaplansky is false, and so is the trace conjecture for torsion-free groups (`matrix-trace-defect-from-kk-counterexample`). It does not decide the strong Atiyah conjecture: a projection in `C*_r(G)` need not come from a matrix over the group ring. This one is not equivalent to an idempotent matrix over `C[G]`, because those have integral trace (`bass-trace-conjecture-holds-for-all-groups`, part 3). That does not exclude that it is the projection onto the kernel of a matrix over `C[G]`, which is what the Atiyah conjecture is about. What follows was written before we knew this.

**Target.** There is a countable torsion-free group `G`, necessarily one for
which Baum--Connes assembly is not surjective, such that `C*_r(G)` contains a
projection other than `0` and `1`.

**Finite witness form**, by `reduced-projection-iff-gapped-spectral-measure`:
- a finitely generated torsion-free group `G`;
- a self-adjoint `a` in `Z[i][G]`, and reals `c`, `eps > 0`, such that the
  reduced spectrum of `a` misses `(c - eps, c + eps)` and meets both sides.
Equivalently, the spectral measure `mu_a` of `a` for the canonical trace has
support meeting both `(-inf, c - eps]` and `[c + eps, inf)`, and gives
`(c - eps, c + eps)` measure zero. The projection is then `chi_(-inf,c)(a)`, of
trace `mu_a((-inf, c))` in `(0,1)`.

A sum-of-squares identity in `C[G]` certifies the gap only in `C*_max(G)`. The
two-sided reduced mass is the part that uses the regular representation.

**Matrix witnesses suffice (2026-09-12).** By
`kk-counterexample-via-g-star-z-scalarization`, a projection of non-integer trace
in some `M_n(C*_r Γ)`, with `Γ` torsion-free, gives a counterexample on `Γ * Z`.
So this target is equivalent to `torsion-free-matrix-trace-defect-exists`. A
search may use self-adjoint matrices over `Z[i][Γ]`, such as Laplacians or
spectrally isolated Atiyah kernels, and only needs a non-integer trace below the
gap, not a trace in `(0,1)`.

## Attempts

- **Hosts that are ruled out:** groups with torsion-free assembly surjectivity
  (Kaad--Proietti). This covers a-T-menable groups, hyperbolic groups and
  real-rank-one lattices.
- **Characteristic-p Kun--Thom actors: dead,** because they are not torsion-free.
  Details on `kadison-kaplansky-torsion-free`.
- **Compressions and Kazhdan projections: dead.**
  - Compressions give only trace-preserving endomorphisms, and every isometry in
    `M_n(C*_r(G))` is unitary.
  - Kazhdan projections vanish in `C*_r(G)` for infinite `G`.
- **Candidate hosts with no mechanism:**
  - torsion-free Kazhdan groups where Baum--Connes is open: Fournier--Facio's
    group, and torsion-free finite-index subgroups of `EL_3(Z[x_1,...,x_d])`;
  - the spectral measures that the determinant and Atiyah lanes compute over
    nonsofic groups.
  In each case the attempt dies at the same point: nothing forces a gap in
  `supp mu_a`.
- **Small-capacity witnesses are algebraic (2026-09-12).** By
  `small-capacity-kk-witnesses-are-algebraic-idempotents`, a witness `a` with
  `cap(sigma(a)) < 1` has finite spectrum. Its spectral projections are then
  idempotents of `Qbar[G]`, so such a witness already refutes Kaplansky's
  idempotent conjecture in characteristic zero. A counterexample that is not
  already algebraic needs spectral capacity at least `1`: spread at least `4`,
  and `b^2 - a^2 >= 4` for a symmetric spectrum `[-b,-a] ⊔ [a,b]`. Integer masses
  are NOT forced for disconnected spectra, even over torsion-free groups: the
  two-atom measure `(delta_2 + delta_(-2))/2` passes every moment and
  zeta-integrality test on main.
- **Spectral arithmetic is not enough, at any capacity (2026-09-12).** See
  `kk-half-mass-measures-pass-arithmetic-at-every-capacity`. For every `N >= 3`,
  `T_N = 2(N + u + u^(-1))g` over `Z x Z/2` has a gapped spectral measure with:
  - two components of mass `1/2`;
  - integer moments;
  - an integral zeta Euler product;
  - capacity `sqrt(8N)`.
  So moment, zeta and capacity tests cannot force integer component masses at any
  capacity. A witness, or a proof of integrality, has to use the group through the
  algebra (assembly or index theory), not only through the arithmetic of `mu_a`.
- **Torsion-free lattices in reductive Lie groups, e.g. `Gamma(3) <= SL_3(Z)`
  (2026-09-12).** By `unconditional-spectra-of-kk-witnesses-cross-the-gap`, a
  witness on these hosts must satisfy three conditions:
  - it has capacity at least `1`;
  - its support generates a subgroup without (RD);
  - its `l^1(G)`-spectrum crosses the reduced gap, and so does its spectrum in every
    unconditional completion inside `C*_r(G)`.
  The fence is not vacuous, by `sl3z-has-no-spectral-unconditional-completion`.
  Trace limits along congruence towers compute a candidate's trace but cannot decide
  whether it is an integer (`research/artifacts/kk-sl3z-congruence-2026-09-12.md`,
  Section 3).
