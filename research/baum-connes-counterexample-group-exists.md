---
rg: 2
id: baum-connes-counterexample-group-exists
kind: claim
title: Some countable group violates the Baum--Connes conjecture with trivial coefficients
root: true
artifacts:
  - research/artifacts/Cairn_Baum_Connes_General_Attempt.md
  - research/artifacts/bc-general-closure-validation-2026-09-20.json
  - research/artifacts/bc-nonhyperlinearity-integration-2026-09-20.md
  - research/artifacts/bc-nonhyperlinearity-validation-2026-09-20.json
distinct_from:
  hyperbolic-bcc-finite-wreath-products: that is an established positive theorem, Baum--Connes with coefficients for hyperbolic groups after finite wreath products; this asks for a group whose reduced assembly map with trivial coefficients is not an isomorphism.
---

**ESTABLISHED (2026-12-16)** by `baum-connes-counterexample-via-openai`. Surjectivity fails for a group of OpenAI, [*An irrational-trace counterexample to reduced Baum–Connes*](https://github.com/openai/math/tree/main/preprints/An-Irrational-Trace-Counterexample-to-Reduced-Baum-Connes-September-23-2026), 23 September 2026. Injectivity fails, even rationally, for a torsion-free group of OpenAI, [*A torsion-free counterexample to reduced Baum–Connes injectivity*](https://github.com/openai/math/tree/main/preprints/A-Torsion-Free-Counterexample-to-Reduced-Baum-Connes-Injectivity-September-23-2026), 23 September 2026. **What this changes for us:** this root is settled. The routes below that looked for a counterexample of our own are no longer needed for it. Which of the groups studied here satisfy the conjecture is as open as before, for instance `SL_3(Z)`. What follows was written before we knew this.

There is a countable discrete group `G` for which the reduced
assembly map

```text
mu_r : K^G_*(Ebar G) -> K_*(C*_r G)
```

is not an isomorphism.

*Marked `root` because it answers a top-level question in its own right.*
Literature context, not imported here:
- it holds for groups with the Haagerup property (Higson--Kasparov) and for
  hyperbolic groups (Mineyev--Yu, Lafforgue);
- the version with coefficients fails for Gromov monster groups containing
  expanders (Higson--Lafforgue--Skandalis, GAFA 2002);
- it is open for `SL_3(Z)`.

## September 20 integration: deductions and exact open interfaces

The [report integration ledger](artifacts/bc-nonhyperlinearity-integration-2026-09-20.md)
records proofs, dependencies and source checks. **On that day the root was still open:**
no ordinary reduced assembly kernel or cokernel witness is supplied.

- **Rips double excluded as a negative candidate.**
  `rips-doubles-satisfy-bc-with-coefficients` applies independently of
  nonhyperlinearity. With the native strict Leavitt pair and the named
  Liu–Thom/Khanh inputs, the very same finitely presented torsion-free
  double has cd_Z<=3, is nonhyperlinear, and satisfies coefficient assembly
  (`fp-torsion-free-nonhyperlinear-bcc-group-exists`).
- **Product traces close the new Haar-detector proposal.**
  `bernoulli-product-traces-kill-rank-invisible-k0` and locality give a
  finite cylinder trace formula. For infinite torsion-free G,
  `tau_(C_p wr G)(K_0)=tau_G(K_0)+Z[1/p]`. This is not a K-theory
  vanishing result.
- **Exact Bernoulli remainder.** `bernoulli-assembly-defects-split-into-host-and-tail`
  identifies the additional ordinary cokernels with K_0^inv of the
  punctured-shift crossed product and its K_1. Finite ranks, independent
  product traces, and (under the stated host hypotheses) CND restriction
  do not detect these possible classes. The HLS lift under (M) is already
  ruled out; no nonzero surviving class is known here.
- **Module route still needs a class.** An actual middle-term K-theory
  defect for a dual module quotient suffices. Nonexactness or an algebra
  kernel alone does not supply it.
- **Spectral route still needs a reduced projection.** A genuine spectral
  gap and trace outside the finite-subgroup ring must occur together.
  Algebraic idempotents and good-subgroup-supported operators remain excluded.
- **Exact-completion scope repaired.** Exact groups have agreement of
  the two completions. This excludes exact groups only as witnesses to
  failure of that agreement; it does not establish ordinary assembly for
  every exact group (`bgw-trivial-coefficient-agreement-is-open`).

**Test hosts in this graph.**
- The binary Leavitt unit group `L^x = L_(F_2)(1,2)^x`: finitely presented,
  simple, nonsofic, with property (T) through
  `binary-leavitt-unit-group-has-tt-mod-t`, and containing every finite group.
- The residually finite Kazhdan groups of the Kun--Thom Theorem E pairs.

Property (T) closes the Higson--Kasparov route for both.

## Further general-closure attempt, 2026-09-20

The [complete follow-up proofs](artifacts/Cairn_Baum_Connes_General_Attempt.md)
are integrated as claims and proof routes. On that day the root was still open.

- [Amenable-kernel trace factorization](amenable-kernel-quotient-traces-factor-reduced.md)
  makes every trace on the quotient by the kernel-relation ideal descend
  to the reduced quotient group algebra. Its extra kernel is exactly the
  [tracial GNS radical](amenable-kernel-extra-kernel-is-tracial-gns-radical.md).
- The missing module object is exactly a
  [nonzero liftable quotient-kernel K-class](some-module-quotient-has-a-nonzero-liftable-kernel-class.md).
  Both directions of equivalence with the existing module-triple input are
  wired. [All bounded positive traces](module-quotient-k0-defects-are-trace-invisible.md)
  miss its degree-zero candidates; the
  [torus virtual class](torus-has-nonzero-k0-class-invisible-to-every-trace.md)
  shows why this does not imply K-theory vanishing.
- The [faithful-trace embedding restriction](equivariant-faithful-trace-embeddings-force-measure.md)
  excludes the specified unital equivariant coefficient realizations with
  wandering open sets in faithfully traced algebras.
- Zhang's January 2026 extension theorem retains transformed coefficients;
  the [source check](artifacts/Cairn_Baum_Connes_General_Attempt.md#7-extension-and-completion-source-checks)
  provides no general assembly inverse. The Bernoulli complements and
  host summand remain unresolved. No ordinary counterexample follows.

## Attempts

- **Kazhdan projections.** Route `bc-counterexample-via-kazhdan-projection`.
  - Dead: the projection of an infinite Kazhdan subgroup maps to zero in
    `C*_r G`. Its class lies in `ker lambda_*` and says nothing about `mu_r`,
    only about the maximal assembly map.
  - Invalidated by `subgroup-average-projections-give-no-reduced-bc-obstruction`.
- **Leavitt compression classes.** Route
  `bc-counterexample-via-leavitt-compression-classes`.
  - Dead: Leavitt ring idempotents are not elements of `C[L^x]`. Subgroup
    averages are assembly images or zero, and the faithful trace of `C*_r G`
    collapses compression relations.
  - Same invalidator.
- **Rational trace mismatch on `L^x`.** Route
  `bc-counterexample-via-rational-trace-mismatch`.
  - Dead: every finite group embeds in `L^x`, so the finite-subgroup ring
    `Lambda^(L^x)` is `Q` (`leavitt-unit-group-contains-every-finite-group`).
  - Lück's theorem (Invent. Math. 149 (2002)) confines assembly traces only to
    that ring.
- **What survives, with no mechanism yet.**
  - A projection in some `M_n(C*_r L^x)` with irrational trace. Through
    Lück's theorem this refutes surjectivity of `mu_r`. It is a spectral
    question of Atiyah and Kadison--Kaplansky type: an isolated point of the
    spectrum of a self-adjoint element of `Q[L^x]` with irrational
    L^2-multiplicity.
  - An independent computation of `K_*(C*_r L^x)`. Rationally the left-hand
    side is the Baum--Connes Chern character sum, over conjugacy classes of
    finite-order elements `g`, of `H_*(C_G(g); C)`. Khanh's acyclicity of
    `L^x` controls only the `g = 1` summand. The centralizers of torsion
    elements are not controlled, and nothing in the graph computes the
    right-hand side.
  - **On the Kun--Thom actors the trace test is live.**
    `kun-thom-actor-finite-subgroup-ring-has-finitely-many-primes` confines
    `Lambda^G` to finitely many inverted primes `P(q,r,d)`. So a projection in
    `M_n(C*_r G)` with a rational trace outside `Z[1/l : l in P(q,r,d)]`
    would already refute surjectivity of `mu_r` for a Theorem E actor. On
    `L^x` no rational target exists. The difficulty is unchanged: no mechanism
    produces a projection in `C*_r G` that is not built from subgroup averages.
- **Algebraic idempotents on the Kun--Thom actors.**
  - Dead. `kun-thom-actor-finite-subgroup-ring-equals-z-inverted-p` makes the
    target exactly `Lambda^G = Z[1/P(q,r,d)]`.
  - `kun-thom-actor-algebraic-idempotents-pass-trace-test` puts the trace of
    every idempotent of `M_n(C[G])` inside it.
  - Why: push the idempotent to congruence quotients chosen by Dirichlet, so
    that the index avoids any given prime outside `P`.
  - Every spectral projection of a finite-spectrum element is such an
    idempotent.
- **Markov operators on coset spaces over Kazhdan subgroups.** Not candidates.
  - `lambda_(G/H)` is weakly contained in `lambda_G` only when `H` is amenable.
    The Theorem E subgroup and `SL_d(Z)` are infinite Kazhdan groups.
  - So their coset-space spectral projections are not elements of `C*_r G`.
  - See the artifact `research/artifacts/bc-kun-thom-trace-test-2026-09-12.md`,
    Section 3.
- **What survives on the Kun--Thom actors, with no mechanism yet.**
  - A non-algebraic gapped spectral projection of a self-adjoint
    `a ∈ M_n(C[G])` with infinite spectrum. For integral coefficients its
    spectrum has capacity at least 1 (`integral-spectra-of-small-capacity-are-finite`).
  - Its trace is the limit, over large primes `p'`, of the eigenvalue fractions
    of `a` in the congruence quotients `G/N_(p')` below the gap
    (`bc-kun-thom-gap-label-is-congruence-eigenvalue-limit`, established).
    That claim is a reduction only. The artifact's Section 4 display was corrected
    on 2026-09-20: the unnormalized matrix pairing divides the full eigenvalue
    count by the quotient order alone, with no extra factor `1/n`.
  - A refutation needs this limit to leave `Z[1/P]`. Nothing in the graph
    controls such limits.
- **Supports inside a-T-menable subgroups.** Dead.
  - `bc-kun-thom-gap-labels-on-bc-subgroups-pass-trace-test` (established;
    imports Lück--Reich arXiv:math/0402405, Theorems 3.22 and 5.1, quoted from
    the extracted text). If `a` is supported on a subgroup `H` with surjective
    assembly, the gapped projection's trace lies in `Lambda^H`, inside `Z[1/P]`.
  - This rules out Borel, unipotent and lamplighter supports, corner blocks
    `E_2(F_q[x_1^(+-1)])` (which act properly on products of trees),
    `SL_2(Z)`, and finite products of these. These are exactly the test
    operators that can actually be computed.
  - So a refuting `a` needs support generating a subgroup that lies in no
    subgroup with surjective assembly, for example one containing `SL_3(Z)`.
- **Congruence numerics.** Infeasible. For `(q,r,d) = (2,3,3)` and `p' = 3`
  the quotient index is `168 · 60480^13 · 5616`, about `10^68`. See
  `research/artifacts/bc-gap-label-subgroup-support-2026-09-12.md`, Section 4.
- **Extension permanence is no shortcut.** Meyer, arXiv:2508.05726 (abstract
  read, not imported), shows that the Chabert--Echterhoff hypotheses cannot be
  weakened to Baum--Connes for the normal subgroup alone.
- **Ghost projections (Higson--Lafforgue--Skandalis).** Dead.
  - Route `bc-counterexample-via-ghost-projection`, invalidated by
    `reduced-group-algebras-contain-no-nonzero-ghosts`.
  - The entries of an element of `M_n(C*_r G)` are constant along right
    translates, so it contains no nonzero ghost. The HLS witness needs
    coefficients.
- **Exact-crossed-product reformulation.** See
  `bgw-trivial-coefficient-agreement-is-open`.
  - After the Buss--Echterhoff--Willett erratum it is open whether
    `C ⋊_(E_M) G = C*_r G`.
  - So the confirming examples of the reformulated conjecture say nothing
    about this root.
  - A K-theory defect of the quotient `C*_(E_M) G -> C*_r G` would refute one
    of the two conjectures at trivial coefficients. No mechanism controls it.
- **Module quotients over a non-exact group.** Live route
  `bc-counterexample-via-module-k-inexactness`.
  - `k-inexact-module-triple-refutes-trivial-coefficient-bc` (established) runs the
    Higson--Lafforgue--Skandalis chase on
    `C_0(V^ \ W^perp) ⋊_r G -> C*_r(V ⋊ G) -> C*_r((V/W) ⋊ G)`. It uses the
    Chabert--Echterhoff transfer and half-exactness of `K^top`
    (`amenable-kernel-bc-transfer-and-ktop-half-exactness`).
  - A middle-term K-defect refutes the conjecture with trivial coefficients for `V ⋊ G`
    (surjectivity) or for `(V/W) ⋊ G` (injectivity).
  - Fences:
    - `split-quotients-give-exact-reduced-crossed-products`: module splittings, finite
      quotients and co-amenable sections are exact, while permutational wreath quotients
      `F_p wr G -> F_p wr_(G/H) G` escape;
    - `module-dual-actions-have-no-wandering-open-sets`: no proper open orbit, so no
      transplanted ghost;
    - `window-defect-forces-module-triple-inexactness`: a sufficient C*-criterion, a
      local-to-global gluing defect of an algebraic subshift.
  - Open input: `some-nonexact-group-has-a-k-inexact-module-triple`.
- **Torsion-free trace defect.** Live route
  `bc-counterexample-via-torsion-free-trace-defect`.
  - A projection over `C*_r Γ`, for torsion-free `Γ`, with non-integer trace lies outside the
    assembly image (`assembly-image-traces-are-integral-for-torsion-free-groups`,
    established).
  - Open input: `torsion-free-matrix-trace-defect-exists`. The ex-kadison-kaplansky lane shows
    it is equivalent to `kadison-kaplansky-counterexample-exists`; those links are recorded on
    main as unreviewed.
  - Complementary to the module route: it needs a spectral gap with fractional mass, not
    non-exactness.
- **Expander-cluster gap labels at the Bernoulli coefficient.** Dead (2026-09-17,
  `delocalized-gapped-bernoulli-kernels-vanish-at-marked-expanders`, established, unreviewed).
  - The recipe: over a torsion-free expander host, find a gapped `a ∈ M_k(C*_r(F_p wr_G G))` whose kernel is the
    normalized constants on isolated marked clusters. Its Haar trace would be `Σ_n p^(-|N_n|)`, outside `Z[1/p]`, and
    item 7 of `bernoulli-bc-splits-into-host-and-cylinder-comparison` would refute assembly for `F_p wr_G G`.
  - Where it dies: at the gap. Theorem K shows that a gapped operator whose kernel diagonal tends to `0` along the marked
    expanders has vanishing tree-boundary restriction. Theorem D
    (`hls-ghost-class-never-lifts-to-the-bernoulli-full-shift`) then makes it invertible at `x_n` for large `n`.
  - Forced property for any surviving gapped witness: kernels at the marked expanders are eventually zero, or localized
    with diagonal bounded below and seen by `∂Y ⊆ T_cnd`, where Baum--Connes holds. A Haar-trace defect needs a
    rank-invisible virtual class, but the September 20 product-trace theorem
    rules out Haar detection of that remainder too.
