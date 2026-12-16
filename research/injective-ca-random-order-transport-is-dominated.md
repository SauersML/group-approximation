---
rg: 2
id: injective-ca-random-order-transport-is-dominated
kind: claim
title: The random-order decoder transport into one output site of an injective automaton is at most that site's entropy
refuted_by:
  - some-group-is-not-surjunctive
distinct_from:
  injective-ca-images-have-full-single-site-entropy: that is the site-entropy bound itself; this is an information inequality among transport terms, equivalent to it through the transport identity, which splits log |A| into |N| averaged conditional mutual informations.
  every-injective-ca-has-uniform-single-site-output-law: that asks for a uniform site law with the output alphabet equal to the input alphabet; this is the domination form of the entropy bound for any output alphabet.
artifacts:
  - research/artifacts/random-order-decoder-transport-2026-09-12.md
---
**REFUTED (2026)** by `some-group-is-not-surjunctive`: by `injective-ca-random-order-transport-identity` this
statement is equivalent to `injective-ca-images-have-full-single-site-entropy`, which is false. The text below was
written while this was open.

For every group `G`, finite alphabets `A`, `B`, injective automaton `kappa : A^G -> B^G` with left-inverse
memory `N` containing `e`, `y = kappa(x)` with `x` uniform, and i.i.d. order labels `U`:

    sum_(n in N) I( x(n^-1) ; y(e) | y(n^-1 N ∩ past(e)), U ) <= H(y(e)) .

By `injective-ca-random-order-transport-identity` the left side equals `log |A|`, so this is equivalent to
`injective-ca-images-have-full-single-site-entropy`, hence to the goal (two routes, intended cycle). It is a normal
form. It is kept because it isolates the conditionings as the whole difficulty and calibrates correctly.

## Attempts
- **Unconditioned case.** With no conditioning, domination is superadditivity of mutual information over the
  independent inputs `x(n^-1)`, and holds. The difficulty is carried entirely by the other decoder outputs of each
  input site that lie in the random past of `e` (artifact 3.1).
- **Pointwise in the order: false.** A bijective automaton on Z with `N = {0, 1}` gives output-side sum `3` bits
  against `H(y(0)) = 2` for one order realization (artifact 3.2). Any proof must average over the invariant random
  order.
- **Tree calibration.** On `Aut(T, xi)` domination holds, but the transport identity fails with ratio `2`, the
  modular function (artifact 2.1). So a strict automaton off groups is paid for by imbalance, not by violating
  domination. Neither the tree nor inertness kills this form.
- **Modular correction of the tree calibration (a-gs-modular-index, 2026-09-17).** The previous entry holds for `tau`
  and needs correcting in general (`modular-transport-imbalance-is-not-a-strictness-index`, held OPEN on its candidate-4
  step; the calibrations below were verified by all three referees).
  - The tree satisfies the Delta-weighted identity `sum_u t(u, o) 2^(b-a) = log |A|` for every injective automaton.
    The unweighted ratio `2` is only the mean of the modular function along `tau`'s decoder arrows. A strict product
    automaton has ratio `1`, and bijective shears have ratios `4/5` and `6/5`.
  - Unweighted domination fails on the tree for the bijective shear up, with `5/2 > 2`. So "domination holds" was a fact
    about `tau`.
  - Weighted domination, the form that matches the identity, fails at the skewed strict `kappa` of
    `finite-left-inverse-identity-does-not-force-balance`: `2 > 1.9056` bits. Here the tree's strictness shows up
    as a violation of domination.
  - Calibration: any argument for domination that is valid on the modular mass-transport world `Aut(T, xi) ↷ V` is refuted. That
    includes equivariance, the chain rule, Shannon inequalities, finite decoder memory and modular mass transport. A
    proof must use `Delta = 1` (or freeness) inside the domination step, not only in the identity.
  - Artifact `research/artifacts/modular-index-calibration-2026-09-17.md`, Sections 3 and 5.
- **Amenable decoder memory.** Holds when `Gamma = <N>` is amenable. That includes two-point decoder memory.
  - For `B = A`: `amenable-decoder-memory-forces-surjectivity` gives bijectivity, hence a uniform site law.
  - For `B != A`: that theorem does not apply. Count inside `Gamma` instead: `|F| log |A| <= |FN| H(y(e))`, then take
    right Folner sets of `Gamma` (w4-vf-positive-b, artifact 3.3).
- **First open case.** Three-point decoder memory with a nonamenable decoder group,
  `three-point-decoder-memory-injective-ca-are-surjective`. Domination there is a finite inequality among ten
  variables. Relations of `<N>` enter through site coincidences, and relations of the host through the encoder windows
  (corrected; artifact 3.3). No proof or counterexample is known, including the free decoder group.
- **Discarded on the way** (artifact Section 4): exactness transfer (left equivariance, no right Folner sets),
  free subrelations with the f-invariant (not generating, and a conjugacy invariant), symbol symmetrization
  (orbits break uniformity).
- **Per-term bounds reproduce subadditivity** (`transport-identity-gives-reciprocal-memory-entropy-bound`). Bounding
  each term by `H(y(e))` gives `H(y(e)) >= (log |A|)/|N|`. That is the elementary bound
  `log |A| <= H(y|_N) <= |N| H(y(e))`, so the identity adds nothing at that level. Domination is the constant-`1` case.
  The sharper per-term bound gives `sum_n H(y(e) | Z_n, U) >= log |A|`, which is not domination. A proof must use the
  conditionings jointly. (Corrected at the second landing: the first entry claimed the per-term bound is attained and
  that domination needs realizability beyond Shannon inequalities; attainment holds only for one order realization, and
  the impossibility was never shown.)
- **Rokhlin counterpart and the finite-model step (w7-inf-uniform, 2026-09-12).** The window form is
  `rokhlin-window-transport-is-dominated`, through `rokhlin-window-random-order-transport-identity`. In the amenable
  proof above, decoding, subadditivity and translation hold on every group; the one finite-model-specific step is a
  finite index set `F` with `|FN|/|F| -> 1`. Følner sets give it inside `<N>`, and sofic models give it on a finite
  vertex set. The Rokhlin count `bernoulli-window-codeword-folner-ratio-bound` has the same four steps. Artifact
  `research/artifacts/rokhlin-window-random-order-transport-2026-09-12.md`, Section 7.
