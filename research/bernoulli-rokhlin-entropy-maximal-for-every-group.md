---
rg: 2
id: bernoulli-rokhlin-entropy-maximal-for-every-group
kind: claim
title: Every uniform Bernoulli shift over every countable group has Rokhlin entropy equal to its base entropy
refuted_by:
  - tester-host-has-zero-rokhlin-entropy
  - leavitt-units-have-zero-rokhlin-entropy-supremum
distinct_from:
  gottschalk-surjunctivity-conjecture: that is surjunctivity of every group; this is a measurable entropy statement that implies it through strict-automaton-lowers-bernoulli-rokhlin-entropy, and no converse is known.
  every-group-has-positive-rokhlin-entropy-action: that asks for one positive-entropy free ergodic action per group; this asks for maximal uniform Bernoulli entropy per group. Per group the first is not known to give the second, but over all groups they are equivalent through positive-rokhlin-everywhere-gives-maximal-bernoulli-entropy and maximal-bernoulli-entropy-everywhere-gives-positive-rokhlin.
artifacts:
  - research/artifacts/gottschalk-rokhlin-entropy-route-2026-09-12.md
---
**REFUTED (2026)** by `tester-host-has-zero-rokhlin-entropy`: every Bernoulli shift over the host `U` has Rokhlin
entropy `0`. The text below was written while this was open.

For every countably infinite group `G` and every finite alphabet `A`
with `|A| >= 2`,

    h^Rok_G(A^G, uniform product measure) = log |A|.

By `bernoulli-rokhlin-deficit-has-a-finitary-witness`, this is the finite
information inequality

    H(psi(x|_E)) + H( x(1) | (psi((x(fe))_e))_(f in F) ) >= log |A|

over all finite sets `E, F` in all groups and all functions `psi`, with `x` iid
uniform. Every alphabet `A^k` is again an alphabet, so amplified bases are
included. The claim implies Gottschalk's conjecture
(`gottschalk-via-maximal-bernoulli-rokhlin-entropy`) and Kaplansky's direct
finiteness conjecture over finite fields.

## Attempts

* **Sofic groups.** Sofic entropy of a Bernoulli shift equals its base entropy and
  bounds from below the Shannon entropy of every generating partition. This is
  recorded as context only. It uses the finite models of Gromov--Weiss and says
  nothing about nonsofic groups.
* **Model-free lower bounds.** Every lower bound for Bernoulli Rokhlin entropy known
  to this lane uses finite models or Folner sets. The per-site window entropy that
  works over amenable groups is not an invariant over nonamenable ones
  (`window-entropy-deficits-are-not-isomorphism-invariant`).
* **Restriction to an amenable subgroup.** For infinite amenable `Lambda <= G`,
  `bernoulli-rokhlin-maximality-passes-to-subgroups` gives only
  `h^Rok_G(L^G) <= h^Rok_Lambda(L^Lambda)`. The reverse inequality would settle
  every group containing an element of infinite order. Information about the
  coordinates of one coset can spread over the other cosets, and no density along
  `G/Lambda` is available. Dead as stated.
* **Linear witnesses.** For `k = 1` and prime `q`, a nonzero linear `psi` is
  uniform, so any deficit witness is nonlinear. This narrows the search and proves
  nothing.
* **Seward's per-group theory.** It is now imported as
  `seward-per-group-rokhlin-entropy-of-bernoulli-shifts`, read verbatim from
  arXiv:1501.03367v4:
  * `h^Rok_G(L^G) = min{H(L), h_sup(G)}`, so for `G` this claim is INF(G):
    `h_sup(G) = infinity`;
  * `(for all G, POS) => (for all G, INF)`;
  * so this claim is equivalent to `every-group-has-positive-rokhlin-entropy-action`
    (two routes).

  This also makes INF closed under subgroups and directed colimits, by
  `bernoulli-rokhlin-maximality-passes-to-subgroups` and
  `bernoulli-rokhlin-deficit-has-a-finitary-witness`. Per group, POS is not known
  to imply INF, and no lower bound is known for any nonsofic group.
* **One group suffices.** `rokhlin-maximality-on-tester-covers-every-group` shows
  that the fixed tester host decides this claim.
* **Localization (2026-09-12).** `sofic-radical-localizes-bernoulli-deficit-witnesses`:
  every witness has two points that differ by a sofic-invisible element of the
  subgroup it generates. The proof is a direct count on permutation models:
  - it reproves maximality over sofic groups without sofic entropy;
  - it forces every deficit into a nonsofic subgroup;
  - over a Kun--Thom wreath, a witness must fold on lamps.

  On a simple nonsofic host it constrains nothing beyond that.
* **Simple Kazhdan hosts.** `rokhlin-maximality-via-fg-simple-kazhdan-hosts`
  reduces this claim to `bernoulli-rokhlin-maximal-on-fg-simple-kazhdan-groups`,
  by the container embedding and subgroup heredity.
* **Window filters and mechanism audit (w5-inf-c, 2026-09-12).** Three proved constraints on a
  deficit witness `(k, E, F, psi)`, all from Shannon inequalities:
  - `bernoulli-deficit-windows-need-a-non-maximal-difference-subgroup`: if `<E E^-1>` is finite or
    Rokhlin-maximal, then `Phi >= log q`. So windows with `|E| <= 2` never witness, and every
    witness window has an infinite, nonsofic, non-maximal difference subgroup, whatever `F` is;
  - `bernoulli-witness-information-is-bounded-by-code-reads`: if `m` codewords read the site, then
    `Phi >= log q / m`;
  - `self-copy-host-rokhlin-deficits-need-unbounded-windows`: on a host with `h_sup ∈ {0, ∞}`, such
    as the binary Leavitt unit group or Thompson's `V`, one deficit gives Rokhlin entropy `0` for
    every Bernoulli shift, through configurations of arbitrarily small value and unbounded windows.

  Audit (artifact Section 4). Each candidate mechanism reduces to a landed barrier or to this claim:
  - cost and ℓ²-Betti numbers are weak-equivalence invariants
    (`weak-invariants-give-no-bernoulli-rokhlin-lower-bound`);
  - ergodic decomposition is trivial on Bernoulli shifts, and Koopman data do not depend on the base;
  - induction from a subgroup needs co-amenability. Restriction and co-induction give only upper
    bounds, and co-induced Bernoulli is Bernoulli, so that lower bound is this claim itself.

  Where it dies: a lower bound on `Phi` uniform in the read degree `m`. That needs an averaging over
  codewords beyond subadditivity, the Rokhlin-level analogue of
  `injective-ca-random-order-transport-is-dominated`, and the only known averaging counts on finite
  models. Artifact `research/artifacts/rokhlin-window-localization-and-read-bound-2026-09-12.md`.
* **Random-order transport and the codeword Følner count (w7-inf-uniform, 2026-09-12).** Target: a bound on `Phi`
  uniform in the read degree `m`. Not found. Proved, on every group:
  - `rokhlin-window-random-order-transport-identity`: `I(x(1); y_F)` equals a sum of conditional informations into the
    single output `y_1` along an i.i.d. order. So this claim is `rokhlin-window-transport-is-dominated` (two routes), and
    domination with any constant `C` gives `rho_q(G) >= log q / C`, which is INF on a self-copy host;
  - `bernoulli-window-codeword-folner-ratio-bound`: `Phi >= log q / lambda(F)` with `lambda(F) = inf_S |SF|/|S|`, so
    `Phi >= log q` when `<F F^-1>` is amenable, whatever `m` is;
  - domination on reading sunflowers and for affine `psi` over a field on every incidence pattern (all `k`, extending
    the linear-witness bullet above); a noncancellative star with a pointer code has `Phi -> 0`, so a proof must use
    right cancellation;
  - via Seward's upper bound as quoted in Alpeev (arXiv:1705.08559, Theorem 1.1), this claim is equivalent to
    random-past entropy `>= k log q` for every generating partition. Copy codes have random-past entropy exactly
    `k log q` on every group.

  Where it dies: every proved domination instance, CA or Rokhlin, ends with a count over a finite index set closed under
  the codewords with ratio `1` (Følner sets, a finite subgroup, permutation models). The identity and the per-term
  bounds use no finite model. Finite truncations of the random-order chain rule pay a boundary term that is a fixed
  fraction over nonamenable groups, and the order has no infinite form. A counterexample family needs `m` and
  `lambda(F)` unbounded, a nonlinear `psi`, non-reading codewords or overlapping windows, and a non-maximal difference
  subgroup; none is known. Artifact `research/artifacts/rokhlin-window-random-order-transport-2026-09-12.md`.
* **Zero-or-full per copy, and the host order (w7-rokhlin-dichotomy, 2026-09-12).** Proved on the lane's derivation
  and held open (artifact `research/artifacts/rokhlin-supremum-dichotomy-on-leavitt-units-and-v-2026-09-12.md`):
  - `bernoulli-per-copy-rokhlin-entropy-is-zero-or-full`: `h^Rok((A^k)^G) = min{k log q, h_sup(G)}`, so `rho_q(G)` and
    `inf Phi` are `0` or `log q` on every group. A floor with any `c > 0`, domination with any constant `C`, or
    reverse restriction with any constant loss from an INF subgroup is already INF(G). So the self-copy hypothesis in
    Corollary 2 of the random-order artifact is unnecessary, and no quantitative relaxation is a weaker target;
  - the Corollary A1 hypotheses decide nothing, since every group embeds in an A1 host (Proposition 3.1);
  - `V <= U` makes the positive side cheapest on `V`. The missing inequality is recorded OPEN as
    `thompson-v-bernoulli-window-values-have-a-positive-floor`, implied by soficity of `V`;
  - local sources give no lower bound for any nonsofic group (Seward, arXiv:1805.08279, as recorded on
    `every-group-has-positive-rokhlin-entropy-action`). Each positive mechanism tried points upward or is
    base-independent (artifact Section 4).
* **Loop firewall for domination (w7-inf-cancellative, 2026-09-12).** This is
  `cancellative-incidence-patterns-do-not-force-domination`, held OPEN pending verification by w4-vf-positive-b.
  - A shared-pointer parity gadget has every feature of the counterexample list above except that it is not a group
    pattern. It satisfies both cancellation laws, is realized in a finite loop, and has
    `Phi <= (log2 k + 1 + 1/k)/k -> 0`.
  - No group realizes it, because `(1 + delta)(1 + delta + delta^2) = 0` in `F_2[G]` for the pointer shift `delta`.
    So a proof of `rokhlin-window-transport-is-dominated` must use associativity through translation invariance.
  - Counting on the closed finite loop gives domination on average over sites, not at `o`. So the finite-model step
    and the translation step are separate inputs.

  Where it stops: in a group, a shared-pointer gadget needs `sum_(K') kappa` to be a unit of `F_2[K]` for the
  stabilizer `K` of the pointer set `P`. If the code XORs all value inputs, that forces `|E_val| <= |P|`. Artifact
  `research/artifacts/right-cancellative-pattern-firewall-2026-09-12.md`.
* **Operator-algebra transplant of the localization count (a-gs-pull-6, 2026-09-17; DEAD).** The attempt was to run
  Step 3 of `research/artifacts/bernoulli-deficit-witness-localization-2026-09-12.md` on tracial finite-dimensional
  models `U_g in U(n)` instead of permutation models. Three dictionaries were tried, and each dies at a named step.
  - *Classical field on a frame.* Step 3 needs the code variables `Z_u` to commute and to have the law of `psi(x|_E)`,
    so the transported coordinate projections `U_g e_i U_g^*` must almost lie in one masa `D_n`. The exact identity
    `sum_i ||U e_i U^* - E_D(U e_i U^*)||_2^2 = (1/n) sum_i (1 - sum_j |U_ji|^4)` (normalized trace) shows that the
    total commutation defect is small only when the doubly stochastic matrix `|U_ji|^2` is near a permutation. By
    `diagonal-normalizer-rigidity` the model is then a monomial model. By
    `block-monomial-hs-models-sofic-mod-amenable-soft-kernel` it separates only what permutation models separate, so
    the count sees exactly the sofic radical, as in Theorem 1. Getting such frames for every hyperlinear group is
    `hyperlinear-groups-admit-masa-normalizing-microstates` (OPEN, equivalent to Q3.4). On the Kun–Thom wreath and on
    the Leavitt units, no frames exist.
  - *Fermionic (CAR) field.* For `q = 2`, letters become occupation numbers of modes `U_v delta_p`, and a Bogoliubov
    transport gives von Neumann entropy `n log 2`. Second quantization is functorial only for the one-particle map,
    which is linear. A witness `psi` must be nonlinear (linear codes are never witnesses). A nonlinear `psi` needs
    occupation numbers of distinct transported modes to commute, which forces pairwise orthogonal or equal modes on the
    chart. This returns to the monomial frame of the previous item.
  - *Model-free W*-invariants on the reduced hosts.* By Proposition 5 of the localization artifact, the hosts are fg
    simple Kazhdan groups, which are icc and w-rigid. There Popa's strong rigidity (Invent. Math. 165 (2006); statement
    not re-read at source in this lane) turns an isomorphism `L^inf(q^G) x| G ~= L^inf(m^G) x| G` into a conjugacy of
    the shifts up to a group automorphism. So W*-classification of Bernoulli crossed products over these hosts is
    exactly `bernoulli-shift-entropy-classifies-for-every-group` restricted to them, and it provides no invariant beyond
    conjugacy. The OE and 1-cohomology invariants (cost, L^2-Betti numbers, Koopman) are base-independent. Hayes
    1-bounded entropy of the Cartan inclusion is `<= 0` (`cartan-algebras-are-strongly-one-bounded`). The conjugacy
    half of this was already recorded in Section 2 of
    `research/artifacts/popa-deformation-rigidity-and-bernoulli-preservation-2026-09-12.md`.

  Where it dies: every tracial count that decodes a nonlinear code needs an approximately invariant full masa, and
  frame existence is the open Q3.4 problem, not a new input. Every model-free W*-invariant over the reduced hosts is a
  conjugacy invariant, which is the problem itself. No claim was landed.
* **Stability-approximation transplant (a-gs-pull-9, 2026-09-17).** Goal: replace the permutation models of sofic
  entropy by unitary models, so that the lower bound reaches hyperlinear nonsofic groups such as `U`. The microstates
  are commuting projections whose translates commute, with Bernoulli moments, counted in normalized HS. There are
  three species.
  - *Counted.* The count is `+infinity` for every base along any amplified approximation `sigma (x) 1_m`, including
    sofic approximations of `Z` (`hs-commutative-microstate-bernoulli-entropy-is-base-blind`, ESTABLISHED). The
    mechanism rotates a swapped block microstate by the commutant `U(m)` and packs its operator-norm ball.
  - *Quotiented by an `eta`-commutant, `eta` independent of `delta`.* This collapses to `0` on amenable groups, via
    uniqueness of embeddings of `R` (not imported verbatim).
  - *Diagonal.* This is sofic entropy, and it exists only if the Bernoulli action is sofic
    (`coherent-bernoulli-actor-tables-are-cartan-soficity`).

  Where it dies: the multinomial bound `h_Sigma <= H(P)`. The invariant responsible is the volume of the commutant of
  `sigma(G)`. What survives is a tied-tolerance orbital count, `eta(delta) -> 0`, which needs `U` hyperlinear,
  `L(Z_q wr U)` Connes-embeddable, the multinomial bound, and a `log q` lower bound. These are four prerequisites that
  can fail separately, and the last two pull against each other. Artifact
  `research/artifacts/stability-approximation-transplant-to-bernoulli-rokhlin-2026-09-17.md`.
- **Shared-pointer gadgets in groups: dead on every host (swarm-0917-w4-pull-gs-2, 2026-09-17).** This kills the
  firewall's Section 8 lead (a partial XOR, or a large stabilizer `K` with a unit `sigma`) for split gated diagonal
  codes. It holds on every group, including hosts whose group ring is not directly finite, such as Leavitt units.
  - Codewords sharing one pointer set lie in one coset of a finite stabilizer. A decoder that uses only codewords of
    one gadget therefore lives in `F_q[cK]`.
  - Projecting `σ(T c) = 1` onto the `F_q[K]` component of the free module makes `T` a two-sided unit.
  - So every gadget decodes through the same codewords, `supp T^{-1}`, and the coupon-collector amplification of
    Theorem A vanishes. We get `P(d_i = 1) <= P(i ∈ I_{J_1})` without global direct finiteness.
  - Invariant: unit-ness of the value functional. The step where it dies is the coset projection.
  - Survivors need a non-unit left-invertible `T_i`. Both `T_i` and each decoder must generate, after translation, a
    subgroup whose algebra is not directly finite, and decoders must mix codewords with different pointer sets.
  - See [[coset-local-decoders-force-gated-domination]] and
    `research/artifacts/coset-local-decoders-gated-domination-2026-09-17.md`.
- **Inverter via minimal counterexample: Bernoulli-field point models (swarm-0917-w5-pull-gs-2, 2026-09-17).
  Gives a decomposition, not a proof.**
  - [[bernoulli-field-rank-failure-gives-rokhlin-deficit]] (ESTABLISHED, unreviewed) says: if some skew group ring
    `K_0 ⋊ G` over an invariant subfield of `k(x_{g,i})` (shift action) has `AB = I_d` with `r < d`, then
    `h^Rok_G((F_q^{m+d})^G) < (m+d) log q` for large `q`, so not INF(G).
  - Mechanism: evaluate the variables at iid finite-field points. The matrices become equivariant local codes that
    are exact off a defect set of density `<= C/q` (Schwartz–Zippel). Site labels `(ω(1), (Bξ)(1), ξ(1) on defects)`
    generate, at cost `(m+r) log q + o(log q)`.
  - Decomposition of this claim: INF(G) ⇒ every Bernoulli-field skew ring over `G` is stably finite ⇒ KAP(G).
    - Inverting at the tester host: a Bernoulli-field rank-condition witness over `U = L_(F_2)(1,2)^×` refutes this
      claim.
    - Positive side: any proof must establish random-coefficient direct finiteness of `F_p(x_g) ⋊ G` in every
      characteristic `p`.
  - Where it dies as a counterexample search: no rank-condition failure over any Bernoulli field is known. The
    method needs a trivial cocycle (the ternary summand `S_-` is twisted, so it is not covered) and a Bernoulli
    point measure.
