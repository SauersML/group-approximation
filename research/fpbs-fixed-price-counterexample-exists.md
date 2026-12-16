---
rg: 2
id: fpbs-fixed-price-counterexample-exists
kind: claim
title: Some countable group has two free probability-preserving actions of different cost
root: true
distinct_from:
  fpbs-kazhdan-positive-rank-gradient: that asks for one specific algebraic object, an infinite Kazhdan group with a positive-rank-gradient Farber chain; this is the negation of the universal goal, which such a group would establish but which other constructions could establish instead.
  fpbs-burnside-positive-upper-cost: that is the numerical statement c_n>1 for one large odd Burnside exponent; only together with fpbs-burnside-explicit-action-pair does it produce the unequal pair asserted here.
  fpbs-kazhdan-rankgradient-counterexample-reduction: that is an ESTABLISHED conditional implication, positive rank gradient in an infinite Kazhdan group would refute Fixed Price; it does not decide this claim, because its hypothesis fpbs-kazhdan-positive-rank-gradient is unconstructed.
  fpbs-kazhdan-groups-have-cost-one: that is the imported Hutchcroft-Pete theorem that every infinite property (T) group has infimal cost one, which supplies a cheap action and no second action of different cost; it is an input to one attack on this claim, not a decision of it.
artifacts:
  - research/artifacts/fpbs/creative-branches.md
  - research/artifacts/fpbs/fixed-price-percolation.md
  - research/artifacts/fpbs/counterexample-heretic-w5-2026-09-17.md
---

**Claimed by a preprint (checked 2026-12-15).** OpenAI, *A group without fixed price*, 5 October 2026, unrefereed, in
<https://github.com/openai/math>, Theorem 1.1: an amalgam of a free group of rank 100 with a direct product has one free action of cost
at least `1 + η`, for an explicit `η > 0`, and others of cost at most `1 + 99/M` for every integer `M > 100`. The statement was read here; the proof was
not checked, so this node has no citation route yet. The text below predates this.

**OPEN in this graph; the negation of `fpbs-fixed-price-universal`.** There exist a
countably infinite group `Gamma` and two essentially free
probability-measure-preserving actions of `Gamma` on standard probability
spaces whose costs differ.

This node exists because of the graph's refutation convention. A
counterexample is not a route into the universal goal; it is an ESTABLISHED
negation claim, and only when this claim is established does
`fpbs-fixed-price-universal` acquire
`refuted_by: [fpbs-fixed-price-counterexample-exists]`. Until then the goal
stays OPEN and this node stays OPEN, and neither one is evidence about the
other.

Establishing it requires an actual pair of actions with a proved strict
inequality between two costs, each of which is an infimum over all generating
graphings. An upper bound for one action and a *lower* bound for the other are
both needed; the archive's constructions supply upper bounds in abundance and
essentially no lower bounds above the universal value one.

Any witness is heavily constrained. By `fpbs-two-generator-action-cost-witness`
and `fpbs-positive-cost-two-generated-nonamenable`, a free action of cost above
one restricts to a two-generated subgroup of cost above one, so the search may
be confined to two-generated nonamenable groups. By Lyons, arXiv:1109.5418, a
group failing fixed price one has a nonuniqueness phase on every Cayley graph,
so a witness that also fails cost one would settle
`fpbs-benjamini-schramm-universal` for that group at the same time.

## Attempts

* **Property (T) with positive rank gradient** (response 4,
  `creative-branches.md` Section 4). Hutchcroft--Pete give every infinite
  Kazhdan group cost one (`fpbs-kazhdan-groups-have-cost-one`), and
  Abert--Nikolov give
  `Cost(profinite boundary action) = 1 + lim_n (d(Gamma_n)-1)/[Gamma:Gamma_n]`
  for a Farber chain. A residually finite infinite Kazhdan group with a Farber
  chain of positive rank gradient would therefore have two actions of
  different cost, with no attainment hypothesis needed since the infimum one
  already supplies the cheaper action. The conditional implication is written
  and established as `fpbs-kazhdan-rankgradient-counterexample-reduction`.
  **Where it dies:** `fpbs-kazhdan-positive-rank-gradient` is unconstructed.
  A candidate must simultaneously keep property (T), keep the profinite
  boundary action essentially free (for instance a normal chain with trivial
  intersection), and have `liminf_n dim_{F_l} H_1(Gamma_n;F_l)/[Gamma:Gamma_n]`
  strictly positive. Large homology at finitely many levels, a non-Farber
  chain, or a presentation-deficiency count supplies none of the three.
* **Large odd Burnside groups.** `fpbs-burnside-explicit-action-pair`
  constructs, for `Gamma=B(2,n)`, a Bernoulli action of cost `c_n` and a skew
  product over `Z/nZ` of cost `1+(c_n-1)/n`; these differ exactly when
  `c_n>1`, which is `fpbs-burnside-positive-upper-cost`. **Where it dies:** no
  lower bound above one is proved for `c_n`. The pressure runs the other way:
  Donoso-Echenique and Silva prove infimal group cost one for these groups,
  response 34 (`docs/fixed-price-burnside-explicit-bound.md`) proves the
  every-action upper bound `U_n` with `n(2-U_n)/log n -> 1`, and the
  routes `fpbs-burnside-low-cost-averaged-connector-target`,
  `fpbs-cap-construction-target` and `fpbs-cut-burnside-network-target` are all
  attempts to push `c_n` down to one rather than up.
* **Find a gap through the L2-Betti obstruction.** `fpbs-amen2-betti-cost-input`
  gives `beta_1^(2)(Gamma) <= C(alpha)-1` for every free action of an infinite
  group. **Dead as a source of inequality:** the bound is uniform in the
  action, so it moves both costs together and can never separate two actions
  of the same group.
* **Read a gap off a deletion algorithm.** Response 47 tested a universal
  priority-based edge-deletion rule and showed its density does not compute
  minimum graphing cost even on a group known to have fixed price one, so a
  disagreement between the algorithm's outputs on two actions is not evidence
  of a cost gap.
* **Separate costs by soficity of actions.** Kun--Thom give the residually
  finite Kazhdan group `EL_r(F_q[x^(+-1)]) semidirect SL_d(Z)` a free nonsofic
  action (`kun-thom-free-nonsofic-action`) next to its sofic ones (Bernoulli,
  profinite), so compression rigidity might have forced a different cost.
  **Dead:** `fpbs-elementary-matrix-semidirect-fixed-price-one` gives that group
  fixed price one by a commuting root-subgroup chain, so all its free actions,
  sofic or not, have cost one. A witness must lie outside every group reached
  from an infinite amenable subgroup by a chain of infinite commensurations, as
  the Burnside branch does.
* **Certify positive rank gradient of a Kazhdan group by mod-p homology**
  (lane `sw-007`, 2026-09-17,
  `docs/kazhdan-mod-p-growth-2026-09-17.md`). The Property (T) branch needs
  `d(Gamma_n)` linear along a Farber chain, and every archived certificate
  bounds `d` below by `d_p = dim H_1(-;F_p)`. **Dead for two classes of chains.**
  - `fpbs-kazhdan-no-rapid-descent`: no Kazhdan group, finitely presented or
    not, has an abelian `p`-series with rapid descent. So `RG_p = 0`, and
    derived `p`-series, power `p`-deficiency and pro-`p`-cofinal certificates
    all fail. The step where it dies: the pullback to Shalom's finitely
    presented cover is `p`-large by Lackenby's Theorem 1.15.
  - `fpbs-kazhdan-cofinal-mod-p-growth-vanishes`: for each fixed `p`,
    `d_p(N)/[Gamma:N] -> 0` along the profinite topology. So no fixed-prime
    count can make the profinite completion action cost more than one. The
    step where it dies: iterated Frattini covers and coprime descents shrink
    the support of `u` independent cocycles by Lackenby's Plotkin factor. That
    drives the support below the Kazhdan support bound `kappa^2/(4|X|)`.
    The Hadamard torsion bound on Shalom's cover rules out primes
    `p > L^(|R|/c)`, so the same holds for `d(N^ab) = max_p d_p(N)`.
  - **Survivors.**
    - A Farber chain with linear growth at one of finitely many primes that is
      not `p`-Frattini closed (each member containing a member inside its
      mod-`p` Frattini subgroup) and not a rapidly descending abelian `p`-series,
      for example Lackenby's subnormal (tau) chains.
    - On cofinal chains, generators forced by non-central chief factors of
      finite quotients of `Gamma_n`. These are twisted `H^1(Gamma_n;M)` for
      nontrivial irreducible `F_p`-modules `M`, or non-abelian crowns `S^k`
      with `log|Epi(Gamma_n,S)|` linear in the index. Neither is bounded by
      `d_p` of a subgroup of comparable index.
    - On cofinal chains, `d(Gamma_n)` exceeding the profinite rank.
* **Candidate-class audit, and finite-cost normal subgroups with positive
  rank gradient** (swarm-0917 w4 heretic, 2026-09-17). Note:
  `research/artifacts/fpbs/normal-finite-cost-rank-gradient-2026-09-17.md`.
  - *Groups with varying `l2` Betti numbers* die at the first step: Gaboriau's
    `beta_n^(2)(R_alpha) = beta_n^(2)(G)` holds for every free action, so
    every `l2` invariant gives the same bound for all actions.
    *`SL_3(Z) x F`* dies because products of infinite groups have fixed price
    one.
    *Tarski monsters* are starved, not killed. They have no finite quotients
    and no infinite normal or amenable subgroups, so no known action-dependent
    lower bound on cost applies to them.
  - The only separating machine is a cheap-action theorem against the
    Abert--Nikolov profinite identity. New instance, ESTABLISHED
    conditionally: `fpbs-normal-finite-cost-rankgradient-counterexample-reduction`.
    A finitely generated `G` with an infinite normal `N` of infinite index and
    `cost(N) < ∞`, together with a positive-gradient normal chain with trivial
    intersection, refutes fixed price.
  - Kill, ESTABLISHED: `fpbs-bounded-cost-normal-unbounded-chain-zero-rank-gradient`,
    through `fpbs-quotient-split-larger-kernel-cost-one`. The quotient-split
    cost-one theorem is extended to factor kernels `M ⊇ N`. As a result, if
    `N` has bounded action cost and `[G:G_nN]` is unbounded, then `RG = 0`,
    because the boundary action factors freely onto `lim G/G_nN`.
  - Survivors:
    - (S1) `N` has finite infimal cost but unbounded action costs, so `N`
      itself is a counterexample.
    - (S2) the chain has bounded image in `G/N`. Then the ergodic profinite
      action of `N` along `(N∩G_n)` costs at least `1 + a·RG`. This is the
      Abert--Nikolov fibred 3-manifold shape and the ergodic-restriction case
      of `fpbs-normal-subgroup-bounded-cost-fixed-price-one`.
    Next falsifiable step: decide whether `RG > 0` is possible for an
    `N`-surjective normal chain. Congruence chains in a fibred arithmetic
    3-manifold group are the test case. There the boundary action has no free
    factor onto an infinite quotient, so Theorem A' gives nothing.
* **Profinite gaps without a cheap-action theorem, and the torsion cheap
  side** (swarm-0917 w5 heretic, 2026-09-17). Note:
  `research/artifacts/fpbs/counterexample-heretic-w5-2026-09-17.md`.
  - *New gap machine, ESTABLISHED:*
    `fpbs-isomorphic-unequal-index-subgroups-rescale-gradient`. If a finitely
    generated `G` has isomorphic finite-index subgroups of indices
    `k_1 != k_2`, a Farber chain of gradient `r` in one of them induces two
    free boundary actions of `G` of costs `1+r/k_1` and `1+r/k_2`.
    Route: `fpbs-self-commensuration-gradient-gap-route`, open prerequisite
    `fpbs-self-commensurated-positive-farber-gradient`.
    **Where it dies so far:** every known member (`Z^d`, `BS(1,n)`,
    lamplighters, `Gamma(3) ltimes Z^3`) has an infinite normal amenable
    subgroup, so its Farber gradients are zero. Multiplicativity forces all
    `l2`-Betti numbers and the infimal rank gradient to vanish.
    Forcing maximal cost one by restriction and induction is circular; it
    needs the open finite-extension equality of `fpbs-finite-fiber-cost-bound`.
  - *Kill, ESTABLISHED:* `fpbs-farber-excludes-bounded-exponent-certificates`.
    A group with a Farber chain is residually finite. Its bounded-exponent
    subgroups are then locally finite (restricted Burnside). So the
    Donoso-Echenique--Silva bounded-centralizer finite-cost certificate dies
    at its hypothesis "contains an infinite finitely generated subgroup". It
    can never be played against Abert--Nikolov. Burnside lower bounds must come
    from non-profinite actions such as Bernoulli `c_n`.
  - *Expensive side unconditional for torsion groups, ESTABLISHED:*
    `fpbs-power-deficiency-torsion-profinite-cost-gap`. The residual `p`-image
    `Gamma'` of `<x,y | w_i^(p^(i+1))>` is infinite, residually finite,
    `p`-torsion and not Kazhdan. Every Farber boundary action of it costs at
    least `1 + 1 - 1/(p(p-1))`.
    Open cheap side: `fpbs-positive-gradient-torsion-group-cheap-action`, via
    `fpbs-torsion-profinite-gap-counterexample-route`.
    Next falsifiable step: a free action of such a group of cost below
    `1 + RG`. Alternatively, two Farber chains of `Gamma'` with provably
    different gradients.
