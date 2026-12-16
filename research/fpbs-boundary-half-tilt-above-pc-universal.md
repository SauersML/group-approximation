---
rg: 2
id: fpbs-boundary-half-tilt-above-pc-universal
kind: claim
title: On every nonamenable Cayley graph some quasi-invariant boundary with positive Radon-Nikodym growth has half-tilted susceptibility finite strictly above p_c
distinct_from:
  fpbs-worst-pair-connectivity-rate-positive-above-pc-universal: that is (K), one exponentially rare pair per radius; this is an l^1 bound on tau weighted by the positive-definite function phi_(1/2), which implies (K) with rate h/2 and is not implied by it a priori
  fpbs-two-point-some-lq-above-pc-universal: that is a finite l^q norm of tau for some q; this is a linear functional of tau weighted by a Koopman matrix coefficient, and it fails on every amenable Cayley graph for a structural reason (item 6 of the tilt claim) rather than through the l^q norm
  fpbs-hyperbolic-nonunimodular-critical-l2-gap: that is the strict gap p_c < p_(2->2) on two classes; this kernel sits below the l2 gap (it follows from p_c < p_(2->2) whenever a boundary with pi_nu weakly contained in the regular representation and positive Radon-Nikodym growth exists) and is asked on every nonamenable Cayley graph
  fpbs-boundary-tilted-susceptibility-kernel: that proves the framework, the implication to (K), the tree values and the amenable kill; this is the open universal statement the framework reduces to
  fpbs-stationary-boundary-half-tilt-dies-on-amenable-lamplighter: that kills stationary boundary inputs for [BT] on an amenable lamplighter and proves the ceiling p^nu_t <= exp(-h/2); this is the open universal statement
---

**ESTABLISHED (2026-12-16)** by `fpbs-boundary-half-tilt-from-operator-threshold`. OpenAI proved that `p_c` lies strictly below the `l2` operator threshold on every nonamenable Cayley graph (`fpbs-operator-threshold-exceeds-pc`). The Poisson boundary of the lazy walk then has the two properties, with `chi^nu_(1/2)(p) <= ||T_p||_(2->2)` and `h_nu >= 2 log(1/r)`, where `r` is the norm of the lazy walk. **What this changes for us:** [BT] is a theorem, but no longer a way to `p_c < p_u`, because its proof uses a stronger theorem. The text below was written while it was open.

**Statement ([BT]).** Let `G = Cay(Gamma,S)` be a Cayley graph of a finitely
generated nonamenable group. Then there are a standard Borel `Gamma`-space `Z`
and a quasi-invariant probability `nu` on it with the following two properties:

- `nu(h_nu > 0) > 0`;
- `p_c(G) < p^nu_t(G)`, that is, `chi^nu_(1/2)(p) < infinity` for some `p > p_c`.

The notation is that of `fpbs-boundary-tilted-susceptibility-kernel`.

**What it gives.** By item 3 of `fpbs-boundary-tilted-susceptibility-kernel`,
[BT] gives kernel (K) with `gamma >= h/2`, and hence `p_c < p_u`. The route is
`fpbs-worst-pair-rate-via-boundary-half-tilt`.

**Evidence and calibration.**

- *True on trees.* On `T_d` with the visual measure,
  `p^nu_t = (d-1)^(-1/2) > p_c` (item 5).
- *Below the l2 gap.* Item 4 gives `p_(2->2) <= p^nu_t` whenever
  `pi_nu ≺ lambda_Gamma`. So [BT] holds on every class with `p_c < p_(2->2)`
  for which such a boundary with positive Radon–Nikodym growth is available.
  - On hyperbolic groups, the Gromov boundary with a Patterson–Sullivan or
    harmonic measure is such a boundary (recalled, not imported).
  - For harmonic measure on any nonamenable group, weak containment comes from
    Zimmer-amenability of the Poisson boundary together with Kuhn's theorem, and
    positive growth comes from positive Avez entropy (recalled, not imported).
- *False on amenable groups.* Item 6 shows `p^nu_t = p_c` on every amenable
  Cayley graph with `gr > 1` and `p_c < 1`, for every boundary with positive
  Radon–Nikodym growth, even with a fully explicit boundary where every
  structural property is present. So any proof must use nonamenability of
  `Gamma`, or a property of `nu` that the Cauchy law on
  `BS(1,2) x Z` lacks, such as stationarity.

**Where it is hard.** The candidate class is groups where the gap is known only
through cost (Lyons' fixed-price-above-one groups), which have no hyperbolic or
nonunimodular structure. The natural candidate there is the Poisson boundary of
simple random walk. [BT] for it asks that the two-point function, weighted by
the Harish-Chandra-type function `phi_(1/2)(y) = <pi_nu(y)1,1>`, be summable
just above `p_c`.

## Attempts

1. **Transfer of Hutchcroft's nonunimodular proof (2026-09-18,
   swarm-0917-w9-w9-bs-follow; OPEN).**
   - *Idea.* Hutchcroft proves `p_c < p_c(lambda) <= p_t` for nonunimodular
     transitive groups (arXiv:1711.02590v3, Theorem pcpt). Items 1–2 of the
     tilt claim reproduce his structural inputs on boundary cocycles:
     - the tilted mass transport;
     - the duality `lambda <-> 1-lambda`;
     - log-convexity.
   - *Failure.* The transfer cannot use only these inputs. On `BS(1,2) x Z` with
     the Cauchy law they all hold, yet `p^nu_t = p_c`.
   - *Where it breaks.* A `zeta`-independent cocycle is trivial (rigidity
     remark). So the layers of `log Delta` move with the root. Hutchcroft's
     supermultiplicativity along layers would need bounds uniform over the orbit
     of `zeta`, while mass transport controls only `nu`-averages.
   - *What survives.* A transfer that also uses stationarity or harmonicity of
     `nu`, or a fibre-uniform estimate that fails for the Cauchy law, is not
     killed.

2. **Stationary boundaries (2026-09-18, swarm-0917-w10-w10-bs-last1; OPEN).**
   Established node:
   `fpbs-stationary-boundary-half-tilt-dies-on-amenable-lamplighter`.
   - *Kill.* On the amenable group `(Z/2 wr Z) x Z`, the limiting-lamp law of
     a drifted switch-walk-switch walk has all of the following:
     - it is `mu`-stationary, quasi-invariant, and the hitting law of the walk;
     - `Delta` is the Doob density;
     - `I(X_n;Phi)` grows linearly;
     - `nu(h_nu >= (log 2)/12) > 0`.

     Yet `p^nu_t = p_c`. So the survivor "stationarity or harmonicity of `nu`"
     from attempt 1 is removed. The class it removes is the Cauchy inputs plus
     stationarity, hitting law, linear information and the Doob density.
   - *Ceiling.* On every Cayley graph, `nu(h_nu >= h) > 0` implies
     `p^nu_t <= exp(-h/2)`, from `kappa_p(n) >= p^n`. This is sharp on `T_d`. So
     a witness of [BT] needs `h^*(nu) < 2 log(1/p_c)`. For stationary `nu`, the
     ceiling is bounded through `limsup I(X_n;Phi)/(L n)`.
   - *What survives.* A proof must use nonamenability of `Gamma` itself, for
     example `rho < 1` together with `pi_nu ≺ lambda` and a spectral gap
     estimate. Stationarity for a *symmetric* `mu` is not covered: on
     `Z/2 wr Z^3` the unfrozen window is not an interval.
2. **Fibre-uniform survivor of Attempt 1 (2026-09-18,
   swarm-0917-w10-w10-bs-follow, entropy-measure; DEAD for that class).**
   - *Proved* (`fpbs-boundary-cocycle-heights-markov-rare`, established): on
     every group, for every `nu`, `nu(Delta(o,y) >= M) <= 1/M`. Hence:
     - `h_nu <= log gr` a.e., which is sharp on `T_d`. So [BT] certifies a
       worst-pair rate of at most `(log gr)/2`.
     - Every `zeta`-independent height valid on a `delta`-fraction of fibres
       is at most `log(1/delta)`.
     - `k` fibre-uniform layer steps of height `n` hold jointly on at most
       `e^(-kn)` of the fibres.
   - *Where it dies:* at the step "choose a vertex at height `n` on a fixed
     fraction of fibres, then concatenate". The invariant is the
     Radon–Nikodym mass `int Delta d nu = 1`.
   - The obstruction holds on `T_d`, where [BT] is true. So the whole class of
     fibre-uniform transfers is dead on every group, and nonamenability cannot
     rescue it.
   - *Survivor:* `zeta`-dependent layer sets `L_n(zeta)`. These concatenate
     exactly through the cocycle, but by item 4 they must spread over at least
     `delta e^n` vertices. Combined with the stationary-boundary calibration of
     swarm-0917-w10-w10-bs-last1, a transfer must work with random layer sets
     and use nonamenability of `Gamma` directly.
2. **Orbit-uniform half tilts are Schur tests (2026-09-19,
   swarm-0917-w14-w14-bs-last1; obstruction, ESTABLISHED as
   `fpbs-orbit-uniform-half-tilt-bounds-connectivity-operator`).**
   - *Mechanism.* Write `X_p(zeta) = sum_y tau_p(o,y) Delta_zeta(o,y)^(1/2)`,
     so `chi^nu_(1/2) = int X_p d nu`. The cocycle factorises
     `psi_zeta = Delta_zeta(o,.)^(1/2)` into an eigen-majorant:
     `T_p psi_zeta = psi_zeta · X_p(.^(-1) zeta)`. The Schur test then gives
     `||T_p||_(2->2) <= sup_g X_p(g zeta)`. Also `||X_p||_(L2(nu))^2 >=
     sum_y tau_p(o,y)^2`.
   - *Invariant.* `sup_(g in Gamma) X_p(g zeta) >= ||T_p||_(2->2)` for a.e.
     `zeta`, and `||X_p||_(L2(nu)) >= ||tau_p(o,.)||_2`.
   - *Class killed.* Every proof of [BT] that bounds `X_p`, at some
     `p >= p_c`, uniformly along one `Gamma`-orbit. This covers the
     fibre-uniform escape left open by Attempt 1, and any `L^infinity(nu)`
     bound. It also covers arguments bounding `X_p` in `L2(nu)` at some
     `p > p_c`.
   - *Where every member dies.* At the step that produces the orbit-uniform
     bound. That step already proves `||T_(p_c)|| < infinity`, which is
     `fpbs-nonamenability-bounds-critical-connectivity-operator` and implies
     `p_c < p_(2->2)` and `p_c < p_u` without [BT]. The `L2(nu)` version
     proves `p_c < p_2`, which gives `p_c < p_u` without [BT].
   - *Radial inputs.* The pointwise form `tau_(p_c)(o,y) <= gr^(-|y|/2)` of
     Hutchcroft's exponential-growth bound (recalled) cannot give even the
     `L2(nu)` version for any `nu`, because `sum_k gr^(-k)|S_k| = infinity`.
   - *Shape forced on the window.* If `p_c = p_(2->2)` on some
     graph where [BT] holds, then on `(p_c, p^nu_t)` the function `X_p` is in
     `L1(nu)` but unbounded on almost every orbit. If moreover `p > p_2`, it is
     not in `L2(nu)`.
   - *What survives.* Only genuinely averaged `L^r(nu)` arguments with
     `1 <= r < 2`, for example non-uniform uses of stationarity. The positive
     side, item 6, shows that an orbit-uniform bound at `p_c` with
     `max_s ess sup Delta(o,s) < infinity` propagates above `p_c` by a
     truncated Russo–BK Riccati comparison. By the invariant, though, this is
     never cheaper than critical l2.
