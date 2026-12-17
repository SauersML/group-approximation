---
rg: 2
id: heat-bath-walls-of-bounded-weight-always-settle
kind: claim
title: "Spins on the edges of a graph whose walls all have at least a fixed weight, with heat bath rates: exactly one stationary measure, whatever the graph is"
distinct_from:
  rare-births-let-a-current-of-walls-reach-the-root: "that is the opposite case: weights that fall towards infinity let a current through, so there is a stationary measure that is not Gibbs."
---

**In plain words.** Put a spin on every edge of a network. A place is a *wall* if the product of the spins around it is negative; walls cost energy. Can a current of walls from infinitely far away keep such a system out of equilibrium for ever? It can if walls are rarer and rarer far away (`rare-births-let-a-current-of-walls-reach-the-root`). This page shows that it can't if their weights are bounded below, with heat bath rates, on any network: the system forgets its start exponentially fast. In particular a periodic system always settles, however long the period is.

## Statement

**The model.** An infinite connected graph with bounded degrees and without loops. Spins s_e = ±1 on the edges, energy `-Σ_v J_v Π_(e at v) s_e`, J_v >= 0. A wall sits at v if the product is -1; its weight is w_v = exp(-2J_v). Each spin is in two terms, those of the ends of its edge. (An edge with only one end, such as an exit at a root, is in one term; then leave out J_v' and a' below, so β_e = 0.) Heat bath rates: with e = {v,v'} and a, a' the products of the other spins at v and v',

    c_e = ½ ( 1 - s_e tanh(J_v a + J_v' a') ).

This is the model of `rare-births-let-a-current-of-walls-reach-the-root` with other rates of the same size. Its walls satisfy (H) there: `C_c = w_v w_v'/(w_v+w_v') <= a_c min(w_v,w_v')`, a_c = 1/(1+w_v w_v').

> **Proposition (heat bath rates).** If J_v <= J for all v, there is exactly one stationary measure, and it is the only Gibbs measure. With `δ = 1 - tanh(2J)`, for every start and every finite set A of edges, `| E s_A(t) - μ(s_A) | <= 2 exp(-δt)`, s_A = Π_(e in A) s_e.

**Three remarks.**
- *All stationary measures.* The bound is the same for every start. So it fixes E s_A for every stationary measure, periodic or not, with finitely or infinitely many walls.
- *Walls alone.* The proposition is about spins. On an infinite connected graph every configuration of walls comes from spins. A stationary law of the walls lifts to one of the spins: start from any lift, average over time, take a limit point. So the stationary law of the walls is unique too.
- *Only these rates.* With the rates of `rare-births-let-a-current-of-walls-reach-the-root` a term with both ends, s_(A Δ ∂v Δ ∂v'), can appear. That case is not covered.

**The contrast.** On the trees of `rare-births-let-a-current-of-walls-reach-the-root` the same model, with the heat bath rates and w_v = r^(-α), so with J_v growing like log r, has a stationary measure that is not Gibbs. The theorem there asks for (H), and for B·Res and the weights at the outer places to be small; all this holds here, since C_c >= min(w_v,w_v')/2 and a_c <= 1. *So in this model it is necessary that J_v is unbounded.* It is not shown that J_v has to grow like log r.

## What this suggests for real spins

*This section is an explanation with counts, not a proof, and nobody except its author has checked it.*

A wall at distance r must be rarer than at the root, like r^(-E). So **each place has to know how far it is from the root**, up to a factor. With couplings that depend on the place, the couplings tell it; that is how `finite-range-allows-stationary-without-gibbs` works. In a homogeneous system, or a periodic one, only the state can. Three consequences:
1. *The knowledge must be kept in infinitely many phases.* If the pattern of tubes is written into other spins of the same system, every pattern has to be stable by itself, so it has to belong to a Gibbs state. A finite number of phases would be a finite number of tubes, and the proposition above then says what to expect.
2. *The knowledge must survive the traffic.* Each wall that passes disturbs the pattern. At distance r a given place sees a wall about every r^(d-1)/J units of time. So damage of size ρ must heal faster than new damage comes, for ever, at all places. This is the open condition of attempt 14 on the question page `bounded-couplings-allow-stationary-without-gibbs`: giant wrong droplets shrink at a rate bounded below. As far as we can see *this is the difference in principle between couplings that depend on the place and homogeneous ones.* The plan of these attempts also needs tubes and junctions whose weights leave the pattern's own equilibrium unchanged ("causal weights"). They are not built yet, so Lemmas on tubes would have to be proved again for them. That is work, but of the same kind as here.
3. *A better geometry alone doesn't help.* In the wall model with heat bath rates bounded couplings never suffice, whatever the graph is, by the proposition above. So the couplings have to be unbounded. How fast they have to grow is not shown.

### The finite range proof with a periodic pattern, step by step

*This part too is an explanation with counts, not a proof, and nobody except its author has checked it.*

Let H_P be the energy of `finite-range-allows-stationary-without-gibbs` inside a box of side P, repeated periodically, with the tubes joined at the faces.

| Step | with period P |
|---|---|
| cells, two phases, relaxation (T2, T3) | unchanged |
| the ramp, the better count, the critical inequality | unchanged, constants don't depend on P |
| entropy production at most θJ | unchanged |
| resistance finite | probably unchanged: a periodic network in dimension >= 3 is wide enough |
| **births in all, 𝐁, small against J** | **fails.** Each period adds at least P^(-C). The sum over space is infinite |

*What happens to the walls.* Inside a length ξ(P), a power of P, the current behaves as before. Beyond that, walls from outside have been replaced by walls that were born on the way, and the surplus is forgotten. In the wall model with heat bath rates `δ ≈ 2 P^(-2E)`, so everything settles in a time of order at most P^(2E). For real spins in periodic tubes we expect the same. It is not proved.

*The order of the limits decides.* First time to infinity, then P: always equilibrium. First P, then time: a current for ever. **No simulation with a fixed period, and no compactness argument over periods, can see the example.** The only trace is that the relaxation times are unbounded in P. (If they were bounded, the limit would settle too.) How fast they grow is not shown.

*A general limit* (Künsch 1984; only the end of the abstract was read): a stationary measure with the same period as H should be Gibbs. So for periodic H a counterexample would have to break the period by itself.

**Status.** Proved by hand by an AI agent on 17 December 2026, in `heat-bath-walls-of-bounded-weight-always-settle-proof`; the readings are in the review there. No human expert has read it. The method is the usual duality for spin systems (Holley and Stroock). We don't claim that the statement is new, and nobody has searched for it.
