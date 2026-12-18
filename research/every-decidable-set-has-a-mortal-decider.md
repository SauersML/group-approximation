---
rg: 2
id: every-decidable-set-has-a-mortal-decider
kind: claim
title: Every decidable set is decided by a Turing machine that halts from every finite configuration (arbitrary state, tape and head position), by fuelled iterative deepening under a sweep discipline
distinct_from:
  modular-machine-with-noncomputable-halting: that supplies a machine whose halting set is non-computable; this supplies, for a computable set, a machine with no infinite run at all, which is what locally forced halting marks need.
  modular-machine-halting-invariance: that is invariance of halting under one step, true for every machine; this is termination from every configuration, true only for machines built for it.
---

**ESTABLISHED** by the proof below (lane bh-invent-03, 2026-09-18; lane proof at the level of machine design, not
reviewed). It is presumably folklore; no priority is claimed. Background, recalled and not re-read: **Hooper** (1966)
proved the immortality problem undecidable. So mortality is not detectable in general, but it can be built in, as
here.

## Statement

Let `S ⊆ Σ*` be decidable. There is a deterministic Turing machine `D` with:
- **Mortality:** from **every** finite configuration (any state, any tape with finitely many non-blank cells, any
  head position), `D` halts after finitely many steps;
- **Correctness:** started in its initial state on input `w`, `D` halts in its accepting state iff `w ∈ S`.

## Proof

**The given decider.** Let `A` be a decider for `S`, halting from its start configuration on every `w ∈ Σ*` after
`T_A(w)` steps.

**Tracks.** `D` works on a tape with five tracks between two end markers:
- the input `w'`, never written by `D`;
- a round counter `k`;
- a fuel counter `f`;
- `A`'s work tape with one head mark;
- a status field.

**Sweep discipline.** Every state of `D` belongs to one *routine*. A routine moves the head monotonically in one
direction until it reads an end marker. It **halts rejecting** if it reads a blank or a symbol not allowed on its
track. From any configuration a routine therefore stops after finitely many steps, because the non-blank region is
finite.

**The routines.** `D`'s control graph is built from bounded routines:
- (V) validate the format: two end markers, well-formed binary counters, exactly one head mark;
- (C) copy `w'` onto the work track, place `A`'s head, and set `f := k`;
- (S) simulate one step of `A` and decrement `f`;
- (I) increment `k`.

**The program.** Start with (V) and `k := 0`. Then loop:
- **outer loop:** (I), then (C);
- **inner loop:** repeat (S) while `f > 0` and `A` has not halted;
- if `A` halted, halt with `A`'s answer; otherwise return to the outer loop.

From the initial state on `w`, `D` runs `A` on `w` with fuel `1, 2, 3, …`. So it answers exactly as `A` does, after
round `T_A(w)`.

**Mortality.** Start from an arbitrary finite configuration.
- The current routine stops, or `D` halts.
- **Inner loop.** Each pass decreases the finite fuel `f`, or `D` halts on a malformed track. So the inner loop runs
  finitely often.
- **Outer loop.** `D` never writes `w'`, and (V) has validated it, so `w'` is a genuine input word. Each round
  restarts `A` cleanly on `w'`, with fuel equal to the current `k`, and `k` strictly increases. So once
  `k ≥ T_A(w')`, `A` halts inside the round. This holds whatever finite value `k` started with.
- **Garbage never runs `A`.** The only runs of `A` are from its start configuration on a genuine input. Arbitrary
  work-track contents are only ever advanced under finite fuel. ∎

## Use: locally forced halting marks

**The coding.** In a relative-seed coding of a machine group, a *halting mark* `z(p) ∈ {0, 1}` sits on every
configuration `p`.
- It is transported exactly along steps: `z(p) = z(step p)`, via the stable-letter edges.
- It is pinned at terminal configurations: `1` at the accepting configuration, and `0` at every other stuck one.

**What forcing needs.** The mark is locally forced iff every run reaches a terminal configuration. On an infinite
run, both constant values are locally consistent. So the machine must be **mortal on all configurations**, not only
total on genuine inputs, and this lemma provides such a machine for every decidable set.

**This is where decidability of `WP(G)` enters the seed tower.** Its dual is
`relative-seeds-glue-graphs-of-groups-into-class-c`, item 3: a forced mark decides membership.

**Consequence for `aanderaa-cohen-tower-subgroups-are-decidable` (213e9e339).** For a mortal machine, the halting
set over **all** configurations is decidable: run from `p`, which terminates, and read the end state. This supplies
the open hypothesis "`H_0(M)` recursive over all configurations for a machine compiled from a decider". It needs
one condition: the modular-machine compilation must preserve mortality.

**This condition holds**, see the next section.

## The step to modular machines keeps mortality

*Added on 17 December 2026, worked out by hand by an AI agent; no second agent has read this section. The coding is the usual one of Aanderaa and Cohen.*

**Modular machines.** Fix `m`. A quadruple `(a, b, c, R)` sends `(um+a, vm+b)` to `(um²+c, v)`, and `(a, b, c, L)` sends it to `(u, vm²+c)`; here `0 ≤ a, b < m` and `0 ≤ c < m²`. For each pair `(a, b)` there is at most one quadruple. A pair of numbers stops if there is none for its last digits in base `m`. `H_0(M)` is the set of pairs from which `(0, 0)` is reached.

**The coding.** Let `D` be the machine above, changed so that it clears the tape between the end markers before it accepts, and then stops in a state `q_+`. That is one more bounded sweep, so `D` stays mortal and correct. Code letters and states by different numbers below `m`, the blank by 0. A configuration with state `q`, scanned letter `a`, left tape `u` and right tape `v` (digits in base `m`, the cell next to the head is the last digit) has the two codes `(um+a, vm+q)` and `(um+q, vm+a)`. An instruction "write `a'`, go to state `q'`, move right" becomes the quadruples `(a, q, a'm+q', R)` and `(q, a, a'm+q', R)`, and with `L` for a move to the left. The result is again a code of the new configuration. So one Turing step is one modular step. Add the two *last steps* `(0, q_+, 0, R)` and `(q_+, 0, 0, R)`. They lead from the empty tape in the state `q_+` to `(0, 0)`, which stops, since 0 isn't a state. So for a code of a start configuration on `w`, `(0, 0)` is reached iff `w ∈ S`.

**Claim.** This modular machine `M` stops from every pair in `N²`. So `H_0(M)` is decidable.

*Proof.* A pair whose last digits aren't one letter and one state stops at once.
- *Last steps.* Count the digits that are states, in both numbers together. A Turing step keeps this count, and a last step lowers it by one. So in each run there are only finitely many last steps.
- *Turing steps.* Suppose from some time on there are only Turing steps, and infinitely many. Call every digit *junk* that isn't a letter, except the state at the head. If a junk digit is ever scanned, the last digits are a state and a digit that isn't a letter, and `M` stops. So no junk digit is ever scanned. Replace them all by 0: the steps stay the same, and we have an infinite run of `D` from a configuration with finitely many non-blank cells. This contradicts mortality.

To decide `H_0(M)`, run `M` until it stops, and look whether it stopped at `(0, 0)`. ∎ (In pairs of integers a negative entry stays negative, so such pairs never reach `(0, 0)`.)

## Scope correction (2026-09-18, after `modular-machine-mortality-at-infinity-is-uniform`, d03fdfb06)

**What mortality forces.** It forces the halting marks on the **genuine** sheet, the configurations anchored at a
seed origin. That is (S1) and nothing more.
- **Seedless limit points.** These run the `m`-adic extension of the machine. By compactness that extension
  terminates everywhere iff the running time is bounded, which is false whenever the halting set is infinite.
- **What is left free.** At infinity, exact transport plus pinned endpoints leaves one free projection per
  unterminated component.
- **What this does not settle.** Rigidity (RS3) and exact orbit closure (RS2)/(S3). They need a separate coupling
  layer (gate 4, bh-free-56 with bh-star-a).
- **A remark withdrawn.** "Rogue runs also terminate", made on the seed-tower board, is withdrawn.

## Lesson for general BH

The compactness wall between "halts" (Σ₁) and "is forced" is crossed by building termination into the machine,
not by detecting it.
- **Mortal deciders exist for every decidable set** (fuelled iterative deepening), and none exist for undecidable
  ones.
- **So rigid seeds can carry exactly the decidable membership problems,** matching the necessity that a forced
  point is a membership oracle.
- **Their natural complexity class** is that of the fuelled machine: there is no fixed cap beyond that. This is the
  positive direction of CAP's machine side.
